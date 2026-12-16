//! The emulated vector instructions against the machine's own.
//!
//! The host is arm64: each instruction is run on the real CPU and by the
//! emulator, on the same registers, and the results have to be the same.
//! The instructions are those with `v0` as the destination and `v1` and
//! `v2` as the sources. The list is written out, because a word has to be
//! known when this is compiled to be run as an instruction.

use checker::account::Account;
use checker::gate::{Gate, Host, PAGE_SIZE};
use core::arch::aarch64::uint8x16_t;
use core::arch::asm;
use supervisor::emulate::emulate;
use translator::{CTX, slot, vslot};

const BASE: u64 = 1 << 36;
const CODE: u64 = 1 << 40;

/// A host layer with one page of guest memory at the context block, read
/// and written eight bytes at a time at any address.
struct Page(Vec<u64>, Account);

impl Host for Page {
    fn reserve_region(&mut self, _len: u64) -> Option<u64> {
        Some(BASE)
    }
    fn reserve_code(&mut self, _len: u64) -> Option<u64> {
        Some(CODE - PAGE_SIZE)
    }
    fn write_page(&mut self, _addr: u64, _words: &[u32; 45]) {}
    fn write_addr(&mut self, _addr: u64, _value: u64) {}
    fn write_code(&mut self, _addr: u64, _word: u32) {}
    fn read(&self, addr: u64) -> Option<u64> {
        let at = addr.checked_sub(BASE + CTX)? as usize;
        let mut bytes = [0u8; 8];
        for (i, b) in bytes.iter_mut().enumerate() {
            let word = self.0.get((at + i) / 8)?;
            *b = word.to_le_bytes()[(at + i) % 8];
        }
        Some(u64::from_le_bytes(bytes))
    }
    fn write(&mut self, addr: u64, value: u64) -> bool {
        let Some(at) = addr.checked_sub(BASE + CTX) else {
            return false;
        };
        let at = at as usize;
        if (at + 7) / 8 >= self.0.len() {
            return false;
        }
        for (i, b) in value.to_le_bytes().iter().enumerate() {
            let word = &mut self.0[(at + i) / 8];
            let mut bytes = word.to_le_bytes();
            bytes[(at + i) % 8] = *b;
            *word = u64::from_le_bytes(bytes);
        }
        true
    }
    fn output(&mut self, _fd: u32, _addr: u64, _len: u64) -> u64 {
        0
    }
    fn map(&mut self, _addr: u64, _len: u64) -> bool {
        false
    }
    fn unmap(&mut self, _addr: u64, _len: u64) -> bool {
        false
    }
    fn new_object(&mut self) -> Option<u64> {
        None
    }
    fn map_object(&mut self, _addr: u64, _len: u64, _o: u64, _off: u64, _w: bool) -> bool {
        false
    }
    fn image_size(&self) -> u64 {
        0
    }
    fn read_image(&mut self, _addr: u64, _len: u64, _offset: u64) -> u64 {
        0
    }
    fn clock(&self, _which: u32) -> u64 {
        0
    }
    fn input(&mut self, _addr: u64, _len: u64) -> u64 {
        0
    }
    fn wait(&mut self, _ns: u64, _what: u32) {}
    fn terminal(&self) -> u64 {
        0
    }
    fn signals(&mut self) -> u64 {
        0
    }
    fn random(&mut self, _addr: u64, _len: u64) -> bool {
        false
    }
    fn file(&mut self, _op: u32, _handle: u64, _addr: u64, _len: u64, _arg: u64) -> u64 {
        0
    }
    fn net(&mut self, _op: u32, _handle: u64, _addr: u64, _len: u64, _arg: u64) -> u64 {
        0
    }
    fn named(
        &mut self,
        _op: u32,
        _handle: u64,
        _name: &[u8],
        _other: &[u8],
        _addr: u64,
        _len: u64,
        _arg: u64,
    ) -> u64 {
        0
    }
    fn network(&self) -> bool {
        false
    }
    fn loopback(&self) -> bool {
        false
    }
    fn connect(&mut self, _address: [u8; 4], _port: u16, _kind: u64) -> u64 {
        0
    }
    fn account(&mut self) -> &mut Account {
        &mut self.1
    }
    fn over(&mut self) {}
}

struct XorShift(u64);

impl XorShift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// A register's worth of bits, often with bytes that are 0, all ones,
    /// the smallest negative number, or the same as their neighbours.
    fn register(&mut self) -> u128 {
        let mut bytes = ((self.next() as u128) << 64 | self.next() as u128).to_le_bytes();
        let kind = self.next() % 8;
        for i in 0..16 {
            match (kind, self.next() % 4) {
                (0, _) => {}
                (1, 0) | (2, 0..=1) => bytes[i] = 0,
                (1, 1) | (3, 0..=1) => bytes[i] = 0xFF,
                (4, 0) => bytes[i] = 0x80,
                (5, 0..=2) if i > 0 => bytes[i] = bytes[i - 1],
                // Small numbers, as shift counts and table indexes are.
                (6, _) => bytes[i] = (bytes[i] % 40).wrapping_sub(8),
                // Floating-point numbers of ordinary size, as doubles and
                // as singles: the bytes with the exponents.
                (7, _) if i % 8 == 7 => bytes[i] = 0x40 | (bytes[i] & 0x83),
                (7, _) if i % 4 == 3 => bytes[i] = 0x40 | (bytes[i] & 0x87),
                _ => {}
            }
        }
        u128::from_le_bytes(bytes)
    }
}

/// What the machine makes of `v0`, `v1` and `v2` with one instruction.
type Native = fn([u128; 3]) -> u128;

/// The instruction word `$w` as a function that runs it on the machine.
macro_rules! native {
    ($name:literal, $w:literal) => {
        ($name, $w, {
            fn run(v: [u128; 3]) -> u128 {
                unsafe {
                    let mut v0: uint8x16_t = core::mem::transmute(v[0]);
                    let v1: uint8x16_t = core::mem::transmute(v[1]);
                    let v2: uint8x16_t = core::mem::transmute(v[2]);
                    asm!(
                        concat!(".inst ", stringify!($w)),
                        inout("v0") v0,
                        in("v1") v1,
                        in("v2") v2,
                        options(pure, nomem, nostack),
                    );
                    core::mem::transmute(v0)
                }
            }
            run as Native
        })
    };
}

const INSTRUCTIONS: &[(&str, u32, Native)] = &[
    native!("mul by element size 1 q 0 index 0", 0x0f428020),
    native!("mul by element size 1 q 0 index 3", 0x0f728020),
    native!("mul by element size 1 q 0 index 7", 0x0f728820),
    native!("mul by element size 1 q 1 index 0", 0x4f428020),
    native!("mul by element size 1 q 1 index 3", 0x4f728020),
    native!("mul by element size 1 q 1 index 7", 0x4f728820),
    native!("mul by element size 2 q 0 index 0", 0x0f828020),
    native!("mul by element size 2 q 0 index 1", 0x0fa28020),
    native!("mul by element size 2 q 0 index 3", 0x0fa28820),
    native!("mul by element size 2 q 1 index 0", 0x4f828020),
    native!("mul by element size 2 q 1 index 1", 0x4fa28020),
    native!("mul by element size 2 q 1 index 3", 0x4fa28820),
    native!("mla by element size 1 q 0 index 0", 0x2f420020),
    native!("mla by element size 1 q 0 index 3", 0x2f720020),
    native!("mla by element size 1 q 0 index 7", 0x2f720820),
    native!("mla by element size 1 q 1 index 0", 0x6f420020),
    native!("mla by element size 1 q 1 index 3", 0x6f720020),
    native!("mla by element size 1 q 1 index 7", 0x6f720820),
    native!("mla by element size 2 q 0 index 0", 0x2f820020),
    native!("mla by element size 2 q 0 index 1", 0x2fa20020),
    native!("mla by element size 2 q 0 index 3", 0x2fa20820),
    native!("mla by element size 2 q 1 index 0", 0x6f820020),
    native!("mla by element size 2 q 1 index 1", 0x6fa20020),
    native!("mla by element size 2 q 1 index 3", 0x6fa20820),
    native!("mls by element size 1 q 0 index 0", 0x2f424020),
    native!("mls by element size 1 q 0 index 3", 0x2f724020),
    native!("mls by element size 1 q 0 index 7", 0x2f724820),
    native!("mls by element size 1 q 1 index 0", 0x6f424020),
    native!("mls by element size 1 q 1 index 3", 0x6f724020),
    native!("mls by element size 1 q 1 index 7", 0x6f724820),
    native!("mls by element size 2 q 0 index 0", 0x2f824020),
    native!("mls by element size 2 q 0 index 1", 0x2fa24020),
    native!("mls by element size 2 q 0 index 3", 0x2fa24820),
    native!("mls by element size 2 q 1 index 0", 0x6f824020),
    native!("mls by element size 2 q 1 index 1", 0x6fa24020),
    native!("mls by element size 2 q 1 index 3", 0x6fa24820),
    native!("smull by element size 1 q 0 index 0", 0x0f42a020),
    native!("smull by element size 1 q 0 index 3", 0x0f72a020),
    native!("smull by element size 1 q 0 index 7", 0x0f72a820),
    native!("smull by element size 1 q 1 index 0", 0x4f42a020),
    native!("smull by element size 1 q 1 index 3", 0x4f72a020),
    native!("smull by element size 1 q 1 index 7", 0x4f72a820),
    native!("smull by element size 2 q 0 index 0", 0x0f82a020),
    native!("smull by element size 2 q 0 index 1", 0x0fa2a020),
    native!("smull by element size 2 q 0 index 3", 0x0fa2a820),
    native!("smull by element size 2 q 1 index 0", 0x4f82a020),
    native!("smull by element size 2 q 1 index 1", 0x4fa2a020),
    native!("smull by element size 2 q 1 index 3", 0x4fa2a820),
    native!("umull by element size 1 q 0 index 0", 0x2f42a020),
    native!("umull by element size 1 q 0 index 3", 0x2f72a020),
    native!("umull by element size 1 q 0 index 7", 0x2f72a820),
    native!("umull by element size 1 q 1 index 0", 0x6f42a020),
    native!("umull by element size 1 q 1 index 3", 0x6f72a020),
    native!("umull by element size 1 q 1 index 7", 0x6f72a820),
    native!("umull by element size 2 q 0 index 0", 0x2f82a020),
    native!("umull by element size 2 q 0 index 1", 0x2fa2a020),
    native!("umull by element size 2 q 0 index 3", 0x2fa2a820),
    native!("umull by element size 2 q 1 index 0", 0x6f82a020),
    native!("umull by element size 2 q 1 index 1", 0x6fa2a020),
    native!("umull by element size 2 q 1 index 3", 0x6fa2a820),
    native!("smlal by element size 1 q 0 index 0", 0x0f422020),
    native!("smlal by element size 1 q 0 index 3", 0x0f722020),
    native!("smlal by element size 1 q 0 index 7", 0x0f722820),
    native!("smlal by element size 1 q 1 index 0", 0x4f422020),
    native!("smlal by element size 1 q 1 index 3", 0x4f722020),
    native!("smlal by element size 1 q 1 index 7", 0x4f722820),
    native!("smlal by element size 2 q 0 index 0", 0x0f822020),
    native!("smlal by element size 2 q 0 index 1", 0x0fa22020),
    native!("smlal by element size 2 q 0 index 3", 0x0fa22820),
    native!("smlal by element size 2 q 1 index 0", 0x4f822020),
    native!("smlal by element size 2 q 1 index 1", 0x4fa22020),
    native!("smlal by element size 2 q 1 index 3", 0x4fa22820),
    native!("umlal by element size 1 q 0 index 0", 0x2f422020),
    native!("umlal by element size 1 q 0 index 3", 0x2f722020),
    native!("umlal by element size 1 q 0 index 7", 0x2f722820),
    native!("umlal by element size 1 q 1 index 0", 0x6f422020),
    native!("umlal by element size 1 q 1 index 3", 0x6f722020),
    native!("umlal by element size 1 q 1 index 7", 0x6f722820),
    native!("umlal by element size 2 q 0 index 0", 0x2f822020),
    native!("umlal by element size 2 q 0 index 1", 0x2fa22020),
    native!("umlal by element size 2 q 0 index 3", 0x2fa22820),
    native!("umlal by element size 2 q 1 index 0", 0x6f822020),
    native!("umlal by element size 2 q 1 index 1", 0x6fa22020),
    native!("umlal by element size 2 q 1 index 3", 0x6fa22820),
    native!("smlsl by element size 1 q 0 index 0", 0x0f426020),
    native!("smlsl by element size 1 q 0 index 3", 0x0f726020),
    native!("smlsl by element size 1 q 0 index 7", 0x0f726820),
    native!("smlsl by element size 1 q 1 index 0", 0x4f426020),
    native!("smlsl by element size 1 q 1 index 3", 0x4f726020),
    native!("smlsl by element size 1 q 1 index 7", 0x4f726820),
    native!("smlsl by element size 2 q 0 index 0", 0x0f826020),
    native!("smlsl by element size 2 q 0 index 1", 0x0fa26020),
    native!("smlsl by element size 2 q 0 index 3", 0x0fa26820),
    native!("smlsl by element size 2 q 1 index 0", 0x4f826020),
    native!("smlsl by element size 2 q 1 index 1", 0x4fa26020),
    native!("smlsl by element size 2 q 1 index 3", 0x4fa26820),
    native!("umlsl by element size 1 q 0 index 0", 0x2f426020),
    native!("umlsl by element size 1 q 0 index 3", 0x2f726020),
    native!("umlsl by element size 1 q 0 index 7", 0x2f726820),
    native!("umlsl by element size 1 q 1 index 0", 0x6f426020),
    native!("umlsl by element size 1 q 1 index 3", 0x6f726020),
    native!("umlsl by element size 1 q 1 index 7", 0x6f726820),
    native!("umlsl by element size 2 q 0 index 0", 0x2f826020),
    native!("umlsl by element size 2 q 0 index 1", 0x2fa26020),
    native!("umlsl by element size 2 q 0 index 3", 0x2fa26820),
    native!("umlsl by element size 2 q 1 index 0", 0x6f826020),
    native!("umlsl by element size 2 q 1 index 1", 0x6fa26020),
    native!("umlsl by element size 2 q 1 index 3", 0x6fa26820),
    native!("add size 0 q 0", 0x0e228420),
    native!("add size 0 q 1", 0x4e228420),
    native!("add size 1 q 0", 0x0e628420),
    native!("add size 1 q 1", 0x4e628420),
    native!("add size 2 q 0", 0x0ea28420),
    native!("add size 2 q 1", 0x4ea28420),
    native!("add size 3 q 1", 0x4ee28420),
    native!("sub size 0 q 0", 0x2e228420),
    native!("sub size 0 q 1", 0x6e228420),
    native!("sub size 1 q 0", 0x2e628420),
    native!("sub size 1 q 1", 0x6e628420),
    native!("sub size 2 q 0", 0x2ea28420),
    native!("sub size 2 q 1", 0x6ea28420),
    native!("sub size 3 q 1", 0x6ee28420),
    native!("cmtst size 0 q 0", 0x0e228c20),
    native!("cmtst size 0 q 1", 0x4e228c20),
    native!("cmtst size 1 q 0", 0x0e628c20),
    native!("cmtst size 1 q 1", 0x4e628c20),
    native!("cmtst size 2 q 0", 0x0ea28c20),
    native!("cmtst size 2 q 1", 0x4ea28c20),
    native!("cmtst size 3 q 1", 0x4ee28c20),
    native!("cmeq size 0 q 0", 0x2e228c20),
    native!("cmeq size 0 q 1", 0x6e228c20),
    native!("cmeq size 1 q 0", 0x2e628c20),
    native!("cmeq size 1 q 1", 0x6e628c20),
    native!("cmeq size 2 q 0", 0x2ea28c20),
    native!("cmeq size 2 q 1", 0x6ea28c20),
    native!("cmeq size 3 q 1", 0x6ee28c20),
    native!("cmgt size 0 q 0", 0x0e223420),
    native!("cmgt size 0 q 1", 0x4e223420),
    native!("cmgt size 1 q 0", 0x0e623420),
    native!("cmgt size 1 q 1", 0x4e623420),
    native!("cmgt size 2 q 0", 0x0ea23420),
    native!("cmgt size 2 q 1", 0x4ea23420),
    native!("cmgt size 3 q 1", 0x4ee23420),
    native!("cmhi size 0 q 0", 0x2e223420),
    native!("cmhi size 0 q 1", 0x6e223420),
    native!("cmhi size 1 q 0", 0x2e623420),
    native!("cmhi size 1 q 1", 0x6e623420),
    native!("cmhi size 2 q 0", 0x2ea23420),
    native!("cmhi size 2 q 1", 0x6ea23420),
    native!("cmhi size 3 q 1", 0x6ee23420),
    native!("cmge size 0 q 0", 0x0e223c20),
    native!("cmge size 0 q 1", 0x4e223c20),
    native!("cmge size 1 q 0", 0x0e623c20),
    native!("cmge size 1 q 1", 0x4e623c20),
    native!("cmge size 2 q 0", 0x0ea23c20),
    native!("cmge size 2 q 1", 0x4ea23c20),
    native!("cmge size 3 q 1", 0x4ee23c20),
    native!("cmhs size 0 q 0", 0x2e223c20),
    native!("cmhs size 0 q 1", 0x6e223c20),
    native!("cmhs size 1 q 0", 0x2e623c20),
    native!("cmhs size 1 q 1", 0x6e623c20),
    native!("cmhs size 2 q 0", 0x2ea23c20),
    native!("cmhs size 2 q 1", 0x6ea23c20),
    native!("cmhs size 3 q 1", 0x6ee23c20),
    native!("smax size 0 q 0", 0x0e226420),
    native!("smax size 0 q 1", 0x4e226420),
    native!("smax size 1 q 0", 0x0e626420),
    native!("smax size 1 q 1", 0x4e626420),
    native!("smax size 2 q 0", 0x0ea26420),
    native!("smax size 2 q 1", 0x4ea26420),
    native!("umax size 0 q 0", 0x2e226420),
    native!("umax size 0 q 1", 0x6e226420),
    native!("umax size 1 q 0", 0x2e626420),
    native!("umax size 1 q 1", 0x6e626420),
    native!("umax size 2 q 0", 0x2ea26420),
    native!("umax size 2 q 1", 0x6ea26420),
    native!("smin size 0 q 0", 0x0e226c20),
    native!("smin size 0 q 1", 0x4e226c20),
    native!("smin size 1 q 0", 0x0e626c20),
    native!("smin size 1 q 1", 0x4e626c20),
    native!("smin size 2 q 0", 0x0ea26c20),
    native!("smin size 2 q 1", 0x4ea26c20),
    native!("umin size 0 q 0", 0x2e226c20),
    native!("umin size 0 q 1", 0x6e226c20),
    native!("umin size 1 q 0", 0x2e626c20),
    native!("umin size 1 q 1", 0x6e626c20),
    native!("umin size 2 q 0", 0x2ea26c20),
    native!("umin size 2 q 1", 0x6ea26c20),
    native!("mul size 0 q 0", 0x0e229c20),
    native!("mul size 0 q 1", 0x4e229c20),
    native!("mul size 1 q 0", 0x0e629c20),
    native!("mul size 1 q 1", 0x4e629c20),
    native!("mul size 2 q 0", 0x0ea29c20),
    native!("mul size 2 q 1", 0x4ea29c20),
    native!("sshl size 0 q 0", 0x0e224420),
    native!("sshl size 0 q 1", 0x4e224420),
    native!("sshl size 1 q 0", 0x0e624420),
    native!("sshl size 1 q 1", 0x4e624420),
    native!("sshl size 2 q 0", 0x0ea24420),
    native!("sshl size 2 q 1", 0x4ea24420),
    native!("sshl size 3 q 1", 0x4ee24420),
    native!("ushl size 0 q 0", 0x2e224420),
    native!("ushl size 0 q 1", 0x6e224420),
    native!("ushl size 1 q 0", 0x2e624420),
    native!("ushl size 1 q 1", 0x6e624420),
    native!("ushl size 2 q 0", 0x2ea24420),
    native!("ushl size 2 q 1", 0x6ea24420),
    native!("ushl size 3 q 1", 0x6ee24420),
    native!("addp size 0 q 0", 0x0e22bc20),
    native!("addp size 0 q 1", 0x4e22bc20),
    native!("addp size 1 q 0", 0x0e62bc20),
    native!("addp size 1 q 1", 0x4e62bc20),
    native!("addp size 2 q 0", 0x0ea2bc20),
    native!("addp size 2 q 1", 0x4ea2bc20),
    native!("addp size 3 q 1", 0x4ee2bc20),
    native!("smaxp size 0 q 0", 0x0e22a420),
    native!("smaxp size 0 q 1", 0x4e22a420),
    native!("smaxp size 1 q 0", 0x0e62a420),
    native!("smaxp size 1 q 1", 0x4e62a420),
    native!("smaxp size 2 q 0", 0x0ea2a420),
    native!("smaxp size 2 q 1", 0x4ea2a420),
    native!("umaxp size 0 q 0", 0x2e22a420),
    native!("umaxp size 0 q 1", 0x6e22a420),
    native!("umaxp size 1 q 0", 0x2e62a420),
    native!("umaxp size 1 q 1", 0x6e62a420),
    native!("umaxp size 2 q 0", 0x2ea2a420),
    native!("umaxp size 2 q 1", 0x6ea2a420),
    native!("sminp size 0 q 0", 0x0e22ac20),
    native!("sminp size 0 q 1", 0x4e22ac20),
    native!("sminp size 1 q 0", 0x0e62ac20),
    native!("sminp size 1 q 1", 0x4e62ac20),
    native!("sminp size 2 q 0", 0x0ea2ac20),
    native!("sminp size 2 q 1", 0x4ea2ac20),
    native!("uminp size 0 q 0", 0x2e22ac20),
    native!("uminp size 0 q 1", 0x6e22ac20),
    native!("uminp size 1 q 0", 0x2e62ac20),
    native!("uminp size 1 q 1", 0x6e62ac20),
    native!("uminp size 2 q 0", 0x2ea2ac20),
    native!("uminp size 2 q 1", 0x6ea2ac20),
    native!("bsl size 1 q 0", 0x2e621c20),
    native!("bsl size 1 q 1", 0x6e621c20),
    native!("bit size 2 q 0", 0x2ea21c20),
    native!("bit size 2 q 1", 0x6ea21c20),
    native!("bif size 3 q 1", 0x6ee21c20),
    native!("bif size 3 q 0", 0x2ee21c20),
    native!("cnt size 0 q 0", 0x0e205820),
    native!("cnt size 0 q 1", 0x4e205820),
    native!("not size 0 q 0", 0x2e205820),
    native!("not size 0 q 1", 0x6e205820),
    native!("rev16 size 0 q 0", 0x0e201820),
    native!("rev16 size 0 q 1", 0x4e201820),
    native!("rev32 size 0 q 0", 0x2e200820),
    native!("rev32 size 0 q 1", 0x6e200820),
    native!("rev32 size 1 q 0", 0x2e600820),
    native!("rev32 size 1 q 1", 0x6e600820),
    native!("rev64 size 0 q 0", 0x0e200820),
    native!("rev64 size 0 q 1", 0x4e200820),
    native!("rev64 size 1 q 0", 0x0e600820),
    native!("rev64 size 1 q 1", 0x4e600820),
    native!("rev64 size 2 q 0", 0x0ea00820),
    native!("rev64 size 2 q 1", 0x4ea00820),
    native!("cmgt0 size 0 q 0", 0x0e208820),
    native!("cmgt0 size 0 q 1", 0x4e208820),
    native!("cmgt0 size 1 q 0", 0x0e608820),
    native!("cmgt0 size 1 q 1", 0x4e608820),
    native!("cmgt0 size 2 q 0", 0x0ea08820),
    native!("cmgt0 size 2 q 1", 0x4ea08820),
    native!("cmgt0 size 3 q 1", 0x4ee08820),
    native!("cmge0 size 0 q 0", 0x2e208820),
    native!("cmge0 size 0 q 1", 0x6e208820),
    native!("cmge0 size 1 q 0", 0x2e608820),
    native!("cmge0 size 1 q 1", 0x6e608820),
    native!("cmge0 size 2 q 0", 0x2ea08820),
    native!("cmge0 size 2 q 1", 0x6ea08820),
    native!("cmge0 size 3 q 1", 0x6ee08820),
    native!("cmeq0 size 0 q 0", 0x0e209820),
    native!("cmeq0 size 0 q 1", 0x4e209820),
    native!("cmeq0 size 1 q 0", 0x0e609820),
    native!("cmeq0 size 1 q 1", 0x4e609820),
    native!("cmeq0 size 2 q 0", 0x0ea09820),
    native!("cmeq0 size 2 q 1", 0x4ea09820),
    native!("cmeq0 size 3 q 1", 0x4ee09820),
    native!("cmle0 size 0 q 0", 0x2e209820),
    native!("cmle0 size 0 q 1", 0x6e209820),
    native!("cmle0 size 1 q 0", 0x2e609820),
    native!("cmle0 size 1 q 1", 0x6e609820),
    native!("cmle0 size 2 q 0", 0x2ea09820),
    native!("cmle0 size 2 q 1", 0x6ea09820),
    native!("cmle0 size 3 q 1", 0x6ee09820),
    native!("cmlt0 size 0 q 0", 0x0e20a820),
    native!("cmlt0 size 0 q 1", 0x4e20a820),
    native!("cmlt0 size 1 q 0", 0x0e60a820),
    native!("cmlt0 size 1 q 1", 0x4e60a820),
    native!("cmlt0 size 2 q 0", 0x0ea0a820),
    native!("cmlt0 size 2 q 1", 0x4ea0a820),
    native!("cmlt0 size 3 q 1", 0x4ee0a820),
    native!("abs size 0 q 0", 0x0e20b820),
    native!("abs size 0 q 1", 0x4e20b820),
    native!("abs size 1 q 0", 0x0e60b820),
    native!("abs size 1 q 1", 0x4e60b820),
    native!("abs size 2 q 0", 0x0ea0b820),
    native!("abs size 2 q 1", 0x4ea0b820),
    native!("abs size 3 q 1", 0x4ee0b820),
    native!("neg size 0 q 0", 0x2e20b820),
    native!("neg size 0 q 1", 0x6e20b820),
    native!("neg size 1 q 0", 0x2e60b820),
    native!("neg size 1 q 1", 0x6e60b820),
    native!("neg size 2 q 0", 0x2ea0b820),
    native!("neg size 2 q 1", 0x6ea0b820),
    native!("neg size 3 q 1", 0x6ee0b820),
    native!("clz size 0 q 0", 0x2e204820),
    native!("clz size 0 q 1", 0x6e204820),
    native!("clz size 1 q 0", 0x2e604820),
    native!("clz size 1 q 1", 0x6e604820),
    native!("clz size 2 q 0", 0x2ea04820),
    native!("clz size 2 q 1", 0x6ea04820),
    native!("xtn size 0 q 0", 0x0e212820),
    native!("xtn size 0 q 1", 0x4e212820),
    native!("xtn size 1 q 0", 0x0e612820),
    native!("xtn size 1 q 1", 0x4e612820),
    native!("xtn size 2 q 0", 0x0ea12820),
    native!("xtn size 2 q 1", 0x4ea12820),
    native!("saddlv size 0 q 0", 0x0e303820),
    native!("saddlv size 0 q 1", 0x4e303820),
    native!("saddlv size 1 q 0", 0x0e703820),
    native!("saddlv size 1 q 1", 0x4e703820),
    native!("saddlv size 2 q 1", 0x4eb03820),
    native!("uaddlv size 0 q 0", 0x2e303820),
    native!("uaddlv size 0 q 1", 0x6e303820),
    native!("uaddlv size 1 q 0", 0x2e703820),
    native!("uaddlv size 1 q 1", 0x6e703820),
    native!("uaddlv size 2 q 1", 0x6eb03820),
    native!("addv size 0 q 0", 0x0e31b820),
    native!("addv size 0 q 1", 0x4e31b820),
    native!("addv size 1 q 0", 0x0e71b820),
    native!("addv size 1 q 1", 0x4e71b820),
    native!("addv size 2 q 1", 0x4eb1b820),
    native!("smaxv size 0 q 0", 0x0e30a820),
    native!("smaxv size 0 q 1", 0x4e30a820),
    native!("smaxv size 1 q 0", 0x0e70a820),
    native!("smaxv size 1 q 1", 0x4e70a820),
    native!("smaxv size 2 q 1", 0x4eb0a820),
    native!("umaxv size 0 q 0", 0x2e30a820),
    native!("umaxv size 0 q 1", 0x6e30a820),
    native!("umaxv size 1 q 0", 0x2e70a820),
    native!("umaxv size 1 q 1", 0x6e70a820),
    native!("umaxv size 2 q 1", 0x6eb0a820),
    native!("sminv size 0 q 0", 0x0e31a820),
    native!("sminv size 0 q 1", 0x4e31a820),
    native!("sminv size 1 q 0", 0x0e71a820),
    native!("sminv size 1 q 1", 0x4e71a820),
    native!("sminv size 2 q 1", 0x4eb1a820),
    native!("uminv size 0 q 0", 0x2e31a820),
    native!("uminv size 0 q 1", 0x6e31a820),
    native!("uminv size 1 q 0", 0x2e71a820),
    native!("uminv size 1 q 1", 0x6e71a820),
    native!("uminv size 2 q 1", 0x6eb1a820),
    native!("shl imm 9 q 0", 0x0f095420),
    native!("shl imm 9 q 1", 0x4f095420),
    native!("sli imm 9 q 0", 0x2f095420),
    native!("sli imm 9 q 1", 0x6f095420),
    native!("shl imm 13 q 0", 0x0f0d5420),
    native!("shl imm 13 q 1", 0x4f0d5420),
    native!("sli imm 13 q 0", 0x2f0d5420),
    native!("sli imm 13 q 1", 0x6f0d5420),
    native!("shl imm 15 q 0", 0x0f0f5420),
    native!("shl imm 15 q 1", 0x4f0f5420),
    native!("sli imm 15 q 0", 0x2f0f5420),
    native!("sli imm 15 q 1", 0x6f0f5420),
    native!("shl d imm 0", 0x5f405420),
    native!("shl d imm 9", 0x5f495420),
    native!("shl d imm 63", 0x5f7f5420),
    native!("sli d imm 9", 0x7f495420),
    native!("sshr d imm 1", 0x5f7f0420),
    native!("sshr d imm 15", 0x5f710420),
    native!("sshr d imm 64", 0x5f400420),
    native!("ushr d imm 15", 0x7f710420),
    native!("ushr d imm 39", 0x7f590420),
    native!("ushr d imm 64", 0x7f400420),
    native!("sri d imm 15", 0x7f714420),
    native!("sri d imm 64", 0x7f404420),
    native!("sshr imm 15 q 0", 0x0f0f0420),
    native!("sshr imm 15 q 1", 0x4f0f0420),
    native!("ushr imm 15 q 0", 0x2f0f0420),
    native!("ushr imm 15 q 1", 0x6f0f0420),
    native!("sri imm 15 q 0", 0x2f0f4420),
    native!("sri imm 15 q 1", 0x6f0f4420),
    native!("sshr imm 12 q 0", 0x0f0c0420),
    native!("sshr imm 12 q 1", 0x4f0c0420),
    native!("ushr imm 12 q 0", 0x2f0c0420),
    native!("ushr imm 12 q 1", 0x6f0c0420),
    native!("sri imm 12 q 0", 0x2f0c4420),
    native!("sri imm 12 q 1", 0x6f0c4420),
    native!("sshr imm 8 q 0", 0x0f080420),
    native!("sshr imm 8 q 1", 0x4f080420),
    native!("ushr imm 8 q 0", 0x2f080420),
    native!("ushr imm 8 q 1", 0x6f080420),
    native!("sri imm 8 q 0", 0x2f084420),
    native!("sri imm 8 q 1", 0x6f084420),
    native!("shl imm 17 q 0", 0x0f115420),
    native!("shl imm 17 q 1", 0x4f115420),
    native!("sli imm 17 q 0", 0x2f115420),
    native!("sli imm 17 q 1", 0x6f115420),
    native!("shl imm 25 q 0", 0x0f195420),
    native!("shl imm 25 q 1", 0x4f195420),
    native!("sli imm 25 q 0", 0x2f195420),
    native!("sli imm 25 q 1", 0x6f195420),
    native!("shl imm 31 q 0", 0x0f1f5420),
    native!("shl imm 31 q 1", 0x4f1f5420),
    native!("sli imm 31 q 0", 0x2f1f5420),
    native!("sli imm 31 q 1", 0x6f1f5420),
    native!("sshr imm 31 q 0", 0x0f1f0420),
    native!("sshr imm 31 q 1", 0x4f1f0420),
    native!("ushr imm 31 q 0", 0x2f1f0420),
    native!("ushr imm 31 q 1", 0x6f1f0420),
    native!("sri imm 31 q 0", 0x2f1f4420),
    native!("sri imm 31 q 1", 0x6f1f4420),
    native!("sshr imm 24 q 0", 0x0f180420),
    native!("sshr imm 24 q 1", 0x4f180420),
    native!("ushr imm 24 q 0", 0x2f180420),
    native!("ushr imm 24 q 1", 0x6f180420),
    native!("sri imm 24 q 0", 0x2f184420),
    native!("sri imm 24 q 1", 0x6f184420),
    native!("sshr imm 16 q 0", 0x0f100420),
    native!("sshr imm 16 q 1", 0x4f100420),
    native!("ushr imm 16 q 0", 0x2f100420),
    native!("ushr imm 16 q 1", 0x6f100420),
    native!("sri imm 16 q 0", 0x2f104420),
    native!("sri imm 16 q 1", 0x6f104420),
    native!("shl imm 33 q 0", 0x0f215420),
    native!("shl imm 33 q 1", 0x4f215420),
    native!("sli imm 33 q 0", 0x2f215420),
    native!("sli imm 33 q 1", 0x6f215420),
    native!("shl imm 49 q 0", 0x0f315420),
    native!("shl imm 49 q 1", 0x4f315420),
    native!("sli imm 49 q 0", 0x2f315420),
    native!("sli imm 49 q 1", 0x6f315420),
    native!("shl imm 63 q 0", 0x0f3f5420),
    native!("shl imm 63 q 1", 0x4f3f5420),
    native!("sli imm 63 q 0", 0x2f3f5420),
    native!("sli imm 63 q 1", 0x6f3f5420),
    native!("sshr imm 63 q 0", 0x0f3f0420),
    native!("sshr imm 63 q 1", 0x4f3f0420),
    native!("ushr imm 63 q 0", 0x2f3f0420),
    native!("ushr imm 63 q 1", 0x6f3f0420),
    native!("sri imm 63 q 0", 0x2f3f4420),
    native!("sri imm 63 q 1", 0x6f3f4420),
    native!("sshr imm 48 q 0", 0x0f300420),
    native!("sshr imm 48 q 1", 0x4f300420),
    native!("ushr imm 48 q 0", 0x2f300420),
    native!("ushr imm 48 q 1", 0x6f300420),
    native!("sri imm 48 q 0", 0x2f304420),
    native!("sri imm 48 q 1", 0x6f304420),
    native!("sshr imm 32 q 0", 0x0f200420),
    native!("sshr imm 32 q 1", 0x4f200420),
    native!("ushr imm 32 q 0", 0x2f200420),
    native!("ushr imm 32 q 1", 0x6f200420),
    native!("sri imm 32 q 0", 0x2f204420),
    native!("sri imm 32 q 1", 0x6f204420),
    native!("shl imm 65 q 1", 0x4f415420),
    native!("sli imm 65 q 1", 0x6f415420),
    native!("shl imm 97 q 1", 0x4f615420),
    native!("sli imm 97 q 1", 0x6f615420),
    native!("shl imm 127 q 1", 0x4f7f5420),
    native!("sli imm 127 q 1", 0x6f7f5420),
    native!("sshr imm 127 q 1", 0x4f7f0420),
    native!("ushr imm 127 q 1", 0x6f7f0420),
    native!("sri imm 127 q 1", 0x6f7f4420),
    native!("sshr imm 96 q 1", 0x4f600420),
    native!("ushr imm 96 q 1", 0x6f600420),
    native!("sri imm 96 q 1", 0x6f604420),
    native!("sshr imm 64 q 1", 0x4f400420),
    native!("ushr imm 64 q 1", 0x6f400420),
    native!("sri imm 64 q 1", 0x6f404420),
    native!("shrn imm 15 q 0", 0x0f0f8420),
    native!("shrn imm 15 q 1", 0x4f0f8420),
    native!("shrn imm 12 q 0", 0x0f0c8420),
    native!("shrn imm 12 q 1", 0x4f0c8420),
    native!("shrn imm 8 q 0", 0x0f088420),
    native!("shrn imm 8 q 1", 0x4f088420),
    native!("sshll imm 8 q 0", 0x0f08a420),
    native!("sshll imm 8 q 1", 0x4f08a420),
    native!("ushll imm 8 q 0", 0x2f08a420),
    native!("ushll imm 8 q 1", 0x6f08a420),
    native!("sshll imm 11 q 0", 0x0f0ba420),
    native!("sshll imm 11 q 1", 0x4f0ba420),
    native!("ushll imm 11 q 0", 0x2f0ba420),
    native!("ushll imm 11 q 1", 0x6f0ba420),
    native!("sshll imm 15 q 0", 0x0f0fa420),
    native!("sshll imm 15 q 1", 0x4f0fa420),
    native!("ushll imm 15 q 0", 0x2f0fa420),
    native!("ushll imm 15 q 1", 0x6f0fa420),
    native!("shrn imm 31 q 0", 0x0f1f8420),
    native!("shrn imm 31 q 1", 0x4f1f8420),
    native!("shrn imm 24 q 0", 0x0f188420),
    native!("shrn imm 24 q 1", 0x4f188420),
    native!("shrn imm 16 q 0", 0x0f108420),
    native!("shrn imm 16 q 1", 0x4f108420),
    native!("sshll imm 16 q 0", 0x0f10a420),
    native!("sshll imm 16 q 1", 0x4f10a420),
    native!("ushll imm 16 q 0", 0x2f10a420),
    native!("ushll imm 16 q 1", 0x6f10a420),
    native!("sshll imm 19 q 0", 0x0f13a420),
    native!("sshll imm 19 q 1", 0x4f13a420),
    native!("ushll imm 19 q 0", 0x2f13a420),
    native!("ushll imm 19 q 1", 0x6f13a420),
    native!("sshll imm 31 q 0", 0x0f1fa420),
    native!("sshll imm 31 q 1", 0x4f1fa420),
    native!("ushll imm 31 q 0", 0x2f1fa420),
    native!("ushll imm 31 q 1", 0x6f1fa420),
    native!("shrn imm 63 q 0", 0x0f3f8420),
    native!("shrn imm 63 q 1", 0x4f3f8420),
    native!("shrn imm 48 q 0", 0x0f308420),
    native!("shrn imm 48 q 1", 0x4f308420),
    native!("shrn imm 32 q 0", 0x0f208420),
    native!("shrn imm 32 q 1", 0x4f208420),
    native!("sshll imm 32 q 0", 0x0f20a420),
    native!("sshll imm 32 q 1", 0x4f20a420),
    native!("ushll imm 32 q 0", 0x2f20a420),
    native!("ushll imm 32 q 1", 0x6f20a420),
    native!("sshll imm 35 q 0", 0x0f23a420),
    native!("sshll imm 35 q 1", 0x4f23a420),
    native!("ushll imm 35 q 0", 0x2f23a420),
    native!("ushll imm 35 q 1", 0x6f23a420),
    native!("sshll imm 63 q 0", 0x0f3fa420),
    native!("sshll imm 63 q 1", 0x4f3fa420),
    native!("ushll imm 63 q 0", 0x2f3fa420),
    native!("ushll imm 63 q 1", 0x6f3fa420),
    native!("ext imm 3 q 0", 0x2e021820),
    native!("ext imm 7 q 0", 0x2e023820),
    native!("ext imm 5 q 1", 0x6e022820),
    native!("ext imm 11 q 1", 0x6e025820),
    native!("uzp1 size 0 q 0", 0x0e021820),
    native!("uzp1 size 0 q 1", 0x4e021820),
    native!("uzp1 size 1 q 0", 0x0e421820),
    native!("uzp1 size 1 q 1", 0x4e421820),
    native!("uzp1 size 2 q 0", 0x0e821820),
    native!("uzp1 size 2 q 1", 0x4e821820),
    native!("uzp1 size 3 q 1", 0x4ec21820),
    native!("trn1 size 0 q 0", 0x0e022820),
    native!("trn1 size 0 q 1", 0x4e022820),
    native!("trn1 size 1 q 0", 0x0e422820),
    native!("trn1 size 1 q 1", 0x4e422820),
    native!("trn1 size 2 q 0", 0x0e822820),
    native!("trn1 size 2 q 1", 0x4e822820),
    native!("trn1 size 3 q 1", 0x4ec22820),
    native!("zip1 size 0 q 0", 0x0e023820),
    native!("zip1 size 0 q 1", 0x4e023820),
    native!("zip1 size 1 q 0", 0x0e423820),
    native!("zip1 size 1 q 1", 0x4e423820),
    native!("zip1 size 2 q 0", 0x0e823820),
    native!("zip1 size 2 q 1", 0x4e823820),
    native!("zip1 size 3 q 1", 0x4ec23820),
    native!("uzp2 size 0 q 0", 0x0e025820),
    native!("uzp2 size 0 q 1", 0x4e025820),
    native!("uzp2 size 1 q 0", 0x0e425820),
    native!("uzp2 size 1 q 1", 0x4e425820),
    native!("uzp2 size 2 q 0", 0x0e825820),
    native!("uzp2 size 2 q 1", 0x4e825820),
    native!("uzp2 size 3 q 1", 0x4ec25820),
    native!("trn2 size 0 q 0", 0x0e026820),
    native!("trn2 size 0 q 1", 0x4e026820),
    native!("trn2 size 1 q 0", 0x0e426820),
    native!("trn2 size 1 q 1", 0x4e426820),
    native!("trn2 size 2 q 0", 0x0e826820),
    native!("trn2 size 2 q 1", 0x4e826820),
    native!("trn2 size 3 q 1", 0x4ec26820),
    native!("zip2 size 0 q 0", 0x0e027820),
    native!("zip2 size 0 q 1", 0x4e027820),
    native!("zip2 size 1 q 0", 0x0e427820),
    native!("zip2 size 1 q 1", 0x4e427820),
    native!("zip2 size 2 q 0", 0x0e827820),
    native!("zip2 size 2 q 1", 0x4e827820),
    native!("zip2 size 3 q 1", 0x4ec27820),
    native!("tbl q 0", 0x0e020020),
    native!("tbx q 0", 0x0e021020),
    native!("tbl q 1", 0x4e020020),
    native!("tbx q 1", 0x4e021020),
    native!("dup lane 5 of size 0 q 0", 0x0e0b0420),
    native!("dup lane 5 of size 0 q 1", 0x4e0b0420),
    native!("mov lane 5 of size 0 to a scalar", 0x5e0b0420),
    native!("ins lane 5 of size 0 from lane 0", 0x6e0b0420),
    native!("ins lane 5 of size 0 from lane 15", 0x6e0b7c20),
    native!("dup lane 13 of size 0 q 0", 0x0e1b0420),
    native!("dup lane 13 of size 0 q 1", 0x4e1b0420),
    native!("mov lane 13 of size 0 to a scalar", 0x5e1b0420),
    native!("ins lane 13 of size 0 from lane 0", 0x6e1b0420),
    native!("ins lane 13 of size 0 from lane 15", 0x6e1b7c20),
    native!("dup lane 3 of size 1 q 0", 0x0e0e0420),
    native!("dup lane 3 of size 1 q 1", 0x4e0e0420),
    native!("mov lane 3 of size 1 to a scalar", 0x5e0e0420),
    native!("ins lane 3 of size 1 from lane 0", 0x6e0e0420),
    native!("ins lane 3 of size 1 from lane 7", 0x6e0e7420),
    native!("dup lane 6 of size 1 q 0", 0x0e1a0420),
    native!("dup lane 6 of size 1 q 1", 0x4e1a0420),
    native!("mov lane 6 of size 1 to a scalar", 0x5e1a0420),
    native!("ins lane 6 of size 1 from lane 0", 0x6e1a0420),
    native!("ins lane 6 of size 1 from lane 7", 0x6e1a7420),
    native!("dup lane 1 of size 2 q 0", 0x0e0c0420),
    native!("dup lane 1 of size 2 q 1", 0x4e0c0420),
    native!("mov lane 1 of size 2 to a scalar", 0x5e0c0420),
    native!("ins lane 1 of size 2 from lane 0", 0x6e0c0420),
    native!("ins lane 1 of size 2 from lane 3", 0x6e0c6420),
    native!("dup lane 3 of size 2 q 0", 0x0e1c0420),
    native!("dup lane 3 of size 2 q 1", 0x4e1c0420),
    native!("mov lane 3 of size 2 to a scalar", 0x5e1c0420),
    native!("ins lane 3 of size 2 from lane 0", 0x6e1c0420),
    native!("ins lane 3 of size 2 from lane 3", 0x6e1c6420),
    native!("dup lane 0 of size 3 q 1", 0x4e080420),
    native!("mov lane 0 of size 3 to a scalar", 0x5e080420),
    native!("ins lane 0 of size 3 from lane 0", 0x6e080420),
    native!("ins lane 0 of size 3 from lane 1", 0x6e084420),
    native!("dup lane 1 of size 3 q 1", 0x4e180420),
    native!("mov lane 1 of size 3 to a scalar", 0x5e180420),
    native!("ins lane 1 of size 3 from lane 0", 0x6e180420),
    native!("ins lane 1 of size 3 from lane 1", 0x6e184420),
    native!("addp scalar", 0x5ef1b820),
    native!("add d", 0x5ee28420),
    native!("sub d", 0x7ee28420),
    native!("orr with a constant, mode 1, q 0, 0x96", 0x0f0416c0),
    native!("orr with a constant, mode 1, q 0, 0x1", 0x0f001420),
    native!("orr with a constant, mode 1, q 1, 0x96", 0x4f0416c0),
    native!("orr with a constant, mode 1, q 1, 0x1", 0x4f001420),
    native!("orr with a constant, mode 3, q 0, 0x96", 0x0f0436c0),
    native!("orr with a constant, mode 3, q 0, 0x1", 0x0f003420),
    native!("orr with a constant, mode 3, q 1, 0x96", 0x4f0436c0),
    native!("orr with a constant, mode 3, q 1, 0x1", 0x4f003420),
    native!("orr with a constant, mode 5, q 0, 0x96", 0x0f0456c0),
    native!("orr with a constant, mode 5, q 0, 0x1", 0x0f005420),
    native!("orr with a constant, mode 5, q 1, 0x96", 0x4f0456c0),
    native!("orr with a constant, mode 5, q 1, 0x1", 0x4f005420),
    native!("orr with a constant, mode 7, q 0, 0x96", 0x0f0476c0),
    native!("orr with a constant, mode 7, q 0, 0x1", 0x0f007420),
    native!("orr with a constant, mode 7, q 1, 0x96", 0x4f0476c0),
    native!("orr with a constant, mode 7, q 1, 0x1", 0x4f007420),
    native!("orr with a constant, mode 9, q 0, 0x96", 0x0f0496c0),
    native!("orr with a constant, mode 9, q 0, 0x1", 0x0f009420),
    native!("orr with a constant, mode 9, q 1, 0x96", 0x4f0496c0),
    native!("orr with a constant, mode 9, q 1, 0x1", 0x4f009420),
    native!("orr with a constant, mode 11, q 0, 0x96", 0x0f04b6c0),
    native!("orr with a constant, mode 11, q 0, 0x1", 0x0f00b420),
    native!("orr with a constant, mode 11, q 1, 0x96", 0x4f04b6c0),
    native!("orr with a constant, mode 11, q 1, 0x1", 0x4f00b420),
    native!("bic with a constant, mode 1, q 0, 0x96", 0x2f0416c0),
    native!("bic with a constant, mode 1, q 0, 0x1", 0x2f001420),
    native!("bic with a constant, mode 1, q 1, 0x96", 0x6f0416c0),
    native!("bic with a constant, mode 1, q 1, 0x1", 0x6f001420),
    native!("bic with a constant, mode 3, q 0, 0x96", 0x2f0436c0),
    native!("bic with a constant, mode 3, q 0, 0x1", 0x2f003420),
    native!("bic with a constant, mode 3, q 1, 0x96", 0x6f0436c0),
    native!("bic with a constant, mode 3, q 1, 0x1", 0x6f003420),
    native!("bic with a constant, mode 5, q 0, 0x96", 0x2f0456c0),
    native!("bic with a constant, mode 5, q 0, 0x1", 0x2f005420),
    native!("bic with a constant, mode 5, q 1, 0x96", 0x6f0456c0),
    native!("bic with a constant, mode 5, q 1, 0x1", 0x6f005420),
    native!("bic with a constant, mode 7, q 0, 0x96", 0x2f0476c0),
    native!("bic with a constant, mode 7, q 0, 0x1", 0x2f007420),
    native!("bic with a constant, mode 7, q 1, 0x96", 0x6f0476c0),
    native!("bic with a constant, mode 7, q 1, 0x1", 0x6f007420),
    native!("bic with a constant, mode 9, q 0, 0x96", 0x2f0496c0),
    native!("bic with a constant, mode 9, q 0, 0x1", 0x2f009420),
    native!("bic with a constant, mode 9, q 1, 0x96", 0x6f0496c0),
    native!("bic with a constant, mode 9, q 1, 0x1", 0x6f009420),
    native!("bic with a constant, mode 11, q 0, 0x96", 0x2f04b6c0),
    native!("bic with a constant, mode 11, q 0, 0x1", 0x2f00b420),
    native!("bic with a constant, mode 11, q 1, 0x96", 0x6f04b6c0),
    native!("bic with a constant, mode 11, q 1, 0x1", 0x6f00b420),
    native!("saddl size 0 q 0", 0x0e220020),
    native!("saddl size 0 q 1", 0x4e220020),
    native!("saddl size 1 q 0", 0x0e620020),
    native!("saddl size 1 q 1", 0x4e620020),
    native!("saddl size 2 q 0", 0x0ea20020),
    native!("saddl size 2 q 1", 0x4ea20020),
    native!("uaddl size 0 q 0", 0x2e220020),
    native!("uaddl size 0 q 1", 0x6e220020),
    native!("uaddl size 1 q 0", 0x2e620020),
    native!("uaddl size 1 q 1", 0x6e620020),
    native!("uaddl size 2 q 0", 0x2ea20020),
    native!("uaddl size 2 q 1", 0x6ea20020),
    native!("saddw size 0 q 0", 0x0e221020),
    native!("saddw size 0 q 1", 0x4e221020),
    native!("saddw size 1 q 0", 0x0e621020),
    native!("saddw size 1 q 1", 0x4e621020),
    native!("saddw size 2 q 0", 0x0ea21020),
    native!("saddw size 2 q 1", 0x4ea21020),
    native!("uaddw size 0 q 0", 0x2e221020),
    native!("uaddw size 0 q 1", 0x6e221020),
    native!("uaddw size 1 q 0", 0x2e621020),
    native!("uaddw size 1 q 1", 0x6e621020),
    native!("uaddw size 2 q 0", 0x2ea21020),
    native!("uaddw size 2 q 1", 0x6ea21020),
    native!("ssubl size 0 q 0", 0x0e222020),
    native!("ssubl size 0 q 1", 0x4e222020),
    native!("ssubl size 1 q 0", 0x0e622020),
    native!("ssubl size 1 q 1", 0x4e622020),
    native!("ssubl size 2 q 0", 0x0ea22020),
    native!("ssubl size 2 q 1", 0x4ea22020),
    native!("usubl size 0 q 0", 0x2e222020),
    native!("usubl size 0 q 1", 0x6e222020),
    native!("usubl size 1 q 0", 0x2e622020),
    native!("usubl size 1 q 1", 0x6e622020),
    native!("usubl size 2 q 0", 0x2ea22020),
    native!("usubl size 2 q 1", 0x6ea22020),
    native!("ssubw size 0 q 0", 0x0e223020),
    native!("ssubw size 0 q 1", 0x4e223020),
    native!("ssubw size 1 q 0", 0x0e623020),
    native!("ssubw size 1 q 1", 0x4e623020),
    native!("ssubw size 2 q 0", 0x0ea23020),
    native!("ssubw size 2 q 1", 0x4ea23020),
    native!("usubw size 0 q 0", 0x2e223020),
    native!("usubw size 0 q 1", 0x6e223020),
    native!("usubw size 1 q 0", 0x2e623020),
    native!("usubw size 1 q 1", 0x6e623020),
    native!("usubw size 2 q 0", 0x2ea23020),
    native!("usubw size 2 q 1", 0x6ea23020),
    native!("addhn size 0 q 0", 0x0e224020),
    native!("addhn size 0 q 1", 0x4e224020),
    native!("addhn size 1 q 0", 0x0e624020),
    native!("addhn size 1 q 1", 0x4e624020),
    native!("addhn size 2 q 0", 0x0ea24020),
    native!("addhn size 2 q 1", 0x4ea24020),
    native!("raddhn size 0 q 0", 0x2e224020),
    native!("raddhn size 0 q 1", 0x6e224020),
    native!("raddhn size 1 q 0", 0x2e624020),
    native!("raddhn size 1 q 1", 0x6e624020),
    native!("raddhn size 2 q 0", 0x2ea24020),
    native!("raddhn size 2 q 1", 0x6ea24020),
    native!("sabal size 0 q 0", 0x0e225020),
    native!("sabal size 0 q 1", 0x4e225020),
    native!("sabal size 1 q 0", 0x0e625020),
    native!("sabal size 1 q 1", 0x4e625020),
    native!("sabal size 2 q 0", 0x0ea25020),
    native!("sabal size 2 q 1", 0x4ea25020),
    native!("uabal size 0 q 0", 0x2e225020),
    native!("uabal size 0 q 1", 0x6e225020),
    native!("uabal size 1 q 0", 0x2e625020),
    native!("uabal size 1 q 1", 0x6e625020),
    native!("uabal size 2 q 0", 0x2ea25020),
    native!("uabal size 2 q 1", 0x6ea25020),
    native!("subhn size 0 q 0", 0x0e226020),
    native!("subhn size 0 q 1", 0x4e226020),
    native!("subhn size 1 q 0", 0x0e626020),
    native!("subhn size 1 q 1", 0x4e626020),
    native!("subhn size 2 q 0", 0x0ea26020),
    native!("subhn size 2 q 1", 0x4ea26020),
    native!("rsubhn size 0 q 0", 0x2e226020),
    native!("rsubhn size 0 q 1", 0x6e226020),
    native!("rsubhn size 1 q 0", 0x2e626020),
    native!("rsubhn size 1 q 1", 0x6e626020),
    native!("rsubhn size 2 q 0", 0x2ea26020),
    native!("rsubhn size 2 q 1", 0x6ea26020),
    native!("sabdl size 0 q 0", 0x0e227020),
    native!("sabdl size 0 q 1", 0x4e227020),
    native!("sabdl size 1 q 0", 0x0e627020),
    native!("sabdl size 1 q 1", 0x4e627020),
    native!("sabdl size 2 q 0", 0x0ea27020),
    native!("sabdl size 2 q 1", 0x4ea27020),
    native!("uabdl size 0 q 0", 0x2e227020),
    native!("uabdl size 0 q 1", 0x6e227020),
    native!("uabdl size 1 q 0", 0x2e627020),
    native!("uabdl size 1 q 1", 0x6e627020),
    native!("uabdl size 2 q 0", 0x2ea27020),
    native!("uabdl size 2 q 1", 0x6ea27020),
    native!("smlal size 0 q 0", 0x0e228020),
    native!("smlal size 0 q 1", 0x4e228020),
    native!("smlal size 1 q 0", 0x0e628020),
    native!("smlal size 1 q 1", 0x4e628020),
    native!("smlal size 2 q 0", 0x0ea28020),
    native!("smlal size 2 q 1", 0x4ea28020),
    native!("umlal size 0 q 0", 0x2e228020),
    native!("umlal size 0 q 1", 0x6e228020),
    native!("umlal size 1 q 0", 0x2e628020),
    native!("umlal size 1 q 1", 0x6e628020),
    native!("umlal size 2 q 0", 0x2ea28020),
    native!("umlal size 2 q 1", 0x6ea28020),
    native!("smlsl size 0 q 0", 0x0e22a020),
    native!("smlsl size 0 q 1", 0x4e22a020),
    native!("smlsl size 1 q 0", 0x0e62a020),
    native!("smlsl size 1 q 1", 0x4e62a020),
    native!("smlsl size 2 q 0", 0x0ea2a020),
    native!("smlsl size 2 q 1", 0x4ea2a020),
    native!("umlsl size 0 q 0", 0x2e22a020),
    native!("umlsl size 0 q 1", 0x6e22a020),
    native!("umlsl size 1 q 0", 0x2e62a020),
    native!("umlsl size 1 q 1", 0x6e62a020),
    native!("umlsl size 2 q 0", 0x2ea2a020),
    native!("umlsl size 2 q 1", 0x6ea2a020),
    native!("smull size 0 q 0", 0x0e22c020),
    native!("smull size 0 q 1", 0x4e22c020),
    native!("smull size 1 q 0", 0x0e62c020),
    native!("smull size 1 q 1", 0x4e62c020),
    native!("smull size 2 q 0", 0x0ea2c020),
    native!("smull size 2 q 1", 0x4ea2c020),
    native!("umull size 0 q 0", 0x2e22c020),
    native!("umull size 0 q 1", 0x6e22c020),
    native!("umull size 1 q 0", 0x2e62c020),
    native!("umull size 1 q 1", 0x6e62c020),
    native!("umull size 2 q 0", 0x2ea2c020),
    native!("umull size 2 q 1", 0x6ea2c020),
    native!("fcvtz scalar, unsigned 0, double 0", 0x5ea1b820),
    native!("fcvtz vector, unsigned 0, double 0, q 0", 0x0ea1b820),
    native!("fcvtz vector, unsigned 0, double 0, q 1", 0x4ea1b820),
    native!("fcvtz scalar, unsigned 0, double 1", 0x5ee1b820),
    native!("fcvtz vector, unsigned 0, double 1, q 1", 0x4ee1b820),
    native!("fcvtz scalar, unsigned 1, double 0", 0x7ea1b820),
    native!("fcvtz vector, unsigned 1, double 0, q 0", 0x2ea1b820),
    native!("fcvtz vector, unsigned 1, double 0, q 1", 0x6ea1b820),
    native!("fcvtz scalar, unsigned 1, double 1", 0x7ee1b820),
    native!("fcvtz vector, unsigned 1, double 1, q 1", 0x6ee1b820),
    native!("cvtf scalar, unsigned 0, double 0", 0x5e21d820),
    native!("cvtf vector, unsigned 0, double 0, q 0", 0x0e21d820),
    native!("cvtf vector, unsigned 0, double 0, q 1", 0x4e21d820),
    native!("cvtf scalar, unsigned 0, double 1", 0x5e61d820),
    native!("cvtf vector, unsigned 0, double 1, q 1", 0x4e61d820),
    native!("cvtf scalar, unsigned 1, double 0", 0x7e21d820),
    native!("cvtf vector, unsigned 1, double 0, q 0", 0x2e21d820),
    native!("cvtf vector, unsigned 1, double 0, q 1", 0x6e21d820),
    native!("cvtf scalar, unsigned 1, double 1", 0x7e61d820),
    native!("cvtf vector, unsigned 1, double 1, q 1", 0x6e61d820),
    native!("shll size 0 q 0", 0x2e213820),
    native!("shll size 0 q 1", 0x6e213820),
    native!("shll size 1 q 0", 0x2e613820),
    native!("shll size 1 q 1", 0x6e613820),
    native!("shll size 2 q 0", 0x2ea13820),
    native!("shll size 2 q 1", 0x6ea13820),
    native!("cmgt zero of one lane", 0x5ee08820),
    native!("cmge zero of one lane", 0x7ee08820),
    native!("cmeq zero of one lane", 0x5ee09820),
    native!("cmle zero of one lane", 0x7ee09820),
    native!("cmlt zero of one lane", 0x5ee0a820),
    native!("abs of one lane", 0x5ee0b820),
    native!("neg of one lane", 0x7ee0b820),
    native!("cmgt of one lane", 0x5ee23420),
    native!("cmhi of one lane", 0x7ee23420),
    native!("cmge of one lane", 0x5ee23c20),
    native!("cmhs of one lane", 0x7ee23c20),
    native!("cmtst of one lane", 0x5ee28c20),
    native!("cmeq of one lane", 0x7ee28c20),
    native!("scvtf of one lane, 64 bits, 1 behind the point", 0x5f7fe420),
    native!("scvtf 64 bits, 1 behind the point", 0x4f7fe420),
    native!("scvtf of one lane, 32 bits, 1 behind the point", 0x5f3fe420),
    native!("scvtf 32 bits, 1 behind the point, q 0", 0x0f3fe420),
    native!("scvtf 32 bits, 1 behind the point, q 1", 0x4f3fe420),
    native!("scvtf of one lane, 64 bits, 6 behind the point", 0x5f7ae420),
    native!("scvtf 64 bits, 6 behind the point", 0x4f7ae420),
    native!("scvtf of one lane, 32 bits, 6 behind the point", 0x5f3ae420),
    native!("scvtf 32 bits, 6 behind the point, q 0", 0x0f3ae420),
    native!("scvtf 32 bits, 6 behind the point, q 1", 0x4f3ae420),
    native!(
        "scvtf of one lane, 64 bits, 31 behind the point",
        0x5f61e420
    ),
    native!("scvtf 64 bits, 31 behind the point", 0x4f61e420),
    native!(
        "scvtf of one lane, 32 bits, 31 behind the point",
        0x5f21e420
    ),
    native!("scvtf 32 bits, 31 behind the point, q 0", 0x0f21e420),
    native!("scvtf 32 bits, 31 behind the point, q 1", 0x4f21e420),
    native!(
        "scvtf of one lane, 64 bits, 32 behind the point",
        0x5f60e420
    ),
    native!("scvtf 64 bits, 32 behind the point", 0x4f60e420),
    native!(
        "scvtf of one lane, 32 bits, 32 behind the point",
        0x5f20e420
    ),
    native!("scvtf 32 bits, 32 behind the point, q 0", 0x0f20e420),
    native!("scvtf 32 bits, 32 behind the point, q 1", 0x4f20e420),
    native!(
        "scvtf of one lane, 64 bits, 63 behind the point",
        0x5f41e420
    ),
    native!("scvtf 64 bits, 63 behind the point", 0x4f41e420),
    native!(
        "scvtf of one lane, 64 bits, 64 behind the point",
        0x5f40e420
    ),
    native!("scvtf 64 bits, 64 behind the point", 0x4f40e420),
    native!("ucvtf of one lane, 64 bits, 1 behind the point", 0x7f7fe420),
    native!("ucvtf 64 bits, 1 behind the point", 0x6f7fe420),
    native!("ucvtf of one lane, 32 bits, 1 behind the point", 0x7f3fe420),
    native!("ucvtf 32 bits, 1 behind the point, q 0", 0x2f3fe420),
    native!("ucvtf 32 bits, 1 behind the point, q 1", 0x6f3fe420),
    native!("ucvtf of one lane, 64 bits, 6 behind the point", 0x7f7ae420),
    native!("ucvtf 64 bits, 6 behind the point", 0x6f7ae420),
    native!("ucvtf of one lane, 32 bits, 6 behind the point", 0x7f3ae420),
    native!("ucvtf 32 bits, 6 behind the point, q 0", 0x2f3ae420),
    native!("ucvtf 32 bits, 6 behind the point, q 1", 0x6f3ae420),
    native!(
        "ucvtf of one lane, 64 bits, 31 behind the point",
        0x7f61e420
    ),
    native!("ucvtf 64 bits, 31 behind the point", 0x6f61e420),
    native!(
        "ucvtf of one lane, 32 bits, 31 behind the point",
        0x7f21e420
    ),
    native!("ucvtf 32 bits, 31 behind the point, q 0", 0x2f21e420),
    native!("ucvtf 32 bits, 31 behind the point, q 1", 0x6f21e420),
    native!(
        "ucvtf of one lane, 64 bits, 32 behind the point",
        0x7f60e420
    ),
    native!("ucvtf 64 bits, 32 behind the point", 0x6f60e420),
    native!(
        "ucvtf of one lane, 32 bits, 32 behind the point",
        0x7f20e420
    ),
    native!("ucvtf 32 bits, 32 behind the point, q 0", 0x2f20e420),
    native!("ucvtf 32 bits, 32 behind the point, q 1", 0x6f20e420),
    native!(
        "ucvtf of one lane, 64 bits, 63 behind the point",
        0x7f41e420
    ),
    native!("ucvtf 64 bits, 63 behind the point", 0x6f41e420),
    native!(
        "ucvtf of one lane, 64 bits, 64 behind the point",
        0x7f40e420
    ),
    native!("ucvtf 64 bits, 64 behind the point", 0x6f40e420),
    native!(
        "fcvtzs of one lane, 64 bits, 1 behind the point",
        0x5f7ffc20
    ),
    native!("fcvtzs 64 bits, 1 behind the point", 0x4f7ffc20),
    native!(
        "fcvtzs of one lane, 32 bits, 1 behind the point",
        0x5f3ffc20
    ),
    native!("fcvtzs 32 bits, 1 behind the point, q 0", 0x0f3ffc20),
    native!("fcvtzs 32 bits, 1 behind the point, q 1", 0x4f3ffc20),
    native!(
        "fcvtzs of one lane, 64 bits, 6 behind the point",
        0x5f7afc20
    ),
    native!("fcvtzs 64 bits, 6 behind the point", 0x4f7afc20),
    native!(
        "fcvtzs of one lane, 32 bits, 6 behind the point",
        0x5f3afc20
    ),
    native!("fcvtzs 32 bits, 6 behind the point, q 0", 0x0f3afc20),
    native!("fcvtzs 32 bits, 6 behind the point, q 1", 0x4f3afc20),
    native!(
        "fcvtzs of one lane, 64 bits, 31 behind the point",
        0x5f61fc20
    ),
    native!("fcvtzs 64 bits, 31 behind the point", 0x4f61fc20),
    native!(
        "fcvtzs of one lane, 32 bits, 31 behind the point",
        0x5f21fc20
    ),
    native!("fcvtzs 32 bits, 31 behind the point, q 0", 0x0f21fc20),
    native!("fcvtzs 32 bits, 31 behind the point, q 1", 0x4f21fc20),
    native!(
        "fcvtzs of one lane, 64 bits, 32 behind the point",
        0x5f60fc20
    ),
    native!("fcvtzs 64 bits, 32 behind the point", 0x4f60fc20),
    native!(
        "fcvtzs of one lane, 32 bits, 32 behind the point",
        0x5f20fc20
    ),
    native!("fcvtzs 32 bits, 32 behind the point, q 0", 0x0f20fc20),
    native!("fcvtzs 32 bits, 32 behind the point, q 1", 0x4f20fc20),
    native!(
        "fcvtzs of one lane, 64 bits, 63 behind the point",
        0x5f41fc20
    ),
    native!("fcvtzs 64 bits, 63 behind the point", 0x4f41fc20),
    native!(
        "fcvtzs of one lane, 64 bits, 64 behind the point",
        0x5f40fc20
    ),
    native!("fcvtzs 64 bits, 64 behind the point", 0x4f40fc20),
    native!(
        "fcvtzu of one lane, 64 bits, 1 behind the point",
        0x7f7ffc20
    ),
    native!("fcvtzu 64 bits, 1 behind the point", 0x6f7ffc20),
    native!(
        "fcvtzu of one lane, 32 bits, 1 behind the point",
        0x7f3ffc20
    ),
    native!("fcvtzu 32 bits, 1 behind the point, q 0", 0x2f3ffc20),
    native!("fcvtzu 32 bits, 1 behind the point, q 1", 0x6f3ffc20),
    native!(
        "fcvtzu of one lane, 64 bits, 6 behind the point",
        0x7f7afc20
    ),
    native!("fcvtzu 64 bits, 6 behind the point", 0x6f7afc20),
    native!(
        "fcvtzu of one lane, 32 bits, 6 behind the point",
        0x7f3afc20
    ),
    native!("fcvtzu 32 bits, 6 behind the point, q 0", 0x2f3afc20),
    native!("fcvtzu 32 bits, 6 behind the point, q 1", 0x6f3afc20),
    native!(
        "fcvtzu of one lane, 64 bits, 31 behind the point",
        0x7f61fc20
    ),
    native!("fcvtzu 64 bits, 31 behind the point", 0x6f61fc20),
    native!(
        "fcvtzu of one lane, 32 bits, 31 behind the point",
        0x7f21fc20
    ),
    native!("fcvtzu 32 bits, 31 behind the point, q 0", 0x2f21fc20),
    native!("fcvtzu 32 bits, 31 behind the point, q 1", 0x6f21fc20),
    native!(
        "fcvtzu of one lane, 64 bits, 32 behind the point",
        0x7f60fc20
    ),
    native!("fcvtzu 64 bits, 32 behind the point", 0x6f60fc20),
    native!(
        "fcvtzu of one lane, 32 bits, 32 behind the point",
        0x7f20fc20
    ),
    native!("fcvtzu 32 bits, 32 behind the point, q 0", 0x2f20fc20),
    native!("fcvtzu 32 bits, 32 behind the point, q 1", 0x6f20fc20),
    native!(
        "fcvtzu of one lane, 64 bits, 63 behind the point",
        0x7f41fc20
    ),
    native!("fcvtzu 64 bits, 63 behind the point", 0x6f41fc20),
    native!(
        "fcvtzu of one lane, 64 bits, 64 behind the point",
        0x7f40fc20
    ),
    native!("fcvtzu 64 bits, 64 behind the point", 0x6f40fc20),
    native!("fmaxnm double 0 q 0", 0x0e22c420),
    native!("fmaxnm double 0 q 1", 0x4e22c420),
    native!("fmaxnm double 1 q 1", 0x4e62c420),
    native!("fminnm double 0 q 0", 0x0ea2c420),
    native!("fminnm double 0 q 1", 0x4ea2c420),
    native!("fminnm double 1 q 1", 0x4ee2c420),
    native!("fmla double 0 q 0", 0x0e22cc20),
    native!("fmla double 0 q 1", 0x4e22cc20),
    native!("fmla double 1 q 1", 0x4e62cc20),
    native!("fmls double 0 q 0", 0x0ea2cc20),
    native!("fmls double 0 q 1", 0x4ea2cc20),
    native!("fmls double 1 q 1", 0x4ee2cc20),
    native!("fadd double 0 q 0", 0x0e22d420),
    native!("fadd double 0 q 1", 0x4e22d420),
    native!("fadd double 1 q 1", 0x4e62d420),
    native!("fsub double 0 q 0", 0x0ea2d420),
    native!("fsub double 0 q 1", 0x4ea2d420),
    native!("fsub double 1 q 1", 0x4ee2d420),
    native!("fmulx double 0 q 0", 0x0e22dc20),
    native!("fmulx double 0 q 1", 0x4e22dc20),
    native!("fmulx of one lane, double 0", 0x5e22dc20),
    native!("fmulx double 1 q 1", 0x4e62dc20),
    native!("fmulx of one lane, double 1", 0x5e62dc20),
    native!("fcmeq double 0 q 0", 0x0e22e420),
    native!("fcmeq double 0 q 1", 0x4e22e420),
    native!("fcmeq of one lane, double 0", 0x5e22e420),
    native!("fcmeq double 1 q 1", 0x4e62e420),
    native!("fcmeq of one lane, double 1", 0x5e62e420),
    native!("fmax double 0 q 0", 0x0e22f420),
    native!("fmax double 0 q 1", 0x4e22f420),
    native!("fmax double 1 q 1", 0x4e62f420),
    native!("fmin double 0 q 0", 0x0ea2f420),
    native!("fmin double 0 q 1", 0x4ea2f420),
    native!("fmin double 1 q 1", 0x4ee2f420),
    native!("fmaxnmp double 0 q 0", 0x2e22c420),
    native!("fmaxnmp double 0 q 1", 0x6e22c420),
    native!("fmaxnmp double 1 q 1", 0x6e62c420),
    native!("fminnmp double 0 q 0", 0x2ea2c420),
    native!("fminnmp double 0 q 1", 0x6ea2c420),
    native!("fminnmp double 1 q 1", 0x6ee2c420),
    native!("faddp double 0 q 0", 0x2e22d420),
    native!("faddp double 0 q 1", 0x6e22d420),
    native!("faddp double 1 q 1", 0x6e62d420),
    native!("fabd double 0 q 0", 0x2ea2d420),
    native!("fabd double 0 q 1", 0x6ea2d420),
    native!("fabd of one lane, double 0", 0x7ea2d420),
    native!("fabd double 1 q 1", 0x6ee2d420),
    native!("fabd of one lane, double 1", 0x7ee2d420),
    native!("fmul double 0 q 0", 0x2e22dc20),
    native!("fmul double 0 q 1", 0x6e22dc20),
    native!("fmul double 1 q 1", 0x6e62dc20),
    native!("fcmge double 0 q 0", 0x2e22e420),
    native!("fcmge double 0 q 1", 0x6e22e420),
    native!("fcmge of one lane, double 0", 0x7e22e420),
    native!("fcmge double 1 q 1", 0x6e62e420),
    native!("fcmge of one lane, double 1", 0x7e62e420),
    native!("fcmgt double 0 q 0", 0x2ea2e420),
    native!("fcmgt double 0 q 1", 0x6ea2e420),
    native!("fcmgt of one lane, double 0", 0x7ea2e420),
    native!("fcmgt double 1 q 1", 0x6ee2e420),
    native!("fcmgt of one lane, double 1", 0x7ee2e420),
    native!("facge double 0 q 0", 0x2e22ec20),
    native!("facge double 0 q 1", 0x6e22ec20),
    native!("facge of one lane, double 0", 0x7e22ec20),
    native!("facge double 1 q 1", 0x6e62ec20),
    native!("facge of one lane, double 1", 0x7e62ec20),
    native!("facgt double 0 q 0", 0x2ea2ec20),
    native!("facgt double 0 q 1", 0x6ea2ec20),
    native!("facgt of one lane, double 0", 0x7ea2ec20),
    native!("facgt double 1 q 1", 0x6ee2ec20),
    native!("facgt of one lane, double 1", 0x7ee2ec20),
    native!("fmaxp double 0 q 0", 0x2e22f420),
    native!("fmaxp double 0 q 1", 0x6e22f420),
    native!("fmaxp double 1 q 1", 0x6e62f420),
    native!("fminp double 0 q 0", 0x2ea2f420),
    native!("fminp double 0 q 1", 0x6ea2f420),
    native!("fminp double 1 q 1", 0x6ee2f420),
    native!("fdiv double 0 q 0", 0x2e22fc20),
    native!("fdiv double 0 q 1", 0x6e22fc20),
    native!("fdiv double 1 q 1", 0x6e62fc20),
    native!("frintn double 0 q 0", 0x0e218820),
    native!("frintn double 0 q 1", 0x4e218820),
    native!("frintn double 1 q 1", 0x4e618820),
    native!("frintm double 0 q 0", 0x0e219820),
    native!("frintm double 0 q 1", 0x4e219820),
    native!("frintm double 1 q 1", 0x4e619820),
    native!("frintp double 0 q 0", 0x0ea18820),
    native!("frintp double 0 q 1", 0x4ea18820),
    native!("frintp double 1 q 1", 0x4ee18820),
    native!("frintz double 0 q 0", 0x0ea19820),
    native!("frintz double 0 q 1", 0x4ea19820),
    native!("frintz double 1 q 1", 0x4ee19820),
    native!("frinta double 0 q 0", 0x2e218820),
    native!("frinta double 0 q 1", 0x6e218820),
    native!("frinta double 1 q 1", 0x6e618820),
    native!("frintx double 0 q 0", 0x2e219820),
    native!("frintx double 0 q 1", 0x6e219820),
    native!("frintx double 1 q 1", 0x6e619820),
    native!("frinti double 0 q 0", 0x2ea19820),
    native!("frinti double 0 q 1", 0x6ea19820),
    native!("frinti double 1 q 1", 0x6ee19820),
    native!("fcvtns double 0 q 0", 0x0e21a820),
    native!("fcvtns double 0 q 1", 0x4e21a820),
    native!("fcvtns of one lane, double 0", 0x5e21a820),
    native!("fcvtns double 1 q 1", 0x4e61a820),
    native!("fcvtns of one lane, double 1", 0x5e61a820),
    native!("fcvtms double 0 q 0", 0x0e21b820),
    native!("fcvtms double 0 q 1", 0x4e21b820),
    native!("fcvtms of one lane, double 0", 0x5e21b820),
    native!("fcvtms double 1 q 1", 0x4e61b820),
    native!("fcvtms of one lane, double 1", 0x5e61b820),
    native!("fcvtas double 0 q 0", 0x0e21c820),
    native!("fcvtas double 0 q 1", 0x4e21c820),
    native!("fcvtas of one lane, double 0", 0x5e21c820),
    native!("fcvtas double 1 q 1", 0x4e61c820),
    native!("fcvtas of one lane, double 1", 0x5e61c820),
    native!("fcvtps double 0 q 0", 0x0ea1a820),
    native!("fcvtps double 0 q 1", 0x4ea1a820),
    native!("fcvtps of one lane, double 0", 0x5ea1a820),
    native!("fcvtps double 1 q 1", 0x4ee1a820),
    native!("fcvtps of one lane, double 1", 0x5ee1a820),
    native!("fcvtnu double 0 q 0", 0x2e21a820),
    native!("fcvtnu double 0 q 1", 0x6e21a820),
    native!("fcvtnu of one lane, double 0", 0x7e21a820),
    native!("fcvtnu double 1 q 1", 0x6e61a820),
    native!("fcvtnu of one lane, double 1", 0x7e61a820),
    native!("fcvtmu double 0 q 0", 0x2e21b820),
    native!("fcvtmu double 0 q 1", 0x6e21b820),
    native!("fcvtmu of one lane, double 0", 0x7e21b820),
    native!("fcvtmu double 1 q 1", 0x6e61b820),
    native!("fcvtmu of one lane, double 1", 0x7e61b820),
    native!("fcvtau double 0 q 0", 0x2e21c820),
    native!("fcvtau double 0 q 1", 0x6e21c820),
    native!("fcvtau of one lane, double 0", 0x7e21c820),
    native!("fcvtau double 1 q 1", 0x6e61c820),
    native!("fcvtau of one lane, double 1", 0x7e61c820),
    native!("fcvtpu double 0 q 0", 0x2ea1a820),
    native!("fcvtpu double 0 q 1", 0x6ea1a820),
    native!("fcvtpu of one lane, double 0", 0x7ea1a820),
    native!("fcvtpu double 1 q 1", 0x6ee1a820),
    native!("fcvtpu of one lane, double 1", 0x7ee1a820),
    native!("fcmgt zero double 0 q 0", 0x0ea0c820),
    native!("fcmgt zero double 0 q 1", 0x4ea0c820),
    native!("fcmgt zero of one lane, double 0", 0x5ea0c820),
    native!("fcmgt zero double 1 q 1", 0x4ee0c820),
    native!("fcmgt zero of one lane, double 1", 0x5ee0c820),
    native!("fcmeq zero double 0 q 0", 0x0ea0d820),
    native!("fcmeq zero double 0 q 1", 0x4ea0d820),
    native!("fcmeq zero of one lane, double 0", 0x5ea0d820),
    native!("fcmeq zero double 1 q 1", 0x4ee0d820),
    native!("fcmeq zero of one lane, double 1", 0x5ee0d820),
    native!("fcmlt zero double 0 q 0", 0x0ea0e820),
    native!("fcmlt zero double 0 q 1", 0x4ea0e820),
    native!("fcmlt zero of one lane, double 0", 0x5ea0e820),
    native!("fcmlt zero double 1 q 1", 0x4ee0e820),
    native!("fcmlt zero of one lane, double 1", 0x5ee0e820),
    native!("fcmge zero double 0 q 0", 0x2ea0c820),
    native!("fcmge zero double 0 q 1", 0x6ea0c820),
    native!("fcmge zero of one lane, double 0", 0x7ea0c820),
    native!("fcmge zero double 1 q 1", 0x6ee0c820),
    native!("fcmge zero of one lane, double 1", 0x7ee0c820),
    native!("fcmle zero double 0 q 0", 0x2ea0d820),
    native!("fcmle zero double 0 q 1", 0x6ea0d820),
    native!("fcmle zero of one lane, double 0", 0x7ea0d820),
    native!("fcmle zero double 1 q 1", 0x6ee0d820),
    native!("fcmle zero of one lane, double 1", 0x7ee0d820),
    native!("fabs double 0 q 0", 0x0ea0f820),
    native!("fabs double 0 q 1", 0x4ea0f820),
    native!("fabs double 1 q 1", 0x4ee0f820),
    native!("fneg double 0 q 0", 0x2ea0f820),
    native!("fneg double 0 q 1", 0x6ea0f820),
    native!("fneg double 1 q 1", 0x6ee0f820),
    native!("fsqrt double 0 q 0", 0x2ea1f820),
    native!("fsqrt double 0 q 1", 0x6ea1f820),
    native!("fsqrt double 1 q 1", 0x6ee1f820),
    native!("fcvtn q 0", 0x0e616820),
    native!("fcvtl q 0", 0x0e617820),
    native!("fcvtn q 1", 0x4e616820),
    native!("fcvtl q 1", 0x4e617820),
    native!("fmla by lane 0, double 0 q 0", 0x0f821020),
    native!("fmla by lane 1, double 0 q 0", 0x0fa21020),
    native!("fmla by lane 2, double 0 q 0", 0x0f821820),
    native!("fmla by lane 3, double 0 q 0", 0x0fa21820),
    native!("fmla by lane 0, double 0 q 1", 0x4f821020),
    native!("fmla by lane 1, double 0 q 1", 0x4fa21020),
    native!("fmla by lane 2, double 0 q 1", 0x4f821820),
    native!("fmla by lane 3, double 0 q 1", 0x4fa21820),
    native!("fmla of one lane by lane 0, double 0", 0x5f821020),
    native!("fmla of one lane by lane 3, double 0", 0x5fa21820),
    native!("fmla by lane 0, double 1 q 1", 0x4fc21020),
    native!("fmla by lane 1, double 1 q 1", 0x4fc21820),
    native!("fmla of one lane by lane 0, double 1", 0x5fc21020),
    native!("fmla of one lane by lane 1, double 1", 0x5fc21820),
    native!("fmls by lane 0, double 0 q 0", 0x0f825020),
    native!("fmls by lane 1, double 0 q 0", 0x0fa25020),
    native!("fmls by lane 2, double 0 q 0", 0x0f825820),
    native!("fmls by lane 3, double 0 q 0", 0x0fa25820),
    native!("fmls by lane 0, double 0 q 1", 0x4f825020),
    native!("fmls by lane 1, double 0 q 1", 0x4fa25020),
    native!("fmls by lane 2, double 0 q 1", 0x4f825820),
    native!("fmls by lane 3, double 0 q 1", 0x4fa25820),
    native!("fmls of one lane by lane 0, double 0", 0x5f825020),
    native!("fmls of one lane by lane 3, double 0", 0x5fa25820),
    native!("fmls by lane 0, double 1 q 1", 0x4fc25020),
    native!("fmls by lane 1, double 1 q 1", 0x4fc25820),
    native!("fmls of one lane by lane 0, double 1", 0x5fc25020),
    native!("fmls of one lane by lane 1, double 1", 0x5fc25820),
    native!("fmul by lane 0, double 0 q 0", 0x0f829020),
    native!("fmul by lane 1, double 0 q 0", 0x0fa29020),
    native!("fmul by lane 2, double 0 q 0", 0x0f829820),
    native!("fmul by lane 3, double 0 q 0", 0x0fa29820),
    native!("fmul by lane 0, double 0 q 1", 0x4f829020),
    native!("fmul by lane 1, double 0 q 1", 0x4fa29020),
    native!("fmul by lane 2, double 0 q 1", 0x4f829820),
    native!("fmul by lane 3, double 0 q 1", 0x4fa29820),
    native!("fmul of one lane by lane 0, double 0", 0x5f829020),
    native!("fmul of one lane by lane 3, double 0", 0x5fa29820),
    native!("fmul by lane 0, double 1 q 1", 0x4fc29020),
    native!("fmul by lane 1, double 1 q 1", 0x4fc29820),
    native!("fmul of one lane by lane 0, double 1", 0x5fc29020),
    native!("fmul of one lane by lane 1, double 1", 0x5fc29820),
    native!("fmulx by lane 0, double 0 q 0", 0x2f829020),
    native!("fmulx by lane 1, double 0 q 0", 0x2fa29020),
    native!("fmulx by lane 2, double 0 q 0", 0x2f829820),
    native!("fmulx by lane 3, double 0 q 0", 0x2fa29820),
    native!("fmulx by lane 0, double 0 q 1", 0x6f829020),
    native!("fmulx by lane 1, double 0 q 1", 0x6fa29020),
    native!("fmulx by lane 2, double 0 q 1", 0x6f829820),
    native!("fmulx by lane 3, double 0 q 1", 0x6fa29820),
    native!("fmulx of one lane by lane 0, double 0", 0x7f829020),
    native!("fmulx of one lane by lane 3, double 0", 0x7fa29820),
    native!("fmulx by lane 0, double 1 q 1", 0x6fc29020),
    native!("fmulx by lane 1, double 1 q 1", 0x6fc29820),
    native!("fmulx of one lane by lane 0, double 1", 0x7fc29020),
    native!("fmulx of one lane by lane 1, double 1", 0x7fc29820),
    native!("faddp of the two lanes, double 0", 0x7e30d820),
    native!("faddp of the two lanes, double 1", 0x7e70d820),
    native!("fmaxp of the two lanes, double 0", 0x7e30f820),
    native!("fmaxp of the two lanes, double 1", 0x7e70f820),
    native!("fminp of the two lanes, double 0", 0x7eb0f820),
    native!("fminp of the two lanes, double 1", 0x7ef0f820),
    native!("fmaxnmp of the two lanes, double 0", 0x7e30c820),
    native!("fmaxnmp of the two lanes, double 1", 0x7e70c820),
    native!("fminnmp of the two lanes, double 0", 0x7eb0c820),
    native!("fminnmp of the two lanes, double 1", 0x7ef0c820),
];

#[test]
fn vector_instructions_are_the_machines() {
    let mut g = Gate::setup(Page(vec![0; 2048], Account::new(u64::MAX)), 0).unwrap();
    let mut rng = XorShift(0x243F_6A88_85A3_08D3);
    for (name, w, native) in INSTRUCTIONS {
        for round in 0..400 {
            let mut v = [rng.register(), rng.register(), rng.register()];
            // Sometimes the same register twice.
            if round % 16 == 0 {
                v[2] = v[1];
            }
            for (i, x) in v.iter().enumerate() {
                assert!(g.write(vslot(i as u32), *x as u64));
                assert!(g.write(vslot(i as u32) + 8, (*x >> 64) as u64));
            }
            assert!(
                emulate(&mut g, *w).is_ok(),
                "{name} ({w:#010x}) is not emulated"
            );
            let lo = g.read(vslot(0)).unwrap() as u128;
            let hi = g.read(vslot(0) + 8).unwrap() as u128;
            assert_eq!(
                hi << 64 | lo,
                native(v),
                "{name} ({w:#010x}) of {:#034x}, {:#034x}, {:#034x}",
                v[0],
                v[1],
                v[2]
            );
        }
    }
}

/// What the machine makes of `v0` to `v3`, of the memory `x1` points to
/// and of `x1` itself, with `x2` as it is in the test, with one
/// instruction: how far `x1` moved.
type InMemory = fn(&mut [u128; 4], &mut [u8; 64]) -> u64;

/// What `x2` holds in these tests: a step for the address.
const STEP: u64 = 24;

/// The instruction word `$w` as a function that runs it on the machine.
macro_rules! in_memory {
    ($name:literal, $w:literal) => {
        ($name, $w, {
            fn run(v: &mut [u128; 4], memory: &mut [u8; 64]) -> u64 {
                unsafe {
                    let mut v0: uint8x16_t = core::mem::transmute(v[0]);
                    let mut v1: uint8x16_t = core::mem::transmute(v[1]);
                    let mut v2: uint8x16_t = core::mem::transmute(v[2]);
                    let mut v3: uint8x16_t = core::mem::transmute(v[3]);
                    let start = memory.as_mut_ptr() as u64;
                    let mut x1 = start;
                    asm!(
                        concat!(".inst ", stringify!($w)),
                        inout("v0") v0,
                        inout("v1") v1,
                        inout("v2") v2,
                        inout("v3") v3,
                        inout("x1") x1,
                        in("x2") STEP,
                        options(nostack),
                    );
                    *v = [
                        core::mem::transmute(v0),
                        core::mem::transmute(v1),
                        core::mem::transmute(v2),
                        core::mem::transmute(v3),
                    ];
                    x1 - start
                }
            }
            run as InMemory
        })
    };
}

/// Loads and stores of two to four registers whose elements lie in turn
/// in memory.
const IN_MEMORY: &[(&str, u32, InMemory)] = &[
    in_memory!("ld2 size 0 q 0", 0x0c408020),
    in_memory!("ld2 size 0 q 0, address written back", 0x0cdf8020),
    in_memory!(
        "ld2 size 0 q 0, address written back by a register",
        0x0cc28020
    ),
    in_memory!("ld2 size 1 q 0", 0x0c408420),
    in_memory!("ld2 size 1 q 0, address written back", 0x0cdf8420),
    in_memory!(
        "ld2 size 1 q 0, address written back by a register",
        0x0cc28420
    ),
    in_memory!("ld2 size 2 q 0", 0x0c408820),
    in_memory!("ld2 size 2 q 0, address written back", 0x0cdf8820),
    in_memory!(
        "ld2 size 2 q 0, address written back by a register",
        0x0cc28820
    ),
    in_memory!("ld2 size 0 q 1", 0x4c408020),
    in_memory!("ld2 size 0 q 1, address written back", 0x4cdf8020),
    in_memory!(
        "ld2 size 0 q 1, address written back by a register",
        0x4cc28020
    ),
    in_memory!("ld2 size 1 q 1", 0x4c408420),
    in_memory!("ld2 size 1 q 1, address written back", 0x4cdf8420),
    in_memory!(
        "ld2 size 1 q 1, address written back by a register",
        0x4cc28420
    ),
    in_memory!("ld2 size 2 q 1", 0x4c408820),
    in_memory!("ld2 size 2 q 1, address written back", 0x4cdf8820),
    in_memory!(
        "ld2 size 2 q 1, address written back by a register",
        0x4cc28820
    ),
    in_memory!("ld2 size 3 q 1", 0x4c408c20),
    in_memory!("ld2 size 3 q 1, address written back", 0x4cdf8c20),
    in_memory!(
        "ld2 size 3 q 1, address written back by a register",
        0x4cc28c20
    ),
    in_memory!("ld3 size 0 q 0", 0x0c404020),
    in_memory!("ld3 size 0 q 0, address written back", 0x0cdf4020),
    in_memory!(
        "ld3 size 0 q 0, address written back by a register",
        0x0cc24020
    ),
    in_memory!("ld3 size 1 q 0", 0x0c404420),
    in_memory!("ld3 size 1 q 0, address written back", 0x0cdf4420),
    in_memory!(
        "ld3 size 1 q 0, address written back by a register",
        0x0cc24420
    ),
    in_memory!("ld3 size 2 q 0", 0x0c404820),
    in_memory!("ld3 size 2 q 0, address written back", 0x0cdf4820),
    in_memory!(
        "ld3 size 2 q 0, address written back by a register",
        0x0cc24820
    ),
    in_memory!("ld3 size 0 q 1", 0x4c404020),
    in_memory!("ld3 size 0 q 1, address written back", 0x4cdf4020),
    in_memory!(
        "ld3 size 0 q 1, address written back by a register",
        0x4cc24020
    ),
    in_memory!("ld3 size 1 q 1", 0x4c404420),
    in_memory!("ld3 size 1 q 1, address written back", 0x4cdf4420),
    in_memory!(
        "ld3 size 1 q 1, address written back by a register",
        0x4cc24420
    ),
    in_memory!("ld3 size 2 q 1", 0x4c404820),
    in_memory!("ld3 size 2 q 1, address written back", 0x4cdf4820),
    in_memory!(
        "ld3 size 2 q 1, address written back by a register",
        0x4cc24820
    ),
    in_memory!("ld3 size 3 q 1", 0x4c404c20),
    in_memory!("ld3 size 3 q 1, address written back", 0x4cdf4c20),
    in_memory!(
        "ld3 size 3 q 1, address written back by a register",
        0x4cc24c20
    ),
    in_memory!("ld4 size 0 q 0", 0x0c400020),
    in_memory!("ld4 size 0 q 0, address written back", 0x0cdf0020),
    in_memory!(
        "ld4 size 0 q 0, address written back by a register",
        0x0cc20020
    ),
    in_memory!("ld4 size 1 q 0", 0x0c400420),
    in_memory!("ld4 size 1 q 0, address written back", 0x0cdf0420),
    in_memory!(
        "ld4 size 1 q 0, address written back by a register",
        0x0cc20420
    ),
    in_memory!("ld4 size 2 q 0", 0x0c400820),
    in_memory!("ld4 size 2 q 0, address written back", 0x0cdf0820),
    in_memory!(
        "ld4 size 2 q 0, address written back by a register",
        0x0cc20820
    ),
    in_memory!("ld4 size 0 q 1", 0x4c400020),
    in_memory!("ld4 size 0 q 1, address written back", 0x4cdf0020),
    in_memory!(
        "ld4 size 0 q 1, address written back by a register",
        0x4cc20020
    ),
    in_memory!("ld4 size 1 q 1", 0x4c400420),
    in_memory!("ld4 size 1 q 1, address written back", 0x4cdf0420),
    in_memory!(
        "ld4 size 1 q 1, address written back by a register",
        0x4cc20420
    ),
    in_memory!("ld4 size 2 q 1", 0x4c400820),
    in_memory!("ld4 size 2 q 1, address written back", 0x4cdf0820),
    in_memory!(
        "ld4 size 2 q 1, address written back by a register",
        0x4cc20820
    ),
    in_memory!("ld4 size 3 q 1", 0x4c400c20),
    in_memory!("ld4 size 3 q 1, address written back", 0x4cdf0c20),
    in_memory!(
        "ld4 size 3 q 1, address written back by a register",
        0x4cc20c20
    ),
    in_memory!("st2 size 0 q 0", 0x0c008020),
    in_memory!("st2 size 0 q 0, address written back", 0x0c9f8020),
    in_memory!(
        "st2 size 0 q 0, address written back by a register",
        0x0c828020
    ),
    in_memory!("st2 size 1 q 0", 0x0c008420),
    in_memory!("st2 size 1 q 0, address written back", 0x0c9f8420),
    in_memory!(
        "st2 size 1 q 0, address written back by a register",
        0x0c828420
    ),
    in_memory!("st2 size 2 q 0", 0x0c008820),
    in_memory!("st2 size 2 q 0, address written back", 0x0c9f8820),
    in_memory!(
        "st2 size 2 q 0, address written back by a register",
        0x0c828820
    ),
    in_memory!("st2 size 0 q 1", 0x4c008020),
    in_memory!("st2 size 0 q 1, address written back", 0x4c9f8020),
    in_memory!(
        "st2 size 0 q 1, address written back by a register",
        0x4c828020
    ),
    in_memory!("st2 size 1 q 1", 0x4c008420),
    in_memory!("st2 size 1 q 1, address written back", 0x4c9f8420),
    in_memory!(
        "st2 size 1 q 1, address written back by a register",
        0x4c828420
    ),
    in_memory!("st2 size 2 q 1", 0x4c008820),
    in_memory!("st2 size 2 q 1, address written back", 0x4c9f8820),
    in_memory!(
        "st2 size 2 q 1, address written back by a register",
        0x4c828820
    ),
    in_memory!("st2 size 3 q 1", 0x4c008c20),
    in_memory!("st2 size 3 q 1, address written back", 0x4c9f8c20),
    in_memory!(
        "st2 size 3 q 1, address written back by a register",
        0x4c828c20
    ),
    in_memory!("st3 size 0 q 0", 0x0c004020),
    in_memory!("st3 size 0 q 0, address written back", 0x0c9f4020),
    in_memory!(
        "st3 size 0 q 0, address written back by a register",
        0x0c824020
    ),
    in_memory!("st3 size 1 q 0", 0x0c004420),
    in_memory!("st3 size 1 q 0, address written back", 0x0c9f4420),
    in_memory!(
        "st3 size 1 q 0, address written back by a register",
        0x0c824420
    ),
    in_memory!("st3 size 2 q 0", 0x0c004820),
    in_memory!("st3 size 2 q 0, address written back", 0x0c9f4820),
    in_memory!(
        "st3 size 2 q 0, address written back by a register",
        0x0c824820
    ),
    in_memory!("st3 size 0 q 1", 0x4c004020),
    in_memory!("st3 size 0 q 1, address written back", 0x4c9f4020),
    in_memory!(
        "st3 size 0 q 1, address written back by a register",
        0x4c824020
    ),
    in_memory!("st3 size 1 q 1", 0x4c004420),
    in_memory!("st3 size 1 q 1, address written back", 0x4c9f4420),
    in_memory!(
        "st3 size 1 q 1, address written back by a register",
        0x4c824420
    ),
    in_memory!("st3 size 2 q 1", 0x4c004820),
    in_memory!("st3 size 2 q 1, address written back", 0x4c9f4820),
    in_memory!(
        "st3 size 2 q 1, address written back by a register",
        0x4c824820
    ),
    in_memory!("st3 size 3 q 1", 0x4c004c20),
    in_memory!("st3 size 3 q 1, address written back", 0x4c9f4c20),
    in_memory!(
        "st3 size 3 q 1, address written back by a register",
        0x4c824c20
    ),
    in_memory!("st4 size 0 q 0", 0x0c000020),
    in_memory!("st4 size 0 q 0, address written back", 0x0c9f0020),
    in_memory!(
        "st4 size 0 q 0, address written back by a register",
        0x0c820020
    ),
    in_memory!("st4 size 1 q 0", 0x0c000420),
    in_memory!("st4 size 1 q 0, address written back", 0x0c9f0420),
    in_memory!(
        "st4 size 1 q 0, address written back by a register",
        0x0c820420
    ),
    in_memory!("st4 size 2 q 0", 0x0c000820),
    in_memory!("st4 size 2 q 0, address written back", 0x0c9f0820),
    in_memory!(
        "st4 size 2 q 0, address written back by a register",
        0x0c820820
    ),
    in_memory!("st4 size 0 q 1", 0x4c000020),
    in_memory!("st4 size 0 q 1, address written back", 0x4c9f0020),
    in_memory!(
        "st4 size 0 q 1, address written back by a register",
        0x4c820020
    ),
    in_memory!("st4 size 1 q 1", 0x4c000420),
    in_memory!("st4 size 1 q 1, address written back", 0x4c9f0420),
    in_memory!(
        "st4 size 1 q 1, address written back by a register",
        0x4c820420
    ),
    in_memory!("st4 size 2 q 1", 0x4c000820),
    in_memory!("st4 size 2 q 1, address written back", 0x4c9f0820),
    in_memory!(
        "st4 size 2 q 1, address written back by a register",
        0x4c820820
    ),
    in_memory!("st4 size 3 q 1", 0x4c000c20),
    in_memory!("st4 size 3 q 1, address written back", 0x4c9f0c20),
    in_memory!(
        "st4 size 3 q 1, address written back by a register",
        0x4c820c20
    ),
];

#[test]
fn registers_in_turn_in_memory_are_the_machines() {
    let mut g = Gate::setup(Page(vec![0; 2048], Account::new(u64::MAX)), 0).unwrap();
    let mut rng = XorShift(0x1319_8A2E_0370_7344);
    // Where the memory of these instructions lies in the guest.
    let at = CTX + 0x2000;
    for (name, w, native) in IN_MEMORY {
        for _ in 0..50 {
            let mut v = [
                rng.register(),
                rng.register(),
                rng.register(),
                rng.register(),
            ];
            let mut memory = [0u8; 64];
            for chunk in memory.chunks_mut(16) {
                chunk.copy_from_slice(&rng.register().to_le_bytes());
            }
            for (i, x) in v.iter().enumerate() {
                assert!(g.write(vslot(i as u32), *x as u64));
                assert!(g.write(vslot(i as u32) + 8, (*x >> 64) as u64));
            }
            for (i, chunk) in memory.chunks(8).enumerate() {
                let word = u64::from_le_bytes(chunk.try_into().unwrap());
                assert!(g.write(at + 8 * i as u64, word));
            }
            assert!(g.write(slot(1), at));
            assert!(g.write(slot(2), STEP));
            assert!(
                emulate(&mut g, *w).is_ok(),
                "{name} ({w:#010x}) is not emulated"
            );
            let moved = native(&mut v, &mut memory);
            for (i, x) in v.iter().enumerate() {
                let lo = g.read(vslot(i as u32)).unwrap() as u128;
                let hi = g.read(vslot(i as u32) + 8).unwrap() as u128;
                assert_eq!(hi << 64 | lo, *x, "{name} ({w:#010x}): v{i}");
            }
            for (i, chunk) in memory.chunks(8).enumerate() {
                let word = u64::from_le_bytes(chunk.try_into().unwrap());
                assert_eq!(
                    g.read(at + 8 * i as u64),
                    Some(word),
                    "{name} ({w:#010x}): memory at {}",
                    8 * i
                );
            }
            assert_eq!(
                g.read(slot(1)),
                Some(at + moved),
                "{name} ({w:#010x}): the address"
            );
        }
    }
}

/// What the machine makes of `x1` and `x2` with one instruction that
/// writes `x0`.
type General = fn(u64, u64) -> u64;

/// The instruction word `$w` as a function that runs it on the machine.
macro_rules! general {
    ($name:literal, $w:literal) => {
        ($name, $w, {
            fn run(x1: u64, x2: u64) -> u64 {
                let x0: u64;
                unsafe {
                    asm!(
                        concat!(".inst ", stringify!($w)),
                        out("x0") x0,
                        in("x1") x1,
                        in("x2") x2,
                        options(pure, nomem, nostack),
                    );
                }
                x0
            }
            run as General
        })
    };
}

/// The checksum instructions, which are emulated though they work on
/// general registers: the checker has no rule for them.
const GENERAL: &[(&str, u32, General)] = &[
    general!("crc32 of 1 bytes", 0x1ac24020),
    general!("crc32 of 2 bytes", 0x1ac24420),
    general!("crc32 of 4 bytes", 0x1ac24820),
    general!("crc32 of 8 bytes", 0x9ac24c20),
    general!("crc32c of 1 bytes", 0x1ac25020),
    general!("crc32c of 2 bytes", 0x1ac25420),
    general!("crc32c of 4 bytes", 0x1ac25820),
    general!("crc32c of 8 bytes", 0x9ac25c20),
];

#[test]
fn checksums_are_the_machines() {
    let mut g = Gate::setup(Page(vec![0; 2048], Account::new(u64::MAX)), 0).unwrap();
    let mut rng = XorShift(0xA409_3822_299F_31D0);
    for (name, w, native) in GENERAL {
        for _ in 0..2000 {
            let (x1, x2) = (rng.next(), rng.next());
            assert!(g.write(slot(1), x1));
            assert!(g.write(slot(2), x2));
            assert!(
                emulate(&mut g, *w).is_ok(),
                "{name} ({w:#010x}) is not emulated"
            );
            assert_eq!(
                g.read(slot(0)),
                Some(native(x1, x2)),
                "{name} ({w:#010x}) of {x1:#x}, {x2:#x}"
            );
        }
    }
}

/// What the machine makes of `x2` to `x5` and of the memory `x1` points
/// to, with one instruction.
type Atomic = fn(&mut [u64; 4], &mut [u8; 16]);

/// The instruction word `$w` as a function that runs it on the machine.
macro_rules! atomic {
    ($name:literal, $w:literal) => {
        ($name, $w, {
            fn run(x: &mut [u64; 4], memory: &mut [u8; 16]) {
                unsafe {
                    asm!(
                        concat!(".inst ", stringify!($w)),
                        in("x1") memory.as_mut_ptr(),
                        inout("x2") x[0],
                        inout("x3") x[1],
                        inout("x4") x[2],
                        inout("x5") x[3],
                        options(nostack),
                    );
                }
            }
            run as Atomic
        })
    };
}

/// The atomic instructions of ARMv8.1, with `x2` (and `x3`) for what is
/// compared or put in, `x4` (and `x5`) for what is stored or read, and
/// the memory at `x1`.
const ATOMIC: &[(&str, u32, Atomic)] = &[
    atomic!("ldadd of 1 bytes", 0x38e20024),
    atomic!("ldclr of 1 bytes", 0x38e21024),
    atomic!("ldeor of 1 bytes", 0x38e22024),
    atomic!("ldset of 1 bytes", 0x38e23024),
    atomic!("ldsmax of 1 bytes", 0x38e24024),
    atomic!("ldsmin of 1 bytes", 0x38e25024),
    atomic!("ldumax of 1 bytes", 0x38e26024),
    atomic!("ldumin of 1 bytes", 0x38e27024),
    atomic!("swp of 1 bytes", 0x38e28024),
    atomic!("cas of 1 bytes", 0x08e2fc24),
    atomic!("ldadd of 2 bytes", 0x78e20024),
    atomic!("ldclr of 2 bytes", 0x78e21024),
    atomic!("ldeor of 2 bytes", 0x78e22024),
    atomic!("ldset of 2 bytes", 0x78e23024),
    atomic!("ldsmax of 2 bytes", 0x78e24024),
    atomic!("ldsmin of 2 bytes", 0x78e25024),
    atomic!("ldumax of 2 bytes", 0x78e26024),
    atomic!("ldumin of 2 bytes", 0x78e27024),
    atomic!("swp of 2 bytes", 0x78e28024),
    atomic!("cas of 2 bytes", 0x48e2fc24),
    atomic!("ldadd of 4 bytes", 0xb8e20024),
    atomic!("ldclr of 4 bytes", 0xb8e21024),
    atomic!("ldeor of 4 bytes", 0xb8e22024),
    atomic!("ldset of 4 bytes", 0xb8e23024),
    atomic!("ldsmax of 4 bytes", 0xb8e24024),
    atomic!("ldsmin of 4 bytes", 0xb8e25024),
    atomic!("ldumax of 4 bytes", 0xb8e26024),
    atomic!("ldumin of 4 bytes", 0xb8e27024),
    atomic!("swp of 4 bytes", 0xb8e28024),
    atomic!("cas of 4 bytes", 0x88e2fc24),
    atomic!("ldadd of 8 bytes", 0xf8e20024),
    atomic!("ldclr of 8 bytes", 0xf8e21024),
    atomic!("ldeor of 8 bytes", 0xf8e22024),
    atomic!("ldset of 8 bytes", 0xf8e23024),
    atomic!("ldsmax of 8 bytes", 0xf8e24024),
    atomic!("ldsmin of 8 bytes", 0xf8e25024),
    atomic!("ldumax of 8 bytes", 0xf8e26024),
    atomic!("ldumin of 8 bytes", 0xf8e27024),
    atomic!("swp of 8 bytes", 0xf8e28024),
    atomic!("cas of 8 bytes", 0xc8e2fc24),
    atomic!("casp of two of 4 bytes", 0x0862fc24),
    atomic!("casp of two of 8 bytes", 0x4862fc24),
];

#[test]
fn atomic_instructions_are_the_machines() {
    let mut g = Gate::setup(Page(vec![0; 2048], Account::new(u64::MAX)), 0).unwrap();
    let mut rng = XorShift(0x0D95_748F_728E_B658);
    let at = CTX + 0x2000;
    for (name, w, native) in ATOMIC {
        for round in 0..400 {
            let mut x = [rng.next(), rng.next(), rng.next(), rng.next()];
            let mut memory = [0u8; 16];
            memory[..8].copy_from_slice(&rng.next().to_le_bytes());
            memory[8..].copy_from_slice(&rng.next().to_le_bytes());
            // Every other time, what is compared is what is there: all
            // of it, or its low half, for a pair of two halves.
            if round % 2 == 0 {
                x[0] = u64::from_le_bytes(memory[..8].try_into().unwrap());
                x[1] = u64::from_le_bytes(memory[8..].try_into().unwrap());
                if round % 4 == 0 {
                    x[1] = x[0] >> 32;
                }
            }
            for (i, value) in x.iter().enumerate() {
                assert!(g.write(slot(2 + i as u32), *value));
            }
            for (i, chunk) in memory.chunks(8).enumerate() {
                let word = u64::from_le_bytes(chunk.try_into().unwrap());
                assert!(g.write(at + 8 * i as u64, word));
            }
            assert!(g.write(slot(1), at));
            assert!(
                emulate(&mut g, *w).is_ok(),
                "{name} ({w:#010x}) is not emulated"
            );
            native(&mut x, &mut memory);
            for (i, value) in x.iter().enumerate() {
                assert_eq!(
                    g.read(slot(2 + i as u32)),
                    Some(*value),
                    "{name} ({w:#010x}): x{}",
                    2 + i
                );
            }
            for (i, chunk) in memory.chunks(8).enumerate() {
                let word = u64::from_le_bytes(chunk.try_into().unwrap());
                assert_eq!(
                    g.read(at + 8 * i as u64),
                    Some(word),
                    "{name} ({w:#010x}): memory at {}",
                    8 * i
                );
            }
        }
    }
}
