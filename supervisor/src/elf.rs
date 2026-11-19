//! Reads a static arm64 Linux executable. The file is the tenant's, so
//! nothing in it is trusted: every number is checked before use.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

/// A part of the file to place in the guest's memory.
pub struct Segment {
    /// Guest address.
    pub addr: u64,
    /// The bytes from the file.
    pub data: Vec<u8>,
    /// Size in memory. The rest after `data` is zero.
    pub mem_size: u64,
    /// The program wants to execute it.
    pub exec: bool,
}

pub struct Image {
    /// Guest address of the first instruction.
    pub entry: u64,
    pub segments: Vec<Segment>,
}

fn u16_at(b: &[u8], off: usize) -> Option<u16> {
    Some(u16::from_le_bytes(b.get(off..off + 2)?.try_into().ok()?))
}

fn u32_at(b: &[u8], off: usize) -> Option<u32> {
    Some(u32::from_le_bytes(b.get(off..off + 4)?.try_into().ok()?))
}

fn u64_at(b: &[u8], off: usize) -> Option<u64> {
    Some(u64::from_le_bytes(b.get(off..off + 8)?.try_into().ok()?))
}

/// Parse the file. `lowest` and `limit` bound the guest addresses a segment
/// may use.
pub fn parse(file: &[u8], lowest: u64, limit: u64) -> Result<Image, String> {
    let bad = |what: &str| format!("not a static arm64 Linux executable: {what}");
    if file.get(0..4) != Some(b"\x7fELF") {
        return Err(bad("no ELF header"));
    }
    if file.get(4) != Some(&2) || file.get(5) != Some(&1) {
        return Err(bad("not 64-bit little-endian"));
    }
    if u16_at(file, 16) != Some(2) {
        return Err(bad("not an executable with fixed addresses (ET_EXEC)"));
    }
    if u16_at(file, 18) != Some(183) {
        return Err(bad("not for arm64"));
    }
    let entry = u64_at(file, 24).ok_or_else(|| bad("truncated header"))?;
    let phoff = u64_at(file, 32).ok_or_else(|| bad("truncated header"))?;
    let phentsize = u16_at(file, 54).ok_or_else(|| bad("truncated header"))? as u64;
    let phnum = u16_at(file, 56).ok_or_else(|| bad("truncated header"))? as u64;
    if phentsize < 56 {
        return Err(bad("program headers too small"));
    }
    let mut segments = Vec::new();
    for i in 0..phnum {
        let at = phoff
            .checked_add(i * phentsize)
            .and_then(|a| usize::try_from(a).ok())
            .ok_or_else(|| bad("program header out of range"))?;
        let field =
            |off: usize| u64_at(file, at + off).ok_or_else(|| bad("truncated program header"));
        let kind = u32_at(file, at).ok_or_else(|| bad("truncated program header"))?;
        if kind == 3 {
            return Err(bad("needs a dynamic loader"));
        }
        if kind != 1 {
            continue;
        }
        let (offset, addr, file_size, mem_size) = (field(8)?, field(16)?, field(32)?, field(40)?);
        let end = addr
            .checked_add(mem_size)
            .ok_or_else(|| bad("segment wraps around"))?;
        if addr < lowest || end > limit {
            return Err(format!(
                "segment at {addr:#x}..{end:#x} is outside the guest's memory ({lowest:#x}..{limit:#x})"
            ));
        }
        if file_size > mem_size {
            return Err(bad("segment larger in the file than in memory"));
        }
        let data = offset
            .checked_add(file_size)
            .and_then(|e| file.get(offset as usize..e as usize))
            .ok_or_else(|| bad("segment outside the file"))?;
        let flags = u32_at(file, at + 4).ok_or_else(|| bad("truncated program header"))?;
        segments.push(Segment {
            addr,
            data: data.to_vec(),
            mem_size,
            exec: flags & 1 != 0,
        });
    }
    Ok(Image { entry, segments })
}
