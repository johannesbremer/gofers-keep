//! Entering and leaving sandboxed code. Trusted.
//!
//! While sandboxed code runs, `sp` points at 16 bytes on the nucleus's
//! stack, where the entry code keeps the sandbox's flags during a call of
//! the handler. Sandboxed code cannot change `sp` and cannot address memory
//! through it. `x18` is never written here.
//!
//! Sandboxed code leaves by jumping to the entry slot: the first word of
//! the code cache, a single `b` to the entry code. The entry code lies on
//! the page before the code cache, where no accepted branch leads, so it
//! is only ever run from its start.
//!
//! The entry code keeps no register of the sandbox apart from the flags.
//! It calls the handler and, if the handler returns an address, jumps
//! there. The handler's address is a word behind the entry code, on the
//! same page, which nothing can write once it is in place. The registers the sandbox relies on survive the call because the
//! calling convention makes the handler keep them: `x25` to `x28` are
//! callee-saved, and `x24` and `x30` are set from the handler's result. The
//! other registers come back with whatever the handler left in them;
//! translated code saves and restores what it needs itself.

use core::arch::global_asm;

// Below the 16 bytes at `sp`: the host's callee-saved registers, 160 bytes.
//
// The labels inside the two pieces of code are `.alt_entry`: on macOS the
// linker otherwise takes every global label for the start of a piece of its
// own, which it may move, or drop when nothing refers to it. An optimised
// build without this lost the start code, and `keep_enter` ran into the
// padding behind it.
global_asm!(
    r#"
    .text
    .p2align 2
    .globl _keep_enter
    .globl _keep_start
    .globl _keep_start_end
    .alt_entry _keep_start
    .alt_entry _keep_start_end
_keep_enter:
    sub     sp, sp, #160
    stp     x19, x20, [sp, #0]
    stp     x21, x22, [sp, #16]
    stp     x23, x24, [sp, #32]
    stp     x25, x26, [sp, #48]
    stp     x27, x28, [sp, #64]
    stp     x29, x30, [sp, #80]
    stp     d8, d9, [sp, #96]
    stp     d10, d11, [sp, #112]
    stp     d12, d13, [sp, #128]
    stp     d14, d15, [sp, #144]
    // The start code. It puts the five arguments into the registers the
    // sandbox relies on and jumps to the first.
_keep_start:
    sub     sp, sp, #16
    mov     x24, x0
    mov     x25, x1
    mov     x26, x2
    mov     x27, x3
    mov     x28, x4
    mov     x30, x0
    br      x24
_keep_start_end:

    // The entry code. It is copied to the page before the code cache, so
    // it must not refer to anything outside itself.
    .p2align 3
    .globl _keep_blob_start
    .globl _keep_blob_exit
    .globl _keep_blob_handler
    .globl _keep_blob_end
    .alt_entry _keep_blob_exit
    .alt_entry _keep_blob_handler
    .alt_entry _keep_blob_end
_keep_blob_start:
    mrs     x17, nzcv
    str     x17, [sp]
    ldr     x17, Lkeep_blob_handler
    blr     x17
    ldr     x17, [sp]
    msr     nzcv, x17
    cbz     x0, 1f
    mov     x24, x0
    mov     x30, x0
    br      x24
_keep_blob_exit:
1:
    add     sp, sp, #16
    ldp     x19, x20, [sp, #0]
    ldp     x21, x22, [sp, #16]
    ldp     x23, x24, [sp, #32]
    ldp     x25, x26, [sp, #48]
    ldp     x27, x28, [sp, #64]
    ldp     x29, x30, [sp, #80]
    ldp     d8, d9, [sp, #96]
    ldp     d10, d11, [sp, #112]
    ldp     d12, d13, [sp, #128]
    ldp     d14, d15, [sp, #144]
    add     sp, sp, #160
    ret
    // Filled in when the entry code is copied: the address of the handler,
    // an `extern "C" fn() -> u64`.
    .p2align 3
_keep_blob_handler:
Lkeep_blob_handler:
    .quad   0
_keep_blob_end:
"#
);

unsafe extern "C" {
    /// Run sandboxed code: put `rt`, `rs`, `ra`, `rc` and `rb` into `x24`
    /// to `x28` (and `rt` into `x30`) and jump to `rt`. Returns when the
    /// handler returns 0 or a fault handler sends the thread to the exit
    /// of the entry code.
    pub fn keep_enter(rt: u64, rs: u64, ra: u64, rc: u64, rb: u64);
    static keep_start: u8;
    static keep_start_end: u8;
    static keep_blob_start: u8;
    static keep_blob_exit: u8;
    static keep_blob_handler: u8;
    static keep_blob_end: u8;
}

/// The code above is in the binary as it was written: the start code right
/// behind the 11 instructions of `keep_enter`, and the entry code with its
/// way out and the handler's address where the proofs and the fault handler
/// expect them. A linker that moved or dropped a piece fails this.
pub fn intact() -> bool {
    let enter = keep_enter as *const () as usize;
    (&raw const keep_start) as usize == enter + 44
        && start_code().len() == 32
        && blob_exit_offset() == 40
        && blob_handler_offset() == 96
        && blob_template().len() == 104
}

fn between(start: *const u8, end: *const u8) -> &'static [u8] {
    unsafe { core::slice::from_raw_parts(start, end as usize - start as usize) }
}

/// The start code: the last instructions of [`keep_enter`].
pub fn start_code() -> &'static [u8] {
    between(&raw const keep_start, &raw const keep_start_end)
}

/// The entry code as it is in the binary, with no handler filled in.
pub fn blob_template() -> &'static [u8] {
    between(&raw const keep_blob_start, &raw const keep_blob_end)
}

fn blob_offset(of: *const u8) -> usize {
    of as usize - (&raw const keep_blob_start) as usize
}

/// The entry code to be copied to the page before the code cache: the
/// template with the handler's address filled in.
pub fn blob(handler: extern "C" fn() -> u64) -> Vec<u8> {
    let mut blob = blob_template().to_vec();
    let at = blob_handler_offset() as usize;
    blob[at..at + 8].copy_from_slice(&(handler as usize as u64).to_le_bytes());
    blob
}

/// Offset in the entry code of the way out of [`keep_enter`].
pub fn blob_exit_offset() -> u64 {
    blob_offset(&raw const keep_blob_exit) as u64
}

/// Offset in the entry code of the handler's address.
pub fn blob_handler_offset() -> u64 {
    blob_offset(&raw const keep_blob_handler) as u64
}
