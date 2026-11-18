//! Entering and leaving sandboxed code. Trusted.
//!
//! While sandboxed code runs, `sp` points at a [`Frame`] on the nucleus's
//! stack. Sandboxed code cannot change `sp` and cannot address memory
//! through it, so the frame is the nucleus's own. `x18` is never written
//! here.
//!
//! Sandboxed code leaves by jumping to the entry slot: the first word of
//! the code cache, a single `b` to the entry code. The entry code lies on
//! the page before the code cache, where no accepted branch leads, so it
//! is only ever run from its start.
//!
//! The entry code keeps no register of the sandbox apart from the flags.
//! It calls the handler and, if the handler returns an address, jumps
//! there. The registers the sandbox relies on survive the call because the
//! calling convention makes the handler keep them: `x25` to `x28` are
//! callee-saved, and `x24` and `x30` are set from the handler's result. The
//! other registers come back with whatever the handler left in them;
//! translated code saves and restores what it needs itself.

use core::arch::global_asm;

/// What is at `sp` while sandboxed code runs.
#[repr(C)]
pub struct Frame {
    /// `extern "C" fn(ctx: u64) -> u64`: called on entry. Returns the
    /// code-cache address to go on at, or 0 to leave the sandbox.
    pub handler: u64,
    /// The handler's argument: the `Keep` this sandbox belongs to.
    pub ctx: u64,
    /// The sandbox's condition flags, during the call of the handler.
    pub nzcv: u64,
    pub pad: u64,
}

const _: () = assert!(core::mem::size_of::<Frame>() == 32);

/// What sandboxed code starts with: where to start, and the four other
/// registers the sandbox relies on.
#[repr(C)]
pub struct Start {
    pub handler: u64,
    pub ctx: u64,
    pub rt: u64,
    pub rs: u64,
    pub ra: u64,
    pub rc: u64,
    pub rb: u64,
}

// Below the frame: the host's callee-saved registers, 160 bytes.
global_asm!(
    r#"
    .text
    .p2align 2
    .globl _keep_enter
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
    sub     sp, sp, #32
    ldp     x9, x10, [x0, #0]
    stp     x9, x10, [sp, #0]
    ldp     x24, x25, [x0, #16]
    ldp     x26, x27, [x0, #32]
    ldr     x28, [x0, #48]
    mov     x30, x24
    br      x24

    // The entry code. It is copied to the page before the code cache, so
    // it must not refer to anything outside itself.
    .p2align 2
    .globl _keep_blob_start
    .globl _keep_blob_exit
    .globl _keep_blob_end
_keep_blob_start:
    mrs     x17, nzcv
    str     x17, [sp, #16]
    ldr     x0, [sp, #8]
    ldr     x17, [sp, #0]
    blr     x17
    ldr     x17, [sp, #16]
    msr     nzcv, x17
    cbz     x0, 1f
    mov     x24, x0
    mov     x30, x0
    br      x24
_keep_blob_exit:
1:
    add     sp, sp, #32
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
_keep_blob_end:
"#
);

unsafe extern "C" {
    /// Run sandboxed code from `start`. Returns when the handler returns 0
    /// or a fault handler sends the thread to the exit of the entry code.
    pub fn keep_enter(start: *const Start);
    static keep_blob_start: u8;
    static keep_blob_exit: u8;
    static keep_blob_end: u8;
}

/// The entry code, to be copied to the page before the code cache.
pub fn blob() -> &'static [u8] {
    unsafe {
        let start = &raw const keep_blob_start;
        let end = &raw const keep_blob_end;
        core::slice::from_raw_parts(start, end as usize - start as usize)
    }
}

/// Offset in the entry code of the way out of [`keep_enter`].
pub fn blob_exit_offset() -> u64 {
    (&raw const keep_blob_exit) as u64 - (&raw const keep_blob_start) as u64
}
