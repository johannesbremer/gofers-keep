//! Entering and leaving sandboxed code. Trusted, and not proven yet.
//!
//! While sandboxed code runs, `sp` points at a [`Frame`] on the nucleus's
//! stack. Sandboxed code cannot change `sp` and cannot address memory
//! through it, so the frame is the nucleus's own. `x18` is never written
//! here.
//!
//! Sandboxed code leaves by jumping to an entry slot: one of the first
//! words of the code cache, each a single `b` to the entry code. The entry
//! code lies on the page before the code cache, where no accepted branch
//! leads, so it is only ever run from its start. It saves the sandbox's
//! registers into the frame, calls the Rust handler, and either goes back
//! in at the address the handler chose or returns from [`keep_enter`].

use core::arch::global_asm;

/// What the entry code keeps at `sp` while sandboxed code runs.
#[repr(C)]
pub struct Frame {
    /// The sandbox's `x0` to `x30`. `regs[24]` is where to continue; `x18`
    /// is saved but never restored.
    pub regs: [u64; 31],
    /// The sandbox's condition flags.
    pub nzcv: u64,
    /// `extern "C" fn(*mut Frame, u64) -> u64`: called on entry with the
    /// number of the entry slot; returns 0 to leave the sandbox.
    pub handler: u64,
    /// For the handler: the `Keep` this sandbox belongs to.
    pub ctx: u64,
    pub pad: [u64; 4],
}

const _: () = assert!(core::mem::size_of::<Frame>() == 304);

// Offsets into `Frame`, used below: nzcv 248, handler 256. Size 304.
// Below the frame: the host's callee-saved registers, 160 bytes.
global_asm!(
    r#"
    .macro KEEP_RESUME
    ldr     x17, [sp, #248]
    msr     nzcv, x17
    ldp     x0, x1, [sp, #0]
    ldp     x2, x3, [sp, #16]
    ldp     x4, x5, [sp, #32]
    ldp     x6, x7, [sp, #48]
    ldp     x8, x9, [sp, #64]
    ldp     x10, x11, [sp, #80]
    ldp     x12, x13, [sp, #96]
    ldp     x14, x15, [sp, #112]
    mov     x16, #0
    mov     x17, #0
    ldp     x19, x20, [sp, #152]
    ldp     x21, x22, [sp, #168]
    ldr     x23, [sp, #184]
    ldp     x24, x25, [sp, #192]
    ldp     x26, x27, [sp, #208]
    ldp     x28, x29, [sp, #224]
    mov     x30, x24
    br      x24
    .endm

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
    sub     sp, sp, #304
    mov     x9, #0
1:
    ldr     x10, [x0, x9]
    str     x10, [sp, x9]
    add     x9, x9, #8
    cmp     x9, #304
    b.ne    1b
    KEEP_RESUME

    // The entry code. It is copied to the page before the code cache, so
    // it must not refer to anything outside itself.
    .p2align 2
    .globl _keep_blob_start
    .globl _keep_blob_exit
    .globl _keep_blob_end
_keep_blob_start:
    mov     x16, #0
    b       2f
    mov     x16, #1
    b       2f
    mov     x16, #2
    b       2f
2:
    stp     x0, x1, [sp, #0]
    stp     x2, x3, [sp, #16]
    stp     x4, x5, [sp, #32]
    stp     x6, x7, [sp, #48]
    stp     x8, x9, [sp, #64]
    stp     x10, x11, [sp, #80]
    stp     x12, x13, [sp, #96]
    stp     x14, x15, [sp, #112]
    stp     x16, x17, [sp, #128]
    stp     x18, x19, [sp, #144]
    stp     x20, x21, [sp, #160]
    stp     x22, x23, [sp, #176]
    stp     x24, x25, [sp, #192]
    stp     x26, x27, [sp, #208]
    stp     x28, x29, [sp, #224]
    str     x30, [sp, #240]
    mrs     x17, nzcv
    str     x17, [sp, #248]
    mov     x0, sp
    mov     x1, x16
    ldr     x17, [sp, #256]
    blr     x17
    cbz     x0, 3f
    KEEP_RESUME
_keep_blob_exit:
3:
    add     sp, sp, #304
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
    /// Run sandboxed code, starting from a copy of `frame`. Returns when
    /// the handler returns 0 or a fault handler sends the thread to the
    /// exit of the entry code.
    pub fn keep_enter(frame: *const Frame);
    static keep_blob_start: u8;
    static keep_blob_exit: u8;
    static keep_blob_end: u8;
}

/// Number of entry slots, and of entries at the start of the entry code.
pub const ENTRIES: u64 = 3;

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
