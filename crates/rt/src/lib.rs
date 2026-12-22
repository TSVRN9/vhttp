//! What the static executable has instead of std and libc (docs/x86/design.md D8, docs/x86/runtime.md): `start` boots and
//! runs the server, `io` is the shell's `Io`, `sys` the system calls, `alloc` the allocator's set-up. **All of this crate is verified**;
//! what it calls outside is the trait `sys::Wrap`. The executable (`main.rs`, `glue.rs`) implements that by the assembly in the
//! `.s` files, whose bytes the model checks in the linked image (`x86::mem`, `x86::alloc`, `x86::rt_sys`, `x86::rt_boot`).
#![no_std]
#![forbid(unsafe_code)]
#![allow(unused_imports)]
extern crate alloc as liballoc;
pub mod alloc;
pub mod io;
#[cfg(feature = "model")]
pub mod row_contract;
pub mod sockaddr;
pub mod start;
pub mod sys;
