//! The allocator (docs/x86/runtime.md §2): one area and one free stack per size class, all reserved at start-up, all
//! bookkeeping outside the blocks. `model` is its state and its transition function, with the theorems on live blocks;
//! `setup` writes the records the entry points' machine code reads. That code is proved in `x86::alloc`.
#![no_std]
#![allow(unused_imports)]
pub mod model;
pub mod setup;
