//! The part of `std` the verified crates use, re-exported from `core` and `alloc`: no code of its own. Under the
//! feature `nostd` a crate links this one by the name `std`, and the compiler's implicit `extern crate std` and prelude find
//! it. A path that `core` and `alloc` do not have (files, threads, `HashMap`) does not compile.
#![no_std]
extern crate alloc as a;
pub use a::{alloc, borrow, boxed, collections, fmt, format, rc, slice, str, string, vec};
pub use core::*;

pub mod prelude {
    pub mod rust_2021 {
        pub use a::{borrow::ToOwned, boxed::Box, format, string::{String, ToString}, vec, vec::Vec};
        pub use core::prelude::rust_2021::*;
    }
}
