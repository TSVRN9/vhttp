//! The text gates in Verus: `gate::run` reads git's index and the bytes of every tracked file, handed to it by
//! `inputs` (crates/os/examples/textgate.rs), and says `Ok` exactly when `gate::gate_ok` holds. The specs a reader
//! trusts are `index::idx_entries_ok` (which files are tracked), `lex::lex` (Rust tokens) and the checks: `marks::file_marks`
//! (C21), `code::escape` (the escape gate), `pins::render` (module set and `cfg`s; `Debug`, C17), `adapter::met` (what
//! crates/os may call, C9) and `asks::ask_at` (the places that ask the allocator outside byteq, mem-ask-sites).
pub mod adapter;
pub mod asks;
pub mod bytes;
pub mod code;
pub mod gate;
pub mod index;
pub mod lex;
pub mod marks;
pub mod pins;
