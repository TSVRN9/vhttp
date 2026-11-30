//! E9's proc-macro fixture: what a proc macro of another crate writes is in no text E9 reads: refused.
use proc_macro::TokenStream;

#[proc_macro]
pub fn pm_one(_: TokenStream) -> TokenStream { "1u8".parse().unwrap() }
