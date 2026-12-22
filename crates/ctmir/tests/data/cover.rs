//! The source of data/cover-*.json (tests/cover.rs): a binary crate named `os`, dumped by tools/ct-driver at opt-level 3 with
//! `-Zinline-mir=no` (CT_CRATES=os CT_OUT=DIR ct-driver rustc --crate-name os --crate-type bin). `main` calls a fn in the model, one
//! outside it (a pointer's address), and one that is reached only through that
//! one; `idle` is called by nobody. cover-more.json is the same with `--cfg more`: `on` takes an address too.
#[inline(never)]
fn inside(a: u32) -> u32 { a ^ 7 }

#[inline(never)]
fn below(a: u32) -> u32 { a | 1 }

#[inline(never)]
fn outside(p: &u32) -> u32 { below(p as *const u32 as usize as u32) }

#[inline(never)]
pub fn idle(p: *const u32) -> bool { p.is_null() }

#[inline(never)]
fn on(a: u32) -> u32 { #[cfg(more)] return &a as *const u32 as usize as u32; #[cfg(not(more))] a }

fn main() {
    let a = inside(3);
    let b = outside(&a);
    if on(b) == 9 { loop {} }
}
