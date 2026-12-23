//! The source of data/muts.json (tests/policy.rs `ct_needs_guards`): a library `muts`, dumped by tools/ct-driver at opt-level 3
//! with `-Zinline-mir=no` (CT_CRATES=muts CT_OUT=DIR ct-driver rustc --crate-name muts --crate-type lib).
pub fn put(a: &mut [u8], b: &mut [u8], i: usize, x: u8) {
    b[0] = x;
    a[i] = x;
}
