#![allow(unused)]
use vstd::prelude::*;
verus! {
#[derive(Clone)]
#[verifier::external]
pub struct RevExtAfter { pub a: Vec<u8> }
#[inline(never)]
pub fn rev_clone_after(x: &RevExtAfter) -> RevExtAfter { x.clone() }
#[derive(Clone)]
#[verifier::external_body]
pub struct RevExtBodyAfter { pub a: Vec<u8> }
#[inline(never)]
pub fn rev_clone_body_after(x: &RevExtBodyAfter) -> RevExtBodyAfter { x.clone() }
#[verus::internal(get_field_many_variants)]
#[inline(never)]
pub fn rev_gfmv_exec() -> u8 { 3 }
#[verifier::opaque]
#[inline(never)]
pub fn rev_opaque_exec() -> u8 { 4 }
}
