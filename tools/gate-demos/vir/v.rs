use vstd::prelude::*;
verus! {
pub mod a { pub const X: u64 = 3; pub const ARR: [u8; 2] = *b"h3"; }
pub mod b { pub const X: u64 = 4; }
use b::*;
pub struct T;
impl T { pub const K: u64 = 9; }
pub open spec fn helper(n: u64) -> bool { n > a::X }
pub open spec fn root_allowed_err(n: u64, s: Seq<u8>) -> bool {
    ||| n == X
    ||| helper(n)
    ||| n == T::K
    ||| s == a::ARR@
}
pub struct S { pub n: u64 }
impl View for S { type V = Seq<u64>; open spec fn view(&self) -> Seq<u64> { seq![self.n, a::X] } }
pub open spec fn view_allowed_err(s: S, t: Seq<u64>) -> bool { t == s@ }
fn main() {}
}
