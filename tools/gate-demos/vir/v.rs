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
pub struct U { pub n: u64 }
impl U { pub open spec fn conn_spec(&self) -> int { self.n + a::X } }
pub struct W { pub u: U }
impl W { pub open spec fn conn_spec(&self) -> int { self.u.conn_spec() } }
pub open spec fn method_allowed_err(w: W) -> bool { w.conn_spec() > 0 }
pub open spec fn gen_view<Q: View<V = Seq<u64>>>(q: Q) -> Seq<u64> { q@ }
pub open spec fn generic_allowed_err(s: S) -> bool { gen_view(s).len() == 2 }
pub struct Z { pub n: u64 }
impl View for Z { type V = int; open spec fn view(&self) -> int { self.n + a::X } }
impl DeepView for Z { type V = int; open spec fn deep_view(&self) -> int { self@ } }
pub open spec fn deep_allowed_err(o: Option<Vec<Z>>) -> bool { o.deep_view() is Some }
pub mod c { pub const N: usize = 2; }
pub open spec fn len_allowed_err(b: [u8; c::N]) -> bool { b@.len() == 2 }
fn main() {}
}
