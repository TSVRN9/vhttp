//! **Bytes that are alive part by part.** MIR reads eight fields one by one and each read says that its own bytes are a living object's; a cut has the words that they make up, and `ef_cans::has_live`
//! looks for one fact that covers a word.
use crate::state::*;
use crate::tv_ret::x_off;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// Where `x + n` is no address past the end, the facts hold so many of the bytes from `x` on.
pub open spec fn alive_to(ns: Seq<Node>, fs: Seq<Fact>, y: usize, n: u64, got: u64) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, fs) && val(ns, q, y) + n <= 0x1_0000_0000_0000_0000 ==> lv_at(q.lv, val(ns, q, y), got)
}

proof fn lemma_on(lv: ISet<u64>, x: u64, n: u64, got: u64, p: u64, e: u64, z: u64, to: u64)
    requires x + n <= 0x1_0000_0000_0000_0000, lv_at(lv, x, got), lv_at(lv, p, z), p == wrap(x + e), e <= got < n, got <= to <= n, to <= e + z,
    ensures lv_at(lv, x, to),
{
    crate::tv_step_rg::lemma_wrap_id((x + e) as u64);
    assert(p == x + e);
    assert forall|b: u64| x <= b < x + to implies #[trigger] lv.contains(b) by { if b >= x + got { assert(p <= b < p + z); } }
}

/// How far the facts hold the bytes at `y`, up to `n`, once round the list: `got` before.
fn round(a: &Arena, fs: &Vec<Fact>, y: usize, n: u64, got: u64) -> (r: u64)
    requires a.wf(), a.has(y), facts_in(a.ns@, fs@), got < n, alive_to(a.ns@, fs@, y, n, got),
    ensures got <= r <= n, alive_to(a.ns@, fs@, y, n, r),
{
    let mut got = got;
    let ghost g0 = got;
    let mut k: usize = 0;
    while k < fs.len() && got < n
        invariant a.wf(), a.has(y), facts_in(a.ns@, fs@), g0 <= got <= n, alive_to(a.ns@, fs@, y, n, got),
        decreases fs.len() - k,
    {
        let (t, v) = (fs[k].t, fs[k].v);
        proof { assert(fs@[k as int].t < a.ns@.len()); assert(node_ok(a.ns@[t as int], t as int)); }
        if v == 1 { if let Node::Live(p, l) = a.ns[t] { if let (Some(z), Some(e)) = (as_const(a, l), x_off(a, p, y)) {
            if e <= got && z > got - e {
                let to = if z - (got - e) >= n - got { n } else { got + (z - (got - e)) };
                proof {
                    assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && val(a.ns@, q, y) + n <= 0x1_0000_0000_0000_0000 implies lv_at(q.lv, val(a.ns@, q, y), to) by {
                        assert(val(a.ns@, q, fs@[k as int].t) == 1);
                        assert(val(a.ns@, q, l) == z);
                        lemma_on(q.lv, val(a.ns@, q, y), n, got, val(a.ns@, q, p), e, z, to);
                    }
                }
                got = to;
            }
        } } }
        k += 1;
    }
    got
}

/// The facts hold the `n` bytes at `y`, one part after the other.
pub fn in_parts(a: &Arena, fs: &Vec<Fact>, y: usize, n: u64) -> (r: bool)
    requires a.wf(), a.has(y), facts_in(a.ns@, fs@),
    ensures r ==> alive_to(a.ns@, fs@, y, n, n),
{
    let mut got: u64 = 0;
    let mut left: u8 = 8;
    while got < n && left > 0
        invariant a.wf(), a.has(y), facts_in(a.ns@, fs@), got <= n, alive_to(a.ns@, fs@, y, n, got),
        decreases left,
    {
        let to = round(a, fs, y, n, got);
        if to == got { return false; }
        got = to;
        left -= 1;
    }
    got == n
}

} // verus!
