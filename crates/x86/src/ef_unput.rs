//! **The writes that MIR's side has early, out again** (docs/x86/calls.md §2.4a). `ef_early` puts a write of the machine into MIR's log where no object lies. MIR's next block may read through a pointer of
//! which nobody has said yet that it is off that place; a read through the log is refused then, and the block that would show it (`ef_hole`) shows nothing. As no object has those
//! bytes, the state without these writes describes MIR as well, and its block can be asked.
use crate::ef_act::Tab;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{areas, begun, on_stack, stands, We};
#[cfg(verus_keep_ghost)]
use crate::ef_few::ample;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::whole_objs;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::{aside, thm_frame};
use crate::ef_end::st_copy;
#[cfg(verus_keep_ghost)]
use crate::ef_end::{fr_like, lemma_mir_like, lemma_like_in, st_like};
use crate::ef_see::down_x;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
use crate::ef_sight::Sp;
#[cfg(verus_keep_ghost)]
use crate::ef_sight::{bare_ok, beside, lemma_down, lemma_heap_now, lemma_off_all, lemma_site, vs};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Pt;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::tv_mem::Wr;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::{lmem, log_in, wr_in};
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::V_RSP;
#[cfg(verus_keep_ghost)]
use crate::state::{put_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::ef_sight::down_of;
use vstd::prelude::*;

verus! {

/// Two memories that differ in `n` bytes from `a` at the most.
pub open spec fn near(m1: Map<u64, u8>, m2: Map<u64, u8>, a: u64, n: int) -> bool {
    m1.dom() == m2.dom() && forall|z: u64| !(a <= z < a + n) ==> #[trigger] m1[z] == m2[z]
}

/// The same write to both.
proof fn lemma_both(m1: Map<u64, u8>, m2: Map<u64, u8>, a: u64, n: int, x: u64, k: nat, v: nat)
    requires near(m1, m2, a, n),
    ensures near(put_bytes(m1, x, k, v), put_bytes(m2, x, k, v), a, n),
    decreases k,
{
    if k > 0 {
        let w = (v % 0x100) as u8;
        let (n1, n2) = (m1.insert(x, w), m2.insert(x, w));
        assert(n1.dom() =~= n2.dom());
        lemma_both(n1, n2, a, n, wrap(x + 1), (k - 1) as nat, v / 0x100);
    }
}

/// A write within those bytes to the first alone.
proof fn lemma_one(m1: Map<u64, u8>, m2: Map<u64, u8>, a: u64, n: int, x: u64, k: nat, v: nat)
    requires near(m1, m2, a, n), a <= x, x + k <= a + n, a + n <= u64::MAX, forall|z: u64| a <= z < a + n ==> #[trigger] m1.dom().contains(z),
    ensures near(put_bytes(m1, x, k, v), m2, a, n),
    decreases k,
{
    if k > 0 {
        let n1 = m1.insert(x, (v % 0x100) as u8);
        assert(n1.dom() =~= m1.dom());
        assert(wrap(x + 1) == x + 1) by { crate::ef_place::lemma_wrap_id((x + 1) as u64); }
        lemma_one(n1, m2, a, n, (x + 1) as u64, (k - 1) as nat, v / 0x100);
    }
}

/// Where `y` is and has its bytes, the logs lead to memories that differ there only.
pub open spec fn logs_near(ns: Seq<Node>, l1: Seq<Wr>, l2: Seq<Wr>, y: Sp) -> bool {
    forall|q: Rho| #![trigger lmem(ns, q, l1)] stands_at(ns, q, y) ==> near(lmem(ns, q, l1), lmem(ns, q, l2), val(ns, q, y.x), y.n as int) && forall|z: u64| val(ns, q, y.x) <= z < val(ns, q, y.x) + y.n ==> #[trigger] lmem(ns, q, l1).dom().contains(z)
}

pub open spec fn stands_at(ns: Seq<Node>, q: Rho, y: Sp) -> bool {
    &&& q.vars.len() > V_RSP && y.pos <= q.vars[V_RSP as int] && val(ns, q, y.x) == q.vars[V_RSP as int] - y.pos
    &&& forall|z: u64| val(ns, q, y.x) <= z < val(ns, q, y.x) + y.n ==> #[trigger] q.mem.dom().contains(z)
}

proof fn lemma_dom(m: Map<u64, u8>, x: u64, k: nat, v: nat, z: u64)
    requires m.dom().contains(z),
    ensures put_bytes(m, x, k, v).dom().contains(z),
    decreases k,
{
    if k > 0 { lemma_dom(m.insert(x, (v % 0x100) as u8), wrap(x + 1), (k - 1) as nat, v / 0x100, z); }
}

/// One more write to the first log, and to the second if it `goes`.
proof fn lemma_step(ns: Seq<Node>, l1: Seq<Wr>, l2: Seq<Wr>, y: Sp, w: Wr, goes: bool)
    requires logs_near(ns, l1, l2, y), y.n <= y.pos, goes || (down_of(ns, w.at) matches Some(o) && w.n <= o <= y.pos && o - w.n >= y.pos - y.n),
    ensures logs_near(ns, l1.push(w), if goes { l2.push(w) } else { l2 }, y),
{
    let (h1, h2) = (l1.push(w), if goes { l2.push(w) } else { l2 });
    assert(h1.drop_last() =~= l1 && l2.push(w).drop_last() =~= l2);
    assert forall|q: Rho| #![trigger lmem(ns, q, h1)] stands_at(ns, q, y) implies near(lmem(ns, q, h1), lmem(ns, q, h2), val(ns, q, y.x), y.n as int) && forall|z: u64| val(ns, q, y.x) <= z < val(ns, q, y.x) + y.n ==> #[trigger] lmem(ns, q, h1).dom().contains(z) by {
        let (m1, m2, a) = (lmem(ns, q, l1), lmem(ns, q, l2), val(ns, q, y.x));
        let (x, k, v) = (val(ns, q, w.at), w.n as nat, val(ns, q, w.t) as nat);
        assert(near(m1, m2, a, y.n as int));
        if goes { lemma_both(m1, m2, a, y.n as int, x, k, v); } else {
            lemma_down(ns, q, w.at);
            let o = down_of(ns, w.at)->Some_0;
            crate::ef_place::lemma_wrap_id((q.vars[V_RSP as int] - o) as u64);
            lemma_one(m1, m2, a, y.n as int, x, k, v);
        }
        assert forall|z: u64| a <= z < a + y.n implies #[trigger] lmem(ns, q, h1).dom().contains(z) by { lemma_dom(m1, x, k, v, z); }
    }
}

/// **Where a piece of `f` begins, a pair that `st` describes is described by `st2`.**
#[verifier::opaque]
pub open spec fn as_well(t: Tab, f: nat, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, st2: SSt) -> bool {
    forall|we: We, b: Bk, v: Vw, p: Pt| #![trigger begun(t, we, f, b), mir_ok(ns, st, b, v, p)] mir_ok(ns, st, b, v, p) && begun(t, we, f, b) && ample(we) && facts_ok(ns, b.q, fs) ==> mir_ok(ns, st2, b, v, p)
}

/// The memories with the writes and without.
proof fn lemma_put(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, st: SSt, st2: SSt, b: Bk, v: Vw, p: Pt)
    requires facts_ok(ns, b.q, y.fs@), mir_ok(ns, st, b, v, p), begun(t, we, f, b), ample(we), bare_ok(ns, t.funs[f as int], y, st), logs_near(ns, st.log@, st2.log@, y),
    ensures
        aside(v.kn, v.mem, v.l, vs(ns, b, v, st), vs(ns, b, v, st2)), lmem(ns, b.q, st2.log@).dom() == b.s0.mem.dom(),
        b.l0.heap ==> forall|x: u64| #[trigger] crate::alloc_rep::own(b.s0, b.kn.recs, x as int) ==> lmem(ns, b.q, st2.log@)[x] == b.s0.mem[x],
{
    hide(mem_rep);
    let (s, t2, a) = (vs(ns, b, v, st), vs(ns, b, v, st2), val(ns, b.q, y.x));
    lemma_site(t, we, f, ns, y, st, b);
    if v.l.heap { lemma_heap_now(t, we, f, ns, st, b, v, p); }
    lemma_off_all(t, we, f, ns, y, st, b, v, p, s);
    assert(b.q.vars.len() > V_RSP && b.q.vars[V_RSP as int] == b.lay.rsp) by { reveal(crate::ef_seg::pinned); }
    assert(b.q.mem == b.s0.mem) by { reveal(begun); }
    assert(stands_at(ns, b.q, y)) by { assert forall|z: u64| a <= z < a + y.n implies #[trigger] b.q.mem.dom().contains(z) by { assert(b.s0.mem.dom().contains(z)); } }
    assert(near(lmem(ns, b.q, st.log@), lmem(ns, b.q, st2.log@), a, y.n as int));
    assert forall|z: u64| s.mem.dom().contains(z) && #[trigger] t2.mem[z] != s.mem[z] implies
        s.wr.contains(z) && (v.l.heap ==> !crate::alloc_rep::own(s, v.kn.recs, z as int)) && forall|j: nat| #[trigger] seen(v.mem, v.l, j) ==> !within(extent(v.mem, v.l, j), z as int) by {
        assert(s.mem[z] == lmem(ns, b.q, st.log@)[z]);
        assert(a <= z < a + y.n);
        assert(b.s0.wr.contains(z));
        assert(on_stack(we, z)) by { reveal(begun); reveal(stands); }
    }
    if b.l0.heap {
        assert forall|x: u64| #[trigger] crate::alloc_rep::own(b.s0, b.kn.recs, x as int) implies t2.mem[x] == b.s0.mem[x] by {
            assert(lmem(ns, b.q, st.log@)[x] == b.s0.mem[x]);
            if a <= x < a + y.n { assert(b.s0.mem.dom().contains(x)); }
        }
    }
}

/// The pair is the second description's too, with the same objects in the same places.
proof fn thm_less(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, st: SSt, st2: SSt, b: Bk, v: Vw, p: Pt)
    requires facts_ok(ns, b.q, y.fs@), mir_ok(ns, st, b, v, p), begun(t, we, f, b), ample(we), bare_ok(ns, t.funs[f as int], y, st), logs_near(ns, st.log@, st2.log@, y), st2.frs@ == st.frs@, st2.obs@ == st.obs@, st2.mark == st.mark,
    ensures mir_ok(ns, st2, b, v, p),
{
    hide(mem_rep);
    hide(told);
    lemma_put(t, we, f, ns, y, st, st2, b, v, p);
    let (s, t2) = (vs(ns, b, v, st), vs(ns, b, v, st2));
    thm_frame(v.kn, v.mem, v.l, s, t2);
    crate::ef_told::lemma_told_aside(v.kn, v, s, t2, p.ch.nu);
    assert(kept(ns, st2, b));
    assert(st_ok(cx_of(b, v), ns, b.q, st2, p.c)) by {
        assert forall|i: int| 0 <= i < st2.frs@.len() implies fr_ok(v, ns, b.q, #[trigger] st2.frs@[i], p.c.stk[b.low.len() + i]) by { assert(fr_ok(v, ns, b.q, st.frs@[i], p.c.stk[b.low.len() + i])); }
    }
}

proof fn lemma_as_well(t: Tab, f: nat, ns: Seq<Node>, y: Sp, st: SSt, z: SSt, r: SSt)
    requires st_like(st, z), z.log@ == st.log@, bare_ok(ns, t.funs[f as int], y, z), logs_near(ns, z.log@, r.log@, y), r.frs@ == z.frs@, r.obs@ == z.obs@, r.mark == z.mark,
    ensures as_well(t, f, ns, y.fs@, st, r),
{
    hide(mir_ok);
    hide(bare_ok);
    hide(logs_near);
    reveal(as_well);
    assert forall|we: We, b: Bk, v: Vw, p: Pt| #![trigger begun(t, we, f, b), mir_ok(ns, st, b, v, p)] mir_ok(ns, st, b, v, p) && begun(t, we, f, b) && ample(we) && facts_ok(ns, b.q, y.fs@) implies mir_ok(ns, r, b, v, p) by {
        lemma_mir_like(ns, st, z, b, v, p);
        thm_less(t, we, f, ns, y, z, r, b, v, p);
    }
}

/// `st` without the writes of its log in the place `y`, at which no object is.
pub fn unput(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, a: &Arena, st: &SSt, y: &Sp) -> (r: SSt)
    requires a.wf(), st_in(a.ns@, *st), f < t.funs.len(), bare_ok(a.ns@, t.funs[f as int], *y, *st),
    ensures st_in(a.ns@, r), as_well(t, f, a.ns@, y.fs@, *st, r), forall|u: crate::ef_act::Fun| bare_ok(a.ns@, u, *y, *st) ==> #[trigger] bare_ok(a.ns@, u, *y, r),
{
    let ghost ns = a.ns@;
    let mut r = st_copy(st);
    let ghost z = r;
    let mut log: Vec<Wr> = Vec::new();
    let mut i: usize = 0;
    proof {
        lemma_like_in(ns, *st, z);
        assert(st.log@.take(0) =~= seq![]);
        assert forall|q: Rho| #![trigger lmem(ns, q, st.log@.take(0))] stands_at(ns, q, *y) implies near(lmem(ns, q, st.log@.take(0)), lmem(ns, q, log@), val(ns, q, y.x), y.n as int)
            && forall|z: u64| val(ns, q, y.x) <= z < val(ns, q, y.x) + y.n ==> #[trigger] lmem(ns, q, st.log@.take(0)).dom().contains(z) by { assert(log@ =~= seq![]); }
    }
    while i < st.log.len()
        invariant a.wf(), ns == a.ns@, i <= st.log@.len(), log_in(ns, st.log@), log_in(ns, log@), y.n <= y.pos, logs_near(ns, st.log@.take(i as int), log@, *y),
        decreases st.log.len() - i,
    {
        let w = st.log[i];
        assert(wr_in(ns, st.log@[i as int]));
        let goes = match down_x(a, w.at) { Some(o) => !(w.n as u64 <= o && o <= y.pos && o - w.n as u64 >= y.pos - y.n as u64), None => true };
        let ghost l0 = log@;
        proof { lemma_step(ns, st.log@.take(i as int), l0, *y, w, goes); assert(st.log@.take(i + 1) =~= st.log@.take(i as int).push(w)); }
        if goes { log.push(w); }
        proof { assert forall|k: int| 0 <= k < log@.len() implies wr_in(ns, #[trigger] log@[k]) by { if k < l0.len() { assert(log@[k] == l0[k]); } } }
        i += 1;
    }
    r.log = log;
    proof {
        assert(st.log@.take(i as int) =~= st.log@);
        lemma_bare(ns, *y, *st, z);
        lemma_bare(ns, *y, z, r);
        lemma_as_well(t, f, ns, *y, *st, z, r);
    }
    r
}

proof fn lemma_bare(ns: Seq<Node>, y: Sp, st: SSt, z: SSt)
    requires st.frs@.len() == z.frs@.len(), forall|i: int| 0 <= i < z.frs@.len() ==> fr_like(st.frs@[i], #[trigger] z.frs@[i]),
    ensures forall|u: crate::ef_act::Fun| bare_ok(ns, u, y, st) ==> #[trigger] bare_ok(ns, u, y, z),
{
    assert forall|u: crate::ef_act::Fun| bare_ok(ns, u, y, st) implies #[trigger] bare_ok(ns, u, y, z) by {
        assert forall|i: int, k: int| 0 <= i < z.frs@.len() && 0 <= k < z.frs@[i].locs@.len() implies ((#[trigger] z.frs@[i].locs@[k]) matches LK::Pub(t, m, _) ==> beside(ns, y, u.g.stk, t, m)) by {
            assert(fr_like(st.frs@[i], z.frs@[i]));
            assert(st.frs@[i].locs@[k] == z.frs@[i].locs@[k]);
        }
    }
}

} // verus!
