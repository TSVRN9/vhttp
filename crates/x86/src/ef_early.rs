//! **A write of the machine before MIR's** (docs/x86/calls.md §2.4a). The compiler may put a value where a local will lie before MIR has that local: at a call in between the two memories
//! would differ. No object of MIR's that others may reach has those bytes, so what MIR's side makes of them is free: the machine's write goes to its log too. MIR's own write comes later, and
//! puts there what the walk then shows to be the same.
use crate::ef_act::{Fun, Tab};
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
use crate::ef_see::{alone, down_x, holed};
#[cfg(verus_keep_ghost)]
use crate::ef_see::sees;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
use crate::ef_sight::Sp;
#[cfg(verus_keep_ghost)]
use crate::ef_sight::{bare_ok, beside, lemma_down, lemma_heap_now, lemma_off_all, lemma_site, site, vs};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Pt;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_store::lemma_put1;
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
use crate::state::wrap;
use vstd::prelude::*;

verus! {

pub open spec fn more(st: SSt, w: Wr, st2: SSt) -> bool { st2.frs@ == st.frs@ && st2.obs@ == st.obs@ && st2.mark == st.mark && st2.log@ == st.log@.push(w) }

/// The memories with the write and without.
proof fn lemma_put(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, w: Wr, st: SSt, st2: SSt, b: Bk, v: Vw, p: Pt)
    requires facts_ok(ns, b.q, y.fs@), mir_ok(ns, st, b, v, p), begun(t, we, f, b), ample(we), bare_ok(ns, t.funs[f as int], y, st), y.x == w.at, y.n == w.n, w.n <= 8, more(st, w, st2),
    ensures
        aside(v.kn, v.mem, v.l, vs(ns, b, v, st), vs(ns, b, v, st2)), lmem(ns, b.q, st2.log@).dom() == b.s0.mem.dom(),
        b.l0.heap ==> forall|x: u64| #[trigger] crate::alloc_rep::own(b.s0, b.kn.recs, x as int) ==> lmem(ns, b.q, st2.log@)[x] == b.s0.mem[x],
{
    hide(mem_rep);
    let (s, t2, a) = (vs(ns, b, v, st), vs(ns, b, v, st2), val(ns, b.q, y.x));
    lemma_site(t, we, f, ns, y, st, b);
    if v.l.heap { lemma_heap_now(t, we, f, ns, st, b, v, p); }
    lemma_off_all(t, we, f, ns, y, st, b, v, p, s);
    assert(st2.log@.drop_last() =~= st.log@ && st2.log@.last() == w);
    assert forall|z: u64| a <= z < a + w.n implies #[trigger] s.mem.dom().contains(z) by { assert(b.s0.mem.dom().contains(z)); }
    lemma_put1(s.mem, a, w.n as nat, val(ns, b.q, w.t));
    assert forall|z: u64| s.mem.dom().contains(z) && #[trigger] t2.mem[z] != s.mem[z] implies
        s.wr.contains(z) && (v.l.heap ==> !crate::alloc_rep::own(s, v.kn.recs, z as int)) && forall|j: nat| #[trigger] seen(v.mem, v.l, j) ==> !within(extent(v.mem, v.l, j), z as int) by {
        assert(a <= z < a + y.n);
        assert(b.s0.wr.contains(z));
        assert(on_stack(we, z)) by { reveal(begun); reveal(stands); }
    }
    if b.l0.heap {
        assert forall|x: u64| #[trigger] crate::alloc_rep::own(b.s0, b.kn.recs, x as int) implies t2.mem[x] == b.s0.mem[x] by { if a <= x < a + y.n { assert(b.s0.mem.dom().contains(x)); } }
    }
}

/// **The pair is the second description's too**, with the same objects in the same places.
proof fn thm_more(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, w: Wr, st: SSt, st2: SSt, b: Bk, v: Vw, p: Pt)
    requires facts_ok(ns, b.q, y.fs@), mir_ok(ns, st, b, v, p), begun(t, we, f, b), ample(we), bare_ok(ns, t.funs[f as int], y, st), y.x == w.at, y.n == w.n, w.n <= 8, more(st, w, st2),
    ensures mir_ok(ns, st2, b, v, p),
{
    hide(mem_rep);
    hide(told);
    lemma_put(t, we, f, ns, y, w, st, st2, b, v, p);
    let (s, t2) = (vs(ns, b, v, st), vs(ns, b, v, st2));
    thm_frame(v.kn, v.mem, v.l, s, t2);
    crate::ef_told::lemma_told_aside(v.kn, v, s, t2, p.ch.nu);
    assert(kept(ns, st2, b));
    assert(st_ok(cx_of(b, v), ns, b.q, st2, p.c)) by {
        assert forall|i: int| 0 <= i < st2.frs@.len() implies fr_ok(v, ns, b.q, #[trigger] st2.frs@[i], p.c.stk[b.low.len() + i]) by { assert(fr_ok(v, ns, b.q, st.frs@[i], p.c.stk[b.low.len() + i])); }
    }
}

proof fn lemma_sees(t: Tab, f: nat, ns: Seq<Node>, y: Sp, w: Wr, st: SSt, z: SSt, st2: SSt)
    requires bare_ok(ns, t.funs[f as int], y, z), y.x == w.at, y.n == w.n, w.n <= 8, st_like(st, z), more(z, w, st2),
    ensures sees(t, f, y.fs@, ns, st, ns, st2),
{
    hide(mir_ok);
    reveal(sees);
    assert forall|we: We, b: Bk, v: Vw, p: Pt| #![trigger begun(t, we, f, b), mir_ok(ns, st, b, v, p)]
        mir_ok(ns, st, b, v, p) && begun(t, we, f, b) && b.lay.rsp % 16 == 8 && ample(we) && facts_ok(ns, b.q, y.fs@) implies exists|v2: Vw| mir_ok(ns, st2, b, v2, p) by {
        lemma_mir_like(ns, st, z, b, v, p);
        thm_more(t, we, f, ns, y, w, z, st2, b, v, p);
    }
}

/// The write `w` in MIR's log, if its bytes are free.
fn early1(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &Arena, fs: &Vec<Fact>, st: &SSt, w: Wr) -> (r: Option<SSt>)
    requires a.wf(), facts_in(a.ns@, fs@), st_in(a.ns@, *st), wr_in(a.ns@, w), f < t.funs.len(), t.funs[f as int] == *u,
    ensures r matches Some(st2) ==> st_in(a.ns@, st2) && sees(t, f, fs@, a.ns@, *st, a.ns@, st2),
{
    let pos = down_x(a, w.at)?;
    if w.n == 0 || w.n > 8 || w.n as u64 > pos || pos > u.g.stk { return None; }
    let y = Sp { o: 0, n: w.n as usize, pos, x: w.at, fs: Ghost(fs@) };
    if !holed(u, &y) || !alone(a, fs, &y, u.g.stk, st) { return None; }
    let mut r = st_copy(st);
    let ghost z = r;
    r.log.push(w);
    proof {
        let ns = a.ns@;
        lemma_like_in(ns, *st, z);
        assert(bare_ok(ns, *u, y, z)) by {
            assert forall|i: int, k: int| 0 <= i < z.frs@.len() && 0 <= k < z.frs@[i].locs@.len() implies ((#[trigger] z.frs@[i].locs@[k]) matches LK::Pub(t, m, _) ==> beside(ns, y, u.g.stk, t, m)) by { assert(fr_like(st.frs@[i], z.frs@[i])); assert(st.frs@[i].locs@[k] == z.frs@[i].locs@[k]); }
            assert forall|q: Rho| q.vars.len() > V_RSP implies #[trigger] val(ns, q, y.x) == wrap(q.vars[V_RSP as int] - y.pos) by { lemma_down(ns, q, y.x); }
        }
        assert(more(z, w, r));
        assert(log_in(ns, r.log@)) by { assert forall|k: int| 0 <= k < r.log@.len() implies wr_in(ns, #[trigger] r.log@[k]) by { if k < st.log@.len() { assert(r.log@[k] == st.log@[k]); } } }
        lemma_sees(t, f, ns, y, w, *st, z, r);
    }
    Some(r)
}

/// Whether the last write of `log` at the place of `w` is `w`.
fn has(log: &Vec<Wr>, w: &Wr) -> bool {
    let mut i = log.len();
    while i > 0
        invariant i <= log@.len(),
        decreases i,
    {
        i -= 1;
        if log[i].at == w.at { return log[i].t == w.t && log[i].n == w.n; }
    }
    false
}

/// The first write of the machine's log that MIR's does not have and may have.
pub fn early_x(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &Arena, fs: &Vec<Fact>, log: &Vec<Wr>, st: &SSt) -> (r: Option<SSt>)
    requires a.wf(), facts_in(a.ns@, fs@), st_in(a.ns@, *st), log_in(a.ns@, log@), f < t.funs.len(), t.funs[f as int] == *u,
    ensures r matches Some(st2) ==> st_in(a.ns@, st2) && sees(t, f, fs@, a.ns@, *st, a.ns@, st2),
{
    let mut i: usize = 0;
    while i < log.len()
        invariant a.wf(), facts_in(a.ns@, fs@), st_in(a.ns@, *st), log_in(a.ns@, log@), f < t.funs.len(), t.funs[f as int] == *u,
        decreases log.len() - i,
    {
        let w = log[i];
        i += 1;
        assert(wr_in(a.ns@, log@[i - 1]));
        if has(&st.log, &w) || has_later(log, i, &w) { continue; }
        if let Some(r) = early1(Ghost(t), Ghost(f), u, a, fs, st, w) { return Some(r); }
    }
    None
}

/// Whether `log` has another write at the place of `w` from `i` on.
fn has_later(log: &Vec<Wr>, i: usize, w: &Wr) -> bool {
    let mut j = i;
    while j < log.len()
        decreases log.len() - j,
    {
        if log[j].at == w.at { return true; }
        j += 1;
    }
    false
}

} // verus!
