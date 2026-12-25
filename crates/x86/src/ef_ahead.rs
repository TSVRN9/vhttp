//! **What MIR's block will read, known before it runs** (docs/x86/calls.md §2.4a). LLVM moves a read before a call or a return that MIR does in the same block, and MIR takes such a block
//! only together with the machine's call or `ret`. The facts that a statement leaves are about the valuation at the start of the piece, so they hold already where the
//! block begins, or MIR's run has undefined behaviour from there. `ahead_x` takes them from the statements of the block that `st` is at, as many as there are terms for;
//! MIR stays where it is.
use crate::ef_block::{here_x, stmt_x, Reads};
use crate::ef_end::st_copy;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_led::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::We;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{MirCrate, Statement};
use ctmir::mir::{BasicBlock, Body};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::fit;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{step, stmts};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx as Dump;
#[cfg(verus_keep_ghost)]
use crate::ef_end::lemma_mir_like;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::MS;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::ms_in;
use vstd::prelude::*;

verus! {

/// MIR's next step from `p` is undefined.
pub open spec fn breaks(w: Side, p: Pt) -> bool { exists|ch1: Ch, r: Er| ch_le(p.ch, ch1) && r is Ub && #[trigger] ends(w, ch1, p.c, St::Halt(EOut::Stop(r, p.c.io))) }

/// Where `f0` holds and MIR is as `st` says, `f1` holds too, or MIR's next step is undefined.
#[verifier::opaque]
pub open spec fn ahead(w: Side, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) ==> facts_ok(n1, b.q, f1) || breaks(w, p)
}

pub proof fn lemma_ahead_trans(w: Side, a0: Arena, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, n2: Seq<Node>, f2: Seq<Fact>)
    requires ahead(w, a0.ns@, f0, st, a1.ns@, f1), ahead(w, a1.ns@, f1, st, n2, f2), ext(a0, a1), st_in(a0.ns@, st),
    ensures ahead(w, a0.ns@, f0, st, n2, f2),
{
    reveal(ahead);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && knows(w, b) implies facts_ok(n2, b.q, f2) || breaks(w, p) by { lemma_mir_ext(a0, a1, st, b, v, p); }
}

// ---- the locals that live ----

/// The bytes of a living object that the machine has.
proof fn lemma_alive_obj(b: Bk, v: Vw, s: crate::state::MState, id: nat, x: u64)
    requires reach(b, v), crate::eff_abi::mem_rep(v.kn, v.mem, v.l, s), crate::eff_abi::seen(v.mem, v.l, id), (v.l.at)(id) == Some(x as nat), v.mem.objs[id as int].size <= u64::MAX,
    ensures lv_at(b.q.lv, x, v.mem.objs[id as int].size as u64),
{
    let o = v.mem.objs[id as int];
    assert(crate::eff_abi::obj_rep(v.kn, v.mem, v.l, o, x as nat, s));
    assert forall|y: u64| x <= y < x + o.size implies #[trigger] b.q.lv.contains(y) by { assert(on_obj(v.mem, v.l, id, y)); }
}

/// The bytes of a local that others may reach, and that lives, are bytes of a living object.
proof fn lemma_alive(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, i: int, k: int, t: usize, n: usize)
    requires mir_ok(ns, st, b, v, p), 0 <= i < st.frs@.len(), 0 <= k < st.frs@[i].locs@.len(), st.frs@[i].locs@[k] == LK::Pub(t, n, true),
    ensures lv_at(b.q.lv, val(ns, b.q, t), n as u64),
{
    let f = p.c.stk[b.low.len() + i];
    assert(st_ok(cx_of(b, v), ns, b.q, st, p.c));
    crate::ef_store::lemma_st_facts(cx_of(b, v), ns, b.q, st, p.c);
    assert(fr_ok(v, ns, b.q, st.frs@[i], f));
    assert(loc_ok(v, ns, b.q, st.frs@[i].locs@[k], f.locs[k]));
    lemma_alive_obj(b, v, virt(cx_of(b, v), ns, b.q, st.log@), f.locs[k], val(ns, b.q, t));
}

/// The facts, and that the bytes of local `k` of activation `i` are those of a living object.
fn alive_one(a: &mut Arena, fs: Vec<Fact>, st: &SSt, i: usize, k: usize) -> (r: Vec<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), i < st.frs@.len(), k < st.frs@[i as int].locs@.len(),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), forall|w: Side| #[trigger] ahead(w, old(a).ns@, fs@, *st, final(a).ns@, r@),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(a0); assert(fr_in(a0.ns@, st.frs@[i as int])); }
    let (t, n) = match st.frs[i].locs[k] { LK::Pub(t, n, true) if n > 0 => (t, n), _ => {
        proof { assert forall|w: Side| #[trigger] ahead(w, a0.ns@, fs@, *st, a0.ns@, fs@) by { reveal(ahead); } }
        return fs;
    } };
    let c = konst(a, n as u64);
    let ghost a1 = *a;
    let l = intern(a, Node::Live(t, c));
    proof { lemma_ext_trans(a0, a1, *a); lemma_facts_ext(a0, *a, fs@); }
    let mut m = crate::tv_was::woken(a, &fs, t, n as u64);
    let ghost (f0, m0) = (fs@, m@);
    m.push(Fact { t: l, v: 1 });
    proof { assert forall|j: int| 0 <= j < m@.len() implies (#[trigger] m@[j]).t < a.ns@.len() by { if j < m0.len() { assert(m@[j] == m0[j]); } } }
    let r = crate::tv_was::with_facts(a, fs, &m);
    proof {
        let ns = a.ns@;
        assert forall|w: Side| #[trigger] ahead(w, a0.ns@, f0, *st, ns, r@) by {
            reveal(ahead);
            assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(a0.ns@, *st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && knows(w, b) implies facts_ok(ns, b.q, r@) || breaks(w, p) by {
                lemma_mir_ext(a0, *a, *st, b, v, p);
                lemma_alive(ns, *st, b, v, p, i as int, k as int, t, n);
                lemma_facts_ext(a0, *a, f0);
                assert(facts_ok(ns, b.q, f0));
                assert(lv_at(b.q.lv, val(ns, b.q, t), n as u64));
                lemma_ext_val(a1, *a, b.q, c);
                assert(val(ns, b.q, l) == 1);
                assert(crate::tv_was::wakes(ns, f0, t, n as u64, m0));
                assert(facts_ok(ns, b.q, m0));
                assert forall|j: int| 0 <= j < m@.len() implies val(ns, b.q, (#[trigger] m@[j]).t) == m@[j].v by { if j < m0.len() { assert(m@[j] == m0[j]); } }
                assert(facts_ok(ns, b.q, m@));
            }
        }
    }
    r
}

/// **That the locals of the piece live**, as far as it is known, and what follows of loads there (`tv_was::woken`): a machine reads a local before MIR does, or where MIR reads its own copy.
#[verifier::loop_isolation(false)]
pub fn alive_x(a: &mut Arena, fs: &Vec<Fact>, st: &SSt) -> (r: Vec<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), forall|w: Side| #[trigger] ahead(w, old(a).ns@, fs@, *st, final(a).ns@, r@),
{
    let ghost a0 = *a;
    let mut r = crate::tv_seg::facts_clone(fs);
    proof { lemma_ext_refl(a0); assert forall|w: Side| #[trigger] ahead(w, a0.ns@, fs@, *st, a0.ns@, r@) by { reveal(ahead); } }
    let mut i: usize = 0;
    while i < st.frs.len()
        invariant i <= st.frs@.len(), a0 == *old(a), a.wf(), ext(a0, *a), facts_in(a.ns@, r@), forall|w: Side| #[trigger] ahead(w, a0.ns@, fs@, *st, a.ns@, r@),
        decreases st.frs.len() - i,
    {
        let mut k: usize = 0;
        while k < st.frs[i].locs.len()
            invariant i < st.frs@.len(), k <= st.frs@[i as int].locs@.len(), a0 == *old(a), a.wf(), ext(a0, *a), facts_in(a.ns@, r@), forall|w: Side| #[trigger] ahead(w, a0.ns@, fs@, *st, a.ns@, r@),
            decreases st.frs@[i as int].locs@.len() - k,
        {
            let ghost (a1, f1) = (*a, r@);
            proof { crate::ef_block::lemma_st_in(a0, a1, *st); }
            r = alive_one(a, r, st, i, k);
            proof {
                lemma_ext_trans(a0, a1, *a);
                assert forall|w: Side| #[trigger] ahead(w, a0.ns@, fs@, *st, a.ns@, r@) by {
                    assert(ahead(w, a0.ns@, fs@, *st, a1.ns@, f1));
                    lemma_ahead_trans(w, a0, fs@, *st, a1, f1, a.ns@, r@);
                }
            }
            k += 1;
        }
        i += 1;
    }
    r
}

/// Statements that come to an end stop the block there.
proof fn lemma_stopped(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, ss: Seq<Statement>, n: nat, k: nat)
    requires stmts(m, e, bd, mem, fr, ss, n) is Err, n <= k <= ss.len(),
    ensures stmts(m, e, bd, mem, fr, ss, k) == stmts(m, e, bd, mem, fr, ss, n),
    decreases k,
{
    if k > n { lemma_stopped(m, e, bd, mem, fr, ss, n, (k - 1) as nat); }
}

/// An undefined statement makes the step undefined.
proof fn lemma_breaks(w: Side, bd: Body, k: BasicBlock, n: nat, p: Pt, ch1: Ch, x: Er)
    requires
        p.c.stk.len() > 0, ({ let f = p.c.stk.last(); f.inst < w.m.insts@.len() && w.m.insts@[f.inst as int].body == Some(bd) && f.bb < bd.blocks@.len() && bd.blocks@[f.bb as int] == k }),
        n <= k.statements@.len(), ch_le(p.ch, ch1), x is Ub, forall|e: EEnv| #[trigger] under(w, e, ch1) ==> stmts(w.m, e, bd, p.c.mem, p.c.stk.last(), k.statements@, n) == Err::<(Mem, EFr), Er>(x),
    ensures breaks(w, p),
{
    let ss = k.statements@;
    assert forall|f: Nums| #[trigger] agrees(f, ch1) implies step(w.m, spot(w.fx, ch1, f), p.c) == St::Halt(EOut::Stop(x, p.c.io)) by {
        let e = spot(w.fx, ch1, f);
        lemma_ch_refl(ch1);
        assert(under(w, e, ch1));
        lemma_stopped(w.m, e, bd, p.c.mem, p.c.stk.last(), ss, n, ss.len());
        ctmir::sem_eff_jump::lemma_step(w.m, e, p.c, bd);
    }
    assert(ends(w, ch1, p.c, St::Halt(EOut::Stop(x, p.c.io))));
}

/// What the first `n` statements of the block leave holds before them.
proof fn lemma_ahead(w: Side, bd: Body, k: BasicBlock, n: nat, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, st1: SSt)
    requires at_block(w, st, bd, k), n <= k.statements@.len(), stmts_go(w, bd, k.statements@, n, n0, f0, st, n1, f1, st1),
    ensures ahead(w, n0, f0, st, n1, f1),
{
    let ss = k.statements@;
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies facts_ok(n1, b.q, f1) || breaks(w, p) by {
        assert(exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, bd, p, ss, n), n1, f1, st1, b, p, ch1, v1, o)) by { reveal(stmts_go); }
        let (ch1, v1, o) = choose|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, bd, p, ss, n), n1, f1, st1, b, p, ch1, v1, o);
        assert(fr_ok(v, n0, b.q, st.frs@[st.frs@.len() - 1], p.c.stk[b.low.len() + (st.frs@.len() - 1)]));
        if let Err(x) = o {
            let r0 = ran(w, bd, p, ss, n);
            assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies stmts(w.m, e, bd, p.c.mem, p.c.stk.last(), ss, n) == Err::<(Mem, EFr), Er>(x) by { assert(r0(e) == o); }
            lemma_breaks(w, bd, k, n, p, ch1, x);
        }
    }
    reveal(ahead);
}

/// The facts that the statements from the `i`th on leave, up to one without terms.
fn from_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, k: &BasicBlock, i: usize, f: Vec<Fact>, s: SSt, Ghost(n0): Ghost<Seq<Node>>, Ghost(f0): Ghost<Seq<Fact>>, Ghost(g0): Ghost<SSt>) -> (r: Vec<Fact>)
    requires
        old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, f@), st_in(old(a).ns@, s), i <= k.statements@.len(),
        forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> at_block(w, g0, *bd, *k) && #[trigger] stmts_go(w, *bd, k.statements@, i as nat, n0, f0, g0, old(a).ns@, f@, s),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@),
        forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] ahead(w, n0, f0, g0, final(a).ns@, r@),
    decreases k.statements.len() - i,
{
    let ghost (a1, f1, s1) = (*a, f@, s);
    proof {
        lemma_ext_refl(a1);
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] ahead(w, n0, f0, g0, a1.ns@, f1) by {
            assert(stmts_go(w, *bd, k.statements@, i as nat, n0, f0, g0, a1.ns@, f1, s1));
            lemma_ahead(w, *bd, *k, i as nat, n0, f0, g0, a1.ns@, f1, s1);
        }
    }
    if i >= k.statements.len() { return f; }
    match stmt_x(rd, a, c, bd, &f, s, &k.statements[i].kind) {
        None => {
            proof {
                lemma_facts_ext(a1, *a, f1);
                assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] ahead(w, n0, f0, g0, a.ns@, f1) by { assert(ahead(w, n0, f0, g0, a1.ns@, f1)); reveal(ahead); }
            }
            f
        },
        Some((f2, s2)) => {
            let ghost a2 = *a;
            let j = i + 1;
            proof {
                assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies at_block(w, g0, *bd, *k) && #[trigger] stmts_go(w, *bd, k.statements@, j as nat, n0, f0, g0, a2.ns@, f2@, s2) by {
                    assert(stmts_go(w, *bd, k.statements@, i as nat, n0, f0, g0, a1.ns@, f1, s1));
                    assert(stmt_goes(w, *bd, k.statements@[i as int].kind, a1.ns@, f1, s1, a2.ns@, f2@, s2));
                    lemma_more(w, *bd, k.statements@, i as nat, n0, f0, g0, a1.ns@, f1, s1, a2.ns@, f2@, s2);
                }
            }
            proof { assert(forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> at_block(w, g0, *bd, *k)) by { assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies at_block(w, g0, *bd, *k) by { assert(stmts_go(w, *bd, k.statements@, i as nat, n0, f0, g0, a1.ns@, f1, s1)); } } }
            let r = from_x(rd, a, c, bd, k, j, f2, s2, Ghost(n0), Ghost(f0), Ghost(g0));
            proof { lemma_ext_trans(a1, a2, *a); }
            r
        },
    }
}

/// **What MIR's state says beside its terms**: that its locals live, and the facts of the statements of the block that it is at.
pub fn ahead_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: &SSt) -> (r: Option<Vec<Fact>>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(f1) ==> facts_in(final(a).ns@, f1@) && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] ahead(w, old(a).ns@, fs@, *st, final(a).ns@, f1@),
{
    let ghost a0 = *a;
    let g = alive_x(a, fs, st);
    let ghost a1 = *a;
    proof { crate::ef_block::lemma_st_in(a0, a1, *st); }
    let r = block_ahead(rd, a, c, &g, st);
    proof { lemma_ext_trans(a0, a1, *a); }
    match r {
        None => {
            proof {
                lemma_facts_ext(a1, *a, g@);
                assert forall|w: Side| #[trigger] ahead(w, a0.ns@, fs@, *st, a.ns@, g@) by { assert(ahead(w, a0.ns@, fs@, *st, a1.ns@, g@)); reveal(ahead); }
            }
            Some(g)
        },
        Some(f) => {
            proof {
                assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] ahead(w, a0.ns@, fs@, *st, a.ns@, f@) by {
                    assert(ahead(w, a0.ns@, fs@, *st, a1.ns@, g@) && ahead(w, a1.ns@, g@, *st, a.ns@, f@));
                    lemma_ahead_trans(w, a0, fs@, *st, a1, g@, a.ns@, f@);
                }
            }
            Some(f)
        },
    }
}

/// The facts of the statements of the block that `st` is at, or of the first of them.
fn block_ahead<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: &SSt) -> (r: Option<Vec<Fact>>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(f1) ==> facts_in(final(a).ns@, f1@) && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] ahead(w, old(a).ns@, fs@, *st, final(a).ns@, f1@),
{
    let ghost (a0, s0) = (*a, *st);
    proof { lemma_ext_refl(*a); }
    let s1 = st_copy(st);
    let ghost g1 = s1;
    proof { crate::ef_walk::lemma_like_in(a0.ns@, s0, s1); }
    let (bd, k) = here_x(c, &s1)?;
    let f = crate::tv_seg::facts_clone(fs);
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies at_block(w, g1, *bd, *k) && #[trigger] stmts_go(w, *bd, k.statements@, 0, a0.ns@, fs@, g1, a0.ns@, f@, s1) by { lemma_none(w, *bd, k.statements@, a0.ns@, fs@, g1); }
    }
    let r = from_x(rd, a, c, bd, k, 0, f, s1, Ghost(a0.ns@), Ghost(fs@), Ghost(g1));
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] ahead(w, a0.ns@, fs@, s0, a.ns@, r@) by {
            assert(ahead(w, a0.ns@, fs@, g1, a.ns@, r@));
            reveal(ahead);
            assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(a0.ns@, s0, b, v, p) && facts_ok(a0.ns@, b.q, fs@) && knows(w, b) implies facts_ok(a.ns@, b.q, r@) || breaks(w, p) by { lemma_mir_like(a0.ns@, s0, g1, b, v, p); }
        }
    }
    Some(r)
}

/// `g` has a fact that `fs` has not.
pub fn has_new(fs: &Vec<Fact>, g: &Vec<Fact>) -> bool {
    let mut i: usize = 0;
    while i < g.len()
        decreases g.len() - i,
    {
        let mut k: usize = 0;
        while k < fs.len() && !(fs[k].t == g[i].t && fs[k].v == g[i].v)
            invariant i < g@.len(),
            decreases fs.len() - k,
        { k += 1; }
        if k == fs.len() { return true; }
        i += 1;
    }
    false
}

/// **A node with the facts of the block ahead.**
pub proof fn thm_led_ahead(z: Wk, f: nat, a0: Arena, a1: Arena, f0: Seq<Fact>, f1: Seq<Fact>, m: MS, st: SSt, h: Went)
    requires
        tb_ok(z), ext(a0, a1), ms_in(a0.ns@, gl(z, f).stk, m), st_in(a0.ns@, st), forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) ==> #[trigger] ahead(w, a0.ns@, f0, st, a1.ns@, f1),
        led(z, f, a1.ns@, f1, m, st, h),
    ensures led(z, f, a0.ns@, f0, m, st, h),
{
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), a0.ns@, f0, m, st, h) by {
        let (inv, hy, g) = (inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f));
        lemma_hy(z, f, w, we);
        assert(seg(w, inv, hy, g, a1.ns@, f1, m, st, h)) by { reveal(led); assert(runs(z, w, we, n)); }
        assert(ahead(w, a0.ns@, f0, st, a1.ns@, f1));
        reveal(seg);
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, a0.ns@, m, b, p) && #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && hy(b) implies goal(w, inv, p, h) by {
            assert(hy_of(z.t, we, f)(b));
            assert(facts_ok(a1.ns@, b.q, f1) || breaks(w, p)) by { reveal(ahead); }
            if breaks(w, p) {
                let (ch1, r) = choose|ch1: Ch, r: Er| ch_le(p.ch, ch1) && r is Ub && #[trigger] ends(w, ch1, p.c, St::Halt(EOut::Stop(r, p.c.io)));
                lemma_mir_stop(w, inv, p, ch1, r, h);
            } else {
                lemma_mac_ext(w, g, a0, a1, m, b, p);
                lemma_mir_ext(a0, a1, st, b, v, p);
            }
        }
    }
    reveal(led);
}

} // verus!
