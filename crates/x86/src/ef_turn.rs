//! **The two tables make one simulation**: until `rt_start` has set the allocator up the runs go on in the first, and from its idle place on in the second.
//!
//! What is asked of MIR beside `ef_tame::main_tame`: where the run comes to that place its records make a heap (`raw` names the configurations where they do not).
#[allow(unused_imports)]
use crate::abi::*;
use crate::ef_act::*;
#[cfg(verus_keep_ghost)]
use crate::ef_arrive::joins_x;
use crate::ef_block::*;
#[cfg(verus_keep_ghost)]
use crate::ef_begin::*;
use crate::ef_call::*;
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_first::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_known::*;
use crate::ef_led::*;
#[cfg(verus_keep_ghost)]
use crate::ef_rom::*;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_tame::*;
use crate::ef_warm::*;
use crate::elf::Image;
use crate::rt_boot::Boot;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::whole::*;
use ctmir::mir::MirCrate;
use ctmir::sem_eff::Cfg;
#[cfg(verus_keep_ghost)]
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::state::writable;
use vstd::prelude::*;

verus! {

// ---- the change over ----

/// The state at `c0` is that of the cut `c1`, where nothing but the records is known of the machine.
pub open spec fn turns(t: Tab, c0: Stop, c1: Stop, g: nat) -> bool {
    c0.f == c1.f && bare_stop(t, c1, g) && exists|a: Arena, ids: Seq<usize>, ps: Seq<usize>| ext(c0.a, a) && #[trigger] joins(t, c1, a.ns@, c0.facts@, c0.m, c0.st, ids, ps)
}

/// The configuration is at block `k` of `insts[i]`.
pub open spec fn at_block(c: Cfg, i: nat, k: nat) -> bool { c.stk.len() > 0 && c.stk.last().inst == i && c.stk.last().bb == k }

/// It is there and the records are no heap.
pub open spec fn raw(m: MirCrate, i: nat, k: nat) -> spec_fn(Cfg) -> bool {
    |c: Cfg| at_block(c, i, k) && !set_up(c.mem, m.allocs@.len() as int, c.mem.objs[m.allocs@.len() as int].addr as u64)
}

/// The last activation of `c`.
pub open spec fn placed(c: Stop, i: nat, k: nat) -> bool { c.st.frs@.len() > 0 && c.st.frs@.last().inst == i && c.st.frs@.last().bb == k }

/// **From the idle place the pair is at the second table's cut**, or the configuration is one that no run comes to.
#[verifier::spinoff_prover]
pub proof fn thm_turn(t: Tab, m: MirCrate, we: We, w: Side, c0: Stop, c1: Stop, g: nat, i: nat, k: nat, b: Bk, v: Vw, p: Pt)
    requires
        at(t, we, w, c0, b, v, p), turns(t, c0, c1, g), placed(c0, i, k), !we.heap, we.f == m.allocs@.len() + 1, ms_in(c0.a.ns@, t.funs[c0.f as int].g.stk, c0.m), st_in(c0.a.ns@, c0.st), facts_in(c0.a.ns@, c0.facts@),
        !or_named(m, raw(m, i, k))(p.c),
    ensures exists|b1: Bk, v1: Vw| #[trigger] at(t, we_up(we), w, c1, b1, v1, p),
{
    let (a, ids, ps) = choose|a: Arena, ids: Seq<usize>, ps: Seq<usize>| ext(c0.a, a) && #[trigger] joins(t, c1, a.ns@, c0.facts@, c0.m, c0.st, ids, ps);
    lemma_mac_ext(w, t.funs[c0.f as int].g, c0.a, a, c0.m, b, p);
    lemma_mir_ext(c0.a, a, c0.st, b, v, p);
    crate::tv_cut::lemma_facts_ext(c0.a, a, c0.facts@);
    assert(crate::ef_cut::ends(t, we, w, c1, a.ns@, c0.facts@, c0.m, c0.st, ids, ps, b, v, p));
    thm_arrive(t, we, w, c1, a.ns@, c0.facts@, c0.m, c0.st, ids, ps, b, v, p);
    let (b1, v1) = (next(t, c1, a.ns@, ids, b, v, p), v_next(v, ps));
    assert(at_block(p.c, i, k)) by { lemma_placed(c0.a.ns@, c0.st, b, v, p, i, k); }
    assert(p.c.mem == v1.mem);
    assert(footing(t, we, c1.f as nat, b1)) by { reveal(begun); }
    assert(cold(we, v1.mem, v1.l));
    assert(p.c.mem.objs[we.f - 1].addr == we.kn.recs) by { reveal(cold); }
    thm_warm(t, we, w, c1, g, b1, v1, p);
    assert(at(t, we_up(we), w, c1, b_up(b1, t.funs[c1.f as int].hs@, v1), v_up(v1), p));
}

proof fn lemma_placed(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, i: nat, k: nat)
    requires mir_ok(ns, st, b, v, p), st.frs@.len() > 0, st.frs@.last().inst == i, st.frs@.last().bb == k,
    ensures at_block(p.c, i, k),
{
    let j = st.frs@.len() - 1;
    assert(fr_ok(v, ns, b.q, st.frs@[j], p.c.stk[b.low.len() + j]));
}

// ---- the whole relation ----

/// What of the two tables was checked, beside that each goes on: they are about the same functions and calls; the runs begin at the cut `e` of the first, which is idle at `k`; the second has its cut `h` there.
pub open spec fn paired(z0: Wk, z1: Wk, e: int, k: usize, h: int, g: nat, i: nat, bb: nat) -> bool {
    &&& !z0.up && z1.up && z1.idle is None && z0.idle == Some(k) && z0.c == z1.c && z0.rd == z1.rd && z0.img == z1.img && z0.re.recs == z1.re.recs && tab(z0.t) == tab(z1.t)
    &&& 0 <= e < z0.t.cuts@.len() && e != k && 0 <= h < z1.t.cuts@.len()
    &&& stop_at(z0.t, k as int) matches Some(c0) && turns(tab(z0.t), c0, z1.t.cuts@[h], g) && placed(c0, i, bb) && stop_ok(z0.t, c0)
}

/// The pairs that the first table goes on from, and those of the second.
pub open spec fn both(z0: Wk, z1: Wk, we: We, w: Side) -> spec_fn(Pt) -> bool { |p: Pt| rel_on(z0, we, w)(p) || rel_of(z1.t, we_up(we), w)(p) }

/// **From each of its pairs the runs go on to another**, or end, or come to one that no run comes to.
#[verifier::spinoff_prover]
pub proof fn thm_both(z0: Wk, z1: Wk, e: int, k: usize, h: int, g: nat, i: nat, bb: nat, w: Side, we: We, inv: spec_fn(Pt) -> bool, p: Pt)
    requires
        all_led(z0), all_led(z1), paired(z0, z1, e, k, h, g, i, bb), run_of(z0, w, we), we.f == w.m.allocs@.len() + 1, forall|q: Pt| #[trigger] both(z0, z1, we, w)(q) ==> inv(q), both(z0, z1, we, w)(p),
    ensures goal(w, or_bad(w, inv, or_named(w.m, raw(w.m, i, bb))), p, Went { mir: false, mach: false }),
{
    let (bad, on) = (or_named(w.m, raw(w.m, i, bb)), rel_on(z0, we, w));
    let all = or_bad(w, inv, bad);
    assert forall|q: Pt| #[trigger] inv_of(z1.t, we_up(we), w)(q) implies all(q) by { if rel_of(z1.t, we_up(we), w)(q) { assert(both(z0, z1, we, w)(q)); } }
    assert forall|q: Pt| #[trigger] inv_of(z0.t, we, w)(q) implies all(q) by {
        if rel_of(z0.t, we, w)(q) && !bad(q.c) {
            let (j, b, v) = choose|j: int, b: Bk, v: Vw| #[trigger] stands_at(z0.t, we, w, j, b, v, q);
            if idles(z0, j) {
                let (c0, c1) = (stop_at(z0.t, k as int)->Some_0, z1.t.cuts@[h]);
                thm_turn(tab(z0.t), w.m, we, w, c0, c1, g, i, bb, b, v, q);
                let (b1, v1) = choose|b1: Bk, v1: Vw| #[trigger] at(tab(z0.t), we_up(we), w, c1, b1, v1, q);
                assert(stands_at(z1.t, we_up(we), w, h, b1, v1, q));
                assert(rel_of(z1.t, we_up(we), w)(q));
            } else { assert(on(q)); }
            assert(both(z0, z1, we, w)(q));
        }
    }
    if on(p) { theorem_led(z0, w, we, all, p); } else {
        let (j, b, v) = choose|j: int, b: Bk, v: Vw| #[trigger] stands_at(z1.t, we_up(we), w, j, b, v, p);
        assert(stands_at(z1.t, we_up(we), w, j, b, v, p) && !idles(z1, j));
        assert(rel_on(z1, we_up(we), w)(p));
        assert(run_of(z1, w, we_up(we)));
        theorem_led(z1, w, we_up(we), all, p);
    }
}

// ---- from the start ----

/// Less stack is asked for.
proof fn lemma_less_stack(img: Image, bt: Boot, stk: nat, x: Start)
    requires at_main(img, bt, stk, x), stk >= 8,
    ensures at_main(img, bt, (stk - 8) as nat, x), x.s.gpr[4] - (stk - 8) > 0,
{
    let (s, sp) = (x.s, x.s.gpr[4]);
    let (a, n, a1, n1) = ((sp - stk) as u64, stk + 8, (sp - (stk - 8)) as u64, (stk - 8) + 8);
    assert(crate::state::mapped(s, a1, n1 as nat)) by { assert forall|i: int| 0 <= i < n1 implies s.mem.dom().contains(#[trigger] wrap(a1 + i)) by { assert(wrap(a1 + i) == wrap(a + (i + 8))); } }
    assert(crate::state::writable(s, a1, n1 as nat)) by { assert forall|i: int| 0 <= i < n1 implies s.wr.contains(#[trigger] wrap(a1 + i)) by { assert(wrap(a1 + i) == wrap(a + (i + 8))); } }
}

/// The run that `we0` is of.
proof fn lemma_run0(z: Wk, bt: Boot, stk: nat, x: Start)
    requires
        !z.up, at_main(*z.img, bt, stk, x), stk + 8 <= crate::ef_few::DEEP, x.s.gpr[4] - stk > 0, z.re.recs == bt.recs, z.img.fixed, z.c.m.allocs@.len() < 0x1000_0000,
    ensures run_of(z, side(*z.c.m, fx0(z.c.env), known_of(z.rd.k, bt.recs), *z.img, bt, x), we0(*z.img, *z.c.m, z.c.env, z.rd.k, bt, stk, x)),
{
    assert(x.base == 0) by { reveal(crate::elf::loaded); }
}

/// The relation of the simulation, for the run of `w`.
pub open spec fn led_by(z0: Wk, z1: Wk) -> spec_fn(Side, Pt) -> bool {
    |w: Side, q: Pt| exists|we: We| #[trigger] run_of(z0, w, we) && we.f == z0.c.m.allocs@.len() + 1 && both(z0, z1, we, w)(q)
}

/// What the checks and the hypotheses are to say.
pub open spec fn rows_ok(z0: Wk, z1: Wk, bt: Boot, r: nat, stk: nat, ps: Seq<u64>, e: int, k: usize, h: int, g: nat, i: nat, bb: nat) -> bool {
    &&& all_led(z0) && all_led(z1) && paired(z0, z1, e, k, h, g, i, bb) && z0.re.recs == bt.recs && 8 <= stk <= crate::ef_few::DEEP && z0.c.m.allocs@.len() < 0x1000_0000 && z0.img.fixed
    &&& ready(*z0.img, *z0.c.m, z0.c.env, z0.rd.k, bt, tab(z0.t), z0.t.cuts@[e].f as int, r, (stk - 8) as nat) && opens_at(*z0.c.m, tab(z0.t), z0.t.cuts@[e], r, ps)
}

pub open spec fn side_of(z: Wk, bt: Boot, x: Start) -> Side { side(*z.c.m, fx0(z.c.env), known_of(z.rd.k, bt.recs), *z.img, bt, x) }

/// The first pair is one of the relation.
#[verifier::spinoff_prover]
proof fn lemma_opens(z0: Wk, z1: Wk, bt: Boot, r: nat, stk: nat, ps: Seq<u64>, e: int, k: usize, h: int, g: nat, i: nat, bb: nat, x: Start)
    requires rows_ok(z0, z1, bt, r, stk, ps, e, k, h, g, i, bb), at_main(*z0.img, bt, stk, x),
    ensures led_by(z0, z1)(side_of(z0, bt, x), first_pt(*z0.c.m, fx0(z0.c.env), bt, r, x, seat_at(*z0.c.m, z0.c.env, r, ps, x.s.gpr[4]))),
{
    hide(at_main);
    hide(first_pt);
    hide(all_led);
    hide(paired);
    hide(run_of);
    let (img, m, c, kt, t) = (*z0.img, *z0.c.m, z0.c.env, z0.rd.k, tab(z0.t));
    let (w, p) = (side_of(z0, bt, x), first_pt(m, fx0(c), bt, r, x, seat_at(m, c, r, ps, x.s.gpr[4])));
    let sk = (stk - 8) as nat;
    let we = we0(img, m, c, kt, bt, sk, x);
    assert(!z0.up && z0.idle == Some(k) && e != k && 0 <= e < z0.t.cuts@.len()) by { reveal(paired); }
    lemma_less_stack(img, bt, stk, x);
    lemma_run0(z0, bt, sk, x);
    thm_first(img, m, c, kt, bt, t, z0.t.cuts@[e], r, sk, ps, x);
    let (b, v) = choose|b: Bk, v: Vw| #[trigger] at(t, we, w, z0.t.cuts@[e], b, v, p);
    assert(stands_at(z0.t, we, w, e, b, v, p) && !idles(z0, e));
    assert(rel_on(z0, we, w)(p));
    assert(both(z0, z1, we, w)(p));
    assert(run_of(z0, w, we));
}

/// And the runs go on in it.
#[verifier::spinoff_prover]
proof fn lemma_goes_on(z0: Wk, z1: Wk, bt: Boot, r: nat, stk: nat, ps: Seq<u64>, e: int, k: usize, h: int, g: nat, i: nat, bb: nat, w: Side, q: Pt)
    requires rows_ok(z0, z1, bt, r, stk, ps, e, k, h, g, i, bb), led_by(z0, z1)(w, q), w.m == *z0.c.m,
    ensures goal(w, or_bad(w, |q: Pt| led_by(z0, z1)(w, q), or_named(*z0.c.m, raw(*z0.c.m, i, bb))), q, Went { mir: false, mach: false }),
{
    hide(all_led);
    hide(paired);
    hide(run_of);
    hide(both);
    let we = choose|we: We| #[trigger] run_of(z0, w, we) && we.f == z0.c.m.allocs@.len() + 1 && both(z0, z1, we, w)(q);
    let iv = |q: Pt| led_by(z0, z1)(w, q);
    assert forall|q1: Pt| #[trigger] both(z0, z1, we, w)(q1) implies iv(q1) by { assert(run_of(z0, w, we)); }
    thm_both(z0, z1, e, k, h, g, i, bb, w, we, iv, q);
}

/// So it takes the runs up.
#[verifier::spinoff_prover]
proof fn lemma_takes_up(z0: Wk, z1: Wk, bt: Boot, r: nat, stk: nat, ps: Seq<u64>, e: int, k: usize, h: int, g: nat, i: nat, bb: nat)
    requires rows_ok(z0, z1, bt, r, stk, ps, e, k, h, g, i, bb),
    ensures taken_up(*z0.img, *z0.c.m, z0.c.env, z0.rd.k, bt, r, stk, ps, led_by(z0, z1), or_named(*z0.c.m, raw(*z0.c.m, i, bb))),
{
    hide(at_main);
    hide(rows_ok);
    hide(first_pt);
    hide(led_by);
    let (img, m, c, kt) = (*z0.img, *z0.c.m, z0.c.env, z0.rd.k);
    let (bad, inv) = (or_named(m, raw(m, i, bb)), led_by(z0, z1));
    assert forall|x: Start| #[trigger] at_main(img, bt, stk, x) implies {
        let (w, p) = (side(m, fx0(c), known_of(kt, bt.recs), img, bt, x), first_pt(m, fx0(c), bt, r, x, seat_at(m, c, r, ps, x.s.gpr[4])));
        &&& forall|q: Pt| #[trigger] inv(w, q) ==> goal(w, or_bad(w, |q: Pt| inv(w, q), bad), q, Went { mir: false, mach: false })
        &&& inv(w, p)
    } by {
        let w = side(m, fx0(c), known_of(kt, bt.recs), img, bt, x);
        lemma_opens(z0, z1, bt, r, stk, ps, e, k, h, g, i, bb, x);
        assert forall|q: Pt| #[trigger] inv(w, q) implies goal(w, or_bad(w, |q: Pt| inv(w, q), bad), q, Went { mir: false, mach: false }) by {
            lemma_goes_on(z0, z1, bt, r, stk, ps, e, k, h, g, i, bb, w, q);
        }
    }
}

/// **`rt_start`'s row, from the tables.**
pub proof fn thm_rows(z0: Wk, z1: Wk, bt: Boot, r: nat, stk: nat, ps: Seq<u64>, e: int, k: usize, h: int, g: nat, i: nat, bb: nat)
    requires
        rows_ok(z0, z1, bt, r, stk, ps, e, k, h, g, i, bb), known_right(*z0.img, *z0.c.m, z0.c.env, z0.rd.k, bt),
        main_tame(*z0.c.m, r), main_shuns(*z0.c.m, r, raw(*z0.c.m, i, bb)),
    ensures main_refines(*z0.img, *z0.c.m, bt, r, stk),
{
    lemma_takes_up(z0, z1, bt, r, stk, ps, e, k, h, g, i, bb);
    assert(begin_ok(*z0.c.m, bt, r)) by { reveal(ready); }
    lemma_row_of(*z0.img, *z0.c.m, z0.c.env, z0.rd.k, bt, r, stk, ps, led_by(z0, z1), i, bb);
}

proof fn lemma_stepped(img: Image, m: MirCrate, c: ctmir::sem_eff_xm::XEnv, kt: KTab, bt: Boot, r: nat, stk: nat, ps: Seq<u64>, inv: spec_fn(Side, Pt) -> bool, bad: spec_fn(Cfg) -> bool)
    requires begin_ok(m, bt, r), known_right(img, m, c, kt, bt), main_tame(m, r), main_shuns(m, r, bad), taken_up(img, m, c, kt, bt, r, stk, ps, inv, bad),
    ensures stepped(img, m, bt, r, stk),
{
}

proof fn lemma_row_of(img: Image, m: MirCrate, c: ctmir::sem_eff_xm::XEnv, kt: KTab, bt: Boot, r: nat, stk: nat, ps: Seq<u64>, inv: spec_fn(Side, Pt) -> bool, i: nat, bb: nat)
    requires begin_ok(m, bt, r), known_right(img, m, c, kt, bt), main_tame(m, r), main_shuns(m, r, raw(m, i, bb)), taken_up(img, m, c, kt, bt, r, stk, ps, inv, or_named(m, raw(m, i, bb))),
    ensures main_refines(img, m, bt, r, stk),
{
    thm_unnamed(m, r, raw(m, i, bb));
    lemma_stepped(img, m, c, kt, bt, r, stk, ps, inv, or_named(m, raw(m, i, bb)));
    theorem_begin(img, m, bt, r, stk);
    theorem_main(img, m, bt, r, stk);
}

} // verus!
