//! **A pointer that was followed is aligned** (docs/x86/calls.md §2.4a). A read of a place whose last `*` goes through a pointer that is not aligned for its type is undefined
//! (`sem_eff_ev::get`, `Pl::bad`); LLVM relies on it and loads the one byte that MIR reads with the three behind it, padding of the same word. So a read gives the fact
//! `p & 7 == 0` (or 3) of that pointer `p`, and `ef_wide` turns the permission for the byte into one for the word.
use crate::ef_callee::SV;
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_means::rd_ok;
use crate::ef_path::*;
use crate::ef_proj::*;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_term::*;
use ctmir::mir::{Body, Operand, Place, ProjectionElem};
use ctmir::mir::{MirCrate, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{al_of, szal};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_al_of, Cx as Dump};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::tnorm;
#[cfg(verus_keep_ghost)]
use crate::ef_callee::sv_ok;
use vstd::prelude::*;

verus! {

// ---- in MIR ----

/// The object a pointer is into.
pub open spec fn id_of(p: PV) -> Option<nat> { match p.prov { Some(Prov::Obj { id, .. }) => Some(id), _ => None } }

/// From projection `j` to `n` no pointer is followed.
pub open spec fn flat(ps: Seq<ProjectionElem>, j: nat, n: nat) -> bool { forall|i: int| j <= i < n ==> !((#[trigger] ps[i]) is Deref) }

spec fn beside(x: Pl, y: Pl) -> bool { y.bad == x.bad && id_of(y.p) == id_of(x.p) }

proof fn lemma_shift_id(mem: Mem, p: PV, d: int)
    ensures shift(mem, p, d) matches Ok(r) ==> id_of(r) == id_of(p),
{
}

proof fn lemma_flat_field(m: MirCrate, mem: Mem, pl: Pl, i: nat, ft: Ty)
    ensures fld_pl(m, mem, pl, i, ft) matches Ok(x) ==> beside(pl, x),
{
    hide(shift);
    assert forall|p: PV, d: int| (#[trigger] shift(mem, p, d) matches Ok(r) ==> id_of(r) == id_of(p)) by { lemma_shift_id(mem, p, d); }
    if let Some(k) = pl.var { assert(id_of(ctmir::sem_eff_ty::guard(mem, pl.p, pl.ty, k)) == id_of(pl.p)); }
}

proof fn lemma_flat_elem(m: MirCrate, mem: Mem, pl: Pl, i: nat)
    ensures elem_pl(m, mem, pl, i) matches Ok(x) ==> beside(pl, x),
{
    hide(shift);
    if let Some((_, z)) = ctmir::sem_eff_ty::elem(m, pl.ty) { lemma_shift_id(mem, pl.p, (i * z) as int); }
}

/// A projection that follows no pointer stays in the object, and the place is as good as before.
proof fn lemma_flat_one(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, pl: Pl, pe: ProjectionElem)
    requires !(pe is Deref), proj(m, e, bd, mem, fr, pl, pe) is Ok,
    ensures beside(pl, proj(m, e, bd, mem, fr, pl, pe)->Ok_0),
{
    hide(get);
    hide(fld_pl);
    hide(elem_pl);
    hide(shift);
    hide(id_of);
    match pe {
        ProjectionElem::Field(i, ft) => { lemma_flat_field(m, mem, pl, i as nat, ft); },
        ProjectionElem::Subslice { from, .. } => { if let Some((_, z)) = ctmir::sem_eff_ty::elem(m, pl.ty) { lemma_shift_id(mem, pl.p, (from as nat * z) as int); } },
        _ => { assert forall|i: nat| (#[trigger] elem_pl(m, mem, pl, i) matches Ok(x) ==> beside(pl, x)) by { lemma_flat_elem(m, mem, pl, i); } },
    }
}

proof fn lemma_flat(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, base: Pl, ps: Seq<ProjectionElem>, j: nat, n: nat)
    requires j <= n <= ps.len(), flat(ps, j, n), projs(m, e, bd, mem, fr, base, ps, n) is Ok,
    ensures
        projs(m, e, bd, mem, fr, base, ps, j) is Ok,
        ({ let (x, y) = (projs(m, e, bd, mem, fr, base, ps, j)->Ok_0, projs(m, e, bd, mem, fr, base, ps, n)->Ok_0); y.bad == x.bad && id_of(y.p) == id_of(x.p) }),
    decreases n - j,
{
    hide(proj);
    if j < n {
        lemma_flat(m, e, bd, mem, fr, base, ps, j, (n - 1) as nat);
        assert(!(ps[n - 1] is Deref));
        lemma_flat_one(m, e, bd, mem, fr, projs(m, e, bd, mem, fr, base, ps, (n - 1) as nat)->Ok_0, ps[n - 1]);
    }
}

/// **If the read of `y` is defined, the pointer that its last `*` follows is aligned** and is into the object read.
proof fn lemma_read_level(m: MirCrate, e: EEnv, bd: Body, p: Pt, y: Place, j: nat)
    requires
        0 < j <= y.projection@.len(), y.projection@[j - 1] is Deref, flat(y.projection@, j, y.projection@.len()),
        place(m, e, bd, p.c.mem, p.c.stk.last(), y) matches Ok(pl) && get(m, e, p.c.mem, pl) is Ok,
    ensures
        path(m, e, bd, p, y, j) matches Ok(x) && ty_level(m, x.ty, x.p) && id_of(x.p) == id_of(place(m, e, bd, p.c.mem, p.c.stk.last(), y)->Ok_0.p),
{
    hide(proj);
    let (mem, fr, ps) = (p.c.mem, p.c.stk.last(), y.projection@);
    let base = loc_pl(bd, mem, fr, y.local as nat)->Ok_0;
    let pl = place(m, e, bd, mem, fr, y)->Ok_0;
    lemma_flat(m, e, bd, mem, fr, base, ps, j, ps.len());
    assert(!pl.bad);
    let x = projs(m, e, bd, mem, fr, base, ps, (j - 1) as nat)->Ok_0;
    assert(proj(m, e, bd, mem, fr, x, ps[j - 1]) matches Ok(z) && z.bad == !ty_level(m, z.ty, z.p)) by { reveal(proj); }
}

// ---- on the machine ----

/// `g` divides the alignment `al`.
pub open spec fn parts(g: u64, al: nat) -> bool { (g == 4 || g == 8) && al > 0 && al % (g as nat) == 0 }

proof fn lemma_mod_of(x: nat, al: nat, g: nat)
    requires al > 0, g > 0, al % g == 0, x % al == 0,
    ensures x % g == 0,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, al as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(al as int, g as int);
    let (a, b) = (x as int / al as int, al as int / g as int);
    assert(x == g * (b * a)) by (nonlinear_arith) requires x == al * a, al == g * b;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(b * a, g as int);
    assert(g * (b * a) == (b * a) * g) by (nonlinear_arith);
}

/// An object keeps its alignment on the machine, up to that of a page.
proof fn lemma_like(a: nat, o: nat, p: nat, g: u64, x: u64)
    requires g == 4 || g == 8, a % 4096 == o % 4096, p % (g as nat) == 0, x == wrap(a + p - o),
    ensures x % g == 0,
{
    let y = a + p - o;
    let (k, m, q) = (a as int / 4096 - o as int / 4096, p as int / g as int, y / 0x1_0000_0000_0000_0000);
    assert(a - o == 4096 * k);
    assert(p == g * m) by { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p as int, g as int); }
    assert(x == y - 0x1_0000_0000_0000_0000 * q) by { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(y, 0x1_0000_0000_0000_0000); }
    if g == 4 { assert(x == 4 * (1024 * k + m - 0x4000_0000_0000_0000 * q)); } else { assert(x == 8 * (512 * k + m - 0x2000_0000_0000_0000 * q)); }
}

/// The word of an aligned pointer into a living object is aligned.
proof fn lemma_word_level(v: Vw, s: crate::state::MState, p: PV, x: u64, g: u64)
    requires mem_rep(v.kn, v.mem, v.l, s), ptr_rep(v.kn, v.mem, v.l, p, x as nat), id_of(p) matches Some(id) && id < v.mem.objs.len() && v.mem.objs[id as int].live, g == 4 || g == 8, p.addr % (g as nat) == 0,
    ensures x % g == 0,
{
    let id = id_of(p)->Some_0;
    let o = v.mem.objs[id as int];
    let a = if frozen(v.mem, id) { choose|a: nat| #[trigger] v.kn.copy.contains((id, a)) && x == wrap(a + p.addr - o.addr) } else { (v.l.at)(id)->Some_0 };
    if !frozen(v.mem, id) { assert(seen(v.mem, v.l, id)); }
    assert(obj_rep(v.kn, v.mem, v.l, o, a, s));
    lemma_like(a, o.addr, p.addr, g, x);
}

proof fn lemma_and(x: u64, g: u64)
    requires g == 4 || g == 8, x % g == 0,
    ensures op_val(Op::And, x, (g - 1) as u64) == 0,
{
    if g == 4 { assert(x & 3 == 0) by (bit_vector) requires x % 4 == 0; } else { assert(x & 7 == 0) by (bit_vector) requires x % 8 == 0; }
}

// ---- the claim ----

/// Where the read is defined.
proof fn lemma_level_ok(w: Side, bd: Body, x: Operand, y: Place, j: nat, st: SSt, n1: Seq<Node>, d: SPl, k: bool, a3: Arena, f3: Seq<Fact>, sv: SV, a4: Arena, z: usize, g: u64, t: usize, b: Bk, v: Vw, p: Pt, c1: Ch, c2: Ch, u: Pl, r: EV)
    requires
        x == Operand::Copy(y) || x == Operand::Move(y), 0 < j <= y.projection@.len(), y.projection@[j - 1] is Deref, flat(y.projection@, j, y.projection@.len()),
        d.p == PK::Word(z), al_of(w.m, d.ty) matches Some(al) && parts(g, al), ext(a3, a4), facts_in(a3.ns@, f3), st_in(a3.ns@, st), cks_in(a3.ns@, sv.cs@),
        val(a4.ns@, b.q, t) == op_val(Op::And, val(n1, b.q, z), (g - 1) as u64), szal(w.m, sv.ty) matches Some((c, _)) && c > 0, ch_le(c1, c2),
        forall|e: EEnv| #[trigger] under(w, e, c1) ==> path(w.m, e, bd, p, y, j) == Ok::<Pl, Er>(u), here(v, n1, b.q, d, k, u),
        oper_at(w, bd, x, a3.ns@, f3, st, sv, b, v, Pt { ch: c1, ..p }, c2, Ok(r)),
    ensures facts_ok(a4.ns@, b.q, f3.push(Fact { t, v: 0 })), mir_ok(a4.ns@, st, b, v, Pt { ch: c2, ..p }), sv_ok(v, a4.ns@, b.q, sv, r),
{
    hide(mir_ok);
    hide(under);
    hide(oper);
    hide(path);
    hide(cks_ok);
    hide(here);
    let (p1, p2, e) = (Pt { ch: c1, ..p }, Pt { ch: c2, ..p }, spot(w.fx, c2, nums_of(c2)));
    assert(Pt { ch: c2, ..p1 } == p2);
    crate::ef_take::lemma_under_env(w, c2);
    lemma_under(w, e, c1, c2);
    assert(oper(w.m, e, bd, p.c.mem, p.c.stk.last(), x) == Ok::<EV, Er>(r));
    lemma_read_word(w.m, e, bd, p, x, y, j, u, a3.ns@, st, b, v, p2, n1, d, z, g);
    lemma_and(val(n1, b.q, z), g);
    lemma_mir_ext(a3, a4, st, b, v, p2);
    lemma_cks_ext(a3, a4, v, b.q, sv.cs@, r.bs);
    lemma_push(a3, a4, b.q, f3, t);
}

proof fn lemma_push(a3: Arena, a4: Arena, q: Rho, f3: Seq<Fact>, t: usize)
    requires ext(a3, a4), facts_in(a3.ns@, f3), facts_ok(a3.ns@, q, f3), val(a4.ns@, q, t) == 0,
    ensures facts_ok(a4.ns@, q, f3.push(Fact { t, v: 0 })),
{
    lemma_facts_ext(a3, a4, f3);
    assert(facts_ok(a4.ns@, q, f3));
    let f4 = f3.push(Fact { t, v: 0 });
    assert forall|i: int| 0 <= i < f4.len() implies val(a4.ns@, q, (#[trigger] f4[i]).t) == f4[i].v by {
        if i < f3.len() { assert(f4[i] == f3[i]); assert(val(a4.ns@, q, (#[trigger] f3[i]).t) == f3[i].v); } else { assert(f4[i] == Fact { t, v: 0 }); }
    }
}

/// From one pair, once the place of the pointer is known.
proof fn lemma_level_at(w: Side, bd: Body, x: Operand, y: Place, j: nat, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, d: SPl, k: bool, a3: Arena, f3: Seq<Fact>, sv: SV, a4: Arena, z: usize, g: u64, t: usize, b: Bk, v: Vw, p: Pt, c1: Ch, o1: Result<Pl, Er>)
    requires
        x == Operand::Copy(y) || x == Operand::Move(y), 0 < j <= y.projection@.len(), y.projection@[j - 1] is Deref, flat(y.projection@, j, y.projection@.len()), knows(w, b),
        path_at(w, bd, y, j, n1, f1, st, d, k, b, v, p, c1, o1), oper_goes(w, bd, x, n1, f1, st, a3.ns@, f3, sv), d.p == PK::Word(z), al_of(w.m, d.ty) matches Some(al) && parts(g, al),
        ext(a3, a4), facts_in(a3.ns@, f3), st_in(a3.ns@, st), cks_in(a3.ns@, sv.cs@), val(a4.ns@, b.q, t) == op_val(Op::And, val(n1, b.q, z), (g - 1) as u64),
        szal(w.m, sv.ty) matches Some((c, _)) && c > 0,
    ensures exists|c: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a4.ns@, f3.push(Fact { t, v: 0 }), st, sv, b, v, p, c, o),
{
    hide(mir_ok);
    hide(under);
    hide(oper);
    hide(path);
    hide(here);
    hide(sv_ok);
    hide(facts_ok);
    let (n3, n4, f4) = (a3.ns@, a4.ns@, f3.push(Fact { t, v: 0 }));
    let p1 = Pt { ch: c1, ..p };
    match o1 {
        Err(r) => {
            assert forall|e: EEnv| #[trigger] under(w, e, c1) implies oper(w.m, e, bd, p.c.mem, p.c.stk.last(), x) == Err::<EV, Er>(r) by { assert(path(w.m, e, bd, p, y, j) == o1); lemma_err(w.m, e, bd, p, x, y, j, r); }
            assert(oper_at(w, bd, x, n4, f4, st, sv, b, v, p, c1, Err(r)));
        },
        Ok(u) => {
            assert(mir_ok(n1, st, b, v, p1));
            assert(exists|c: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, n3, f3, st, sv, b, v, p1, c, o)) by { reveal(oper_goes); }
            let (c2, o) = choose|c: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, n3, f3, st, sv, b, v, p1, c, o);
            lemma_ch_trans(p.ch, c1, c2);
            let p2 = Pt { ch: c2, ..p };
            assert(Pt { ch: c2, ..p1 } == p2);
            if let Ok(r) = o { lemma_level_ok(w, bd, x, y, j, st, n1, d, k, a3, f3, sv, a4, z, g, t, b, v, p, c1, c2, u, r); }
            assert(oper_at(w, bd, x, n4, f4, st, sv, b, v, p, c2, o));
        },
    }
}

/// The operand is read, then `t`, the low bits of the word `z` of the pointer that was followed, is known to be 0.
proof fn lemma_level_goes(w: Side, bd: Body, x: Operand, y: Place, j: nat, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, d: SPl, k: bool, a3: Arena, f3: Seq<Fact>, sv: SV, a4: Arena, z: usize, g: u64, t: usize)
    requires
        x == Operand::Copy(y) || x == Operand::Move(y), 0 < j <= y.projection@.len(), y.projection@[j - 1] is Deref, flat(y.projection@, j, y.projection@.len()),
        path_goes(w, bd, y, j, n0, f0, st, n1, f1, d, k), oper_goes(w, bd, x, n1, f1, st, a3.ns@, f3, sv), d.p == PK::Word(z), z < n1.len(), al_of(w.m, d.ty) matches Some(al) && parts(g, al),
        ext(a3, a4), facts_in(a3.ns@, f3), st_in(a3.ns@, st), cks_in(a3.ns@, sv.cs@), forall|q: Rho| #[trigger] val(a4.ns@, q, t) == op_val(Op::And, val(n1, q, z), (g - 1) as u64), t < a4.ns@.len(),
        szal(w.m, sv.ty) matches Some((c, _)) && c > 0,
    ensures oper_goes(w, bd, x, n0, f0, st, a4.ns@, f3.push(Fact { t, v: 0 }), sv),
{
    hide(mir_ok);
    hide(under);
    hide(place);
    hide(get);
    hide(oper);
    hide(path);
    hide(cks_ok);
    hide(here);
    let (n4, f4) = (a4.ns@, f3.push(Fact { t, v: 0 }));
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|c: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, n4, f4, st, sv, b, v, p, c, o) by {
        assert(exists|c: Ch, o: Result<Pl, Er>| #[trigger] path_at(w, bd, y, j, n1, f1, st, d, k, b, v, p, c, o)) by { reveal(path_goes); }
        let (c1, o1) = choose|c: Ch, o: Result<Pl, Er>| #[trigger] path_at(w, bd, y, j, n1, f1, st, d, k, b, v, p, c, o);
        lemma_level_at(w, bd, x, y, j, st, n1, f1, d, k, a3, f3, sv, a4, z, g, t, b, v, p, c1, o1);
    }
    reveal(oper_goes);
}

/// What is undefined on the way is undefined.
proof fn lemma_err(m: MirCrate, e: EEnv, bd: Body, p: Pt, x: Operand, y: Place, j: nat, r: Er)
    requires x == Operand::Copy(y) || x == Operand::Move(y), j <= y.projection@.len(), path(m, e, bd, p, y, j) == Err::<Pl, Er>(r),
    ensures oper(m, e, bd, p.c.mem, p.c.stk.last(), x) == Err::<EV, Er>(r),
{
    hide(get);
    if let Ok(base) = loc_pl(bd, p.c.mem, p.c.stk.last(), y.local as nat) { lemma_projs_fail(m, e, bd, p.c.mem, p.c.stk.last(), base, y.projection@, j, y.projection@.len()); }
}

proof fn lemma_projs_fail(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, base: Pl, ps: Seq<ProjectionElem>, j: nat, n: nat)
    requires j <= n <= ps.len(), projs(m, e, bd, mem, fr, base, ps, j) is Err,
    ensures projs(m, e, bd, mem, fr, base, ps, n) == projs(m, e, bd, mem, fr, base, ps, j),
    decreases n - j,
{
    if j < n { lemma_projs_fail(m, e, bd, mem, fr, base, ps, j, (n - 1) as nat); }
}

/// So the word of the pointer is aligned after a read that is defined.
proof fn lemma_read_word(m: MirCrate, e: EEnv, bd: Body, p: Pt, x: Operand, y: Place, j: nat, u: Pl, n3: Seq<Node>, st: SSt, b: Bk, v: Vw, p2: Pt, n1: Seq<Node>, d: SPl, z: usize, g: u64)
    requires
        x == Operand::Copy(y) || x == Operand::Move(y), 0 < j <= y.projection@.len(), y.projection@[j - 1] is Deref, flat(y.projection@, j, y.projection@.len()),
        oper(m, e, bd, p.c.mem, p.c.stk.last(), x) matches Ok(r) && (szal(m, r.ty) matches Some((c, _)) && c > 0), path(m, e, bd, p, y, j) == Ok::<Pl, Er>(u), mir_ok(n3, st, b, v, p2), p2.c == p.c,
        here(v, n1, b.q, d, true, u) || here(v, n1, b.q, d, false, u), d.p == PK::Word(z), al_of(m, d.ty) matches Some(al) && parts(g, al),
    ensures val(n1, b.q, z) % g == 0,
{
    hide(path);
    hide(place);
    hide(get);
    assert(place(m, e, bd, p.c.mem, p.c.stk.last(), y) is Ok);
    let pl = place(m, e, bd, p.c.mem, p.c.stk.last(), y)->Ok_0;
    assert(get(m, e, p.c.mem, pl) is Ok && get(m, e, p.c.mem, pl)->Ok_0 == oper(m, e, bd, p.c.mem, p.c.stk.last(), x)->Ok_0);
    lemma_read_level(m, e, bd, p, y, j);
    lemma_got(m, e, p.c.mem, pl);
    lemma_mod_of(u.p.addr, al_of(m, d.ty)->Some_0, g as nat);
    assert(v.mem == p.c.mem && mem_rep(v.kn, v.mem, v.l, virt(cx_of(b, v), n3, b.q, st.log@))) by { reveal(mir_ok); crate::ef_store::lemma_st_facts(cx_of(b, v), n3, b.q, st, p2.c); }
    lemma_word_level(v, virt(cx_of(b, v), n3, b.q, st.log@), u.p, val(n1, b.q, z), g);
}

/// A read of bytes is one of a living object.
proof fn lemma_got(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    requires get(m, e, mem, pl) matches Ok(r) && (szal(m, r.ty) matches Some((c, _)) && c > 0),
    ensures id_of(pl.p) matches Some(id) && id < mem.objs.len() && mem.objs[id as int].live,
{
    hide(tnorm);
}

// ---- the checker ----

/// Where the last `*` is: the number of projections up to it.
pub fn last_star(y: &Place) -> (j: usize)
    ensures j <= y.projection@.len(), j > 0 ==> y.projection@[j - 1] is Deref && flat(y.projection@, j as nat, y.projection@.len()),
{
    let mut j = y.projection.len();
    while j > 0
        invariant j <= y.projection@.len(), flat(y.projection@, j as nat, y.projection@.len()),
        decreases j,
    {
        if let ProjectionElem::Deref = &y.projection[j - 1] { return j; }
        j -= 1;
    }
    0
}

/// The part of the alignment that is looked at.
fn part_of(c: &Dump, d: &SPl) -> (r: Option<u64>)
    requires cx_ok(*c),
    ensures r matches Some(g) ==> al_of(*c.m, d.ty) matches Some(al) && parts(g, al),
{
    let al = x_al_of(c, d.ty)?;
    if al == 0 { None } else if al % 8 == 0 { Some(8) } else if al % 4 == 0 { Some(4) } else { None }
}

/// The pointer that the last `*` of `y` follows, if a read of `n` bytes at `y` could be widened: the facts on the way, its place, and the alignment.
pub fn star_x(a: &mut Arena, c: &Dump, rd: &Vec<bool>, bd: &Body, fs: &Vec<Fact>, st: &SSt, y: &Place, j: usize) -> (r: Option<(Vec<Fact>, SPl, bool, usize, u64)>)
    requires old(a).wf(), cx_ok(*c), rd_ok(*c.m, rd@), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), j <= y.projection@.len(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, d, k, z, g)) ==> j > 0 && facts_in(final(a).ns@, f1@) && d.p == PK::Word(z) && z < final(a).ns@.len() && (al_of(*c.m, d.ty) matches Some(al) && parts(g, al))
            && forall|w: Side| w.m == *c.m ==> #[trigger] path_goes(w, *bd, *y, j as nat, old(a).ns@, fs@, *st, final(a).ns@, f1@, d, k),
{
    proof { lemma_ext_refl(*a); }
    if j == 0 { return None; }
    let (f1, d, k) = path_x(a, c, rd, bd, fs, st, y, j)?;
    let g = part_of(c, &d)?;
    match d.p { PK::Word(z) => Some((f1, d, k, z, g)), _ => None }
}

/// The fact that `z` is aligned to `g`.
pub fn level_x(a: &mut Arena, f3: Vec<Fact>, z: usize, g: u64, Ghost(x): Ghost<Operand>, Ghost(y): Ghost<Place>, Ghost(j): Ghost<nat>, Ghost(bd): Ghost<Body>, Ghost(st): Ghost<SSt>, Ghost(m): Ghost<MirCrate>, Ghost(n0): Ghost<Seq<Node>>, Ghost(f0): Ghost<Seq<Fact>>,
    Ghost(a1): Ghost<Arena>, Ghost(f1): Ghost<Seq<Fact>>, Ghost(d): Ghost<SPl>, Ghost(k): Ghost<bool>, sv: &SV) -> (r: Vec<Fact>)
    requires
        old(a).wf(), ext(a1, *old(a)), z < a1.ns@.len(), facts_in(old(a).ns@, f3@), st_in(old(a).ns@, st), cks_in(old(a).ns@, sv.cs@), x == Operand::Copy(y) || x == Operand::Move(y),
        0 < j <= y.projection@.len(), y.projection@[j - 1] is Deref, flat(y.projection@, j, y.projection@.len()), d.p == PK::Word(z), al_of(m, d.ty) matches Some(al) && parts(g, al), szal(m, sv.ty) matches Some((c, _)) && c > 0,
        forall|w: Side| w.m == m ==> #[trigger] path_goes(w, bd, y, j, n0, f0, st, a1.ns@, f1, d, k), forall|w: Side| w.m == m ==> #[trigger] oper_goes(w, bd, x, a1.ns@, f1, st, old(a).ns@, f3@, *sv),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), forall|w: Side| w.m == m ==> #[trigger] oper_goes(w, bd, x, n0, f0, st, final(a).ns@, r@, *sv),
{
    let ghost a3 = *a;
    let c = konst(a, g - 1);
    let ghost a4 = *a;
    let t = bin(a, Op::And, z, c, 8);
    let mut r = f3;
    r.push(Fact { t, v: 0 });
    proof {
        lemma_ext_trans(a3, a4, *a);
        lemma_facts_ext(a3, *a, f3@);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == op_val(Op::And, val(a1.ns@, q, z), (g - 1) as u64) by { lemma_ext_trans(a1, a3, a4); lemma_ext_val(a1, a4, q, z); assert(val(a4.ns@, q, c) == (g - 1) as u64); }
        assert forall|w: Side| w.m == m implies #[trigger] oper_goes(w, bd, x, n0, f0, st, a.ns@, r@, *sv) by {
            assert(path_goes(w, bd, y, j, n0, f0, st, a1.ns@, f1, d, k));
            assert(oper_goes(w, bd, x, a1.ns@, f1, st, a3.ns@, f3@, *sv));
            lemma_level_goes(w, bd, x, y, j, n0, f0, st, a1.ns@, f1, d, k, a3, f3@, *sv, *a, z, g, t);
        }
    }
    r
}

} // verus!
