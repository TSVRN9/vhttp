//! Places on terms (docs/x86/bytes.md §2): `ctmir::sem_eff_ev`'s projections, and what is read from a private object.
//!
//! Each function says: **if** MIR's step is defined, its result is the one returned here. So nothing that only MIR's checks need (bounds, variants, sized
//! types) is looked at; `None` is a refusal and says nothing.
#[cfg(verus_keep_ghost)]
use crate::ef_state::{obs_ok, pk_in, pl_in, pl_ok};
use crate::ef_state::{Ob, SPl};
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{bytes_rep, frozen, mem_rep, ptr_rep, seen};
use crate::eff_abi::{Known, Lie};
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::state::MState;
use crate::tv_term::*;
use ctmir::mir::{FieldsShape, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{load, shift, target, Pl, Prov, AB, PV};
use ctmir::sem_eff::Mem;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{elem_pl, fld_pl, round};
use ctmir::sem_eff_xe::x_is_union;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_elem, x_layout, x_off_at, x_unsz, x_var_offs, Cx};
use vstd::prelude::*;

verus! {

/// A private object is no larger than the address space (`sem_eff::room` at its birth).
pub open spec fn sized(v: Vw) -> bool {
    &&& forall|i: int| 0 <= i < v.ob.len() && (#[trigger] v.ob[i]) < v.mem.objs.len() ==> v.mem.objs[v.ob[i] as int].size <= u64::MAX
    &&& seats(v.kn, v.mem, v.l)
}

/// No object but a dead one that was no local is at address 0, in MIR or in the machine, or goes round the end of the machine's addresses.
#[verifier::opaque]
pub open spec fn seats(kn: Known, mem: Mem, l: Lie) -> bool {
    &&& forall|k: int| 0 <= k < mem.objs.len() && ((#[trigger] mem.objs[k]).live || mem.objs[k].kind is Stack) ==> mem.objs[k].addr > 0
    &&& forall|k: nat| #[trigger] seen(mem, l, k) ==> 0 < (l.at)(k)->Some_0 && (l.at)(k)->Some_0 + mem.objs[k as int].size <= u64::MAX
    &&& forall|k: nat, a: nat| #[trigger] kn.copy.contains((k, a)) ==> k < mem.objs.len() && 0 < a && a + mem.objs[k as int].size <= u64::MAX
}

/// The private objects of an activation are locals, dead or alive.
#[verifier::opaque]
pub open spec fn owned(v: Vw) -> bool { forall|i: int| 0 <= i < v.ob.len() ==> (#[trigger] v.ob[i]) < v.mem.objs.len() && v.mem.objs[v.ob[i] as int].kind is Stack }

pub proof fn lemma_owned(v: Vw, v2: Vw)
    requires
        owned(v),
        forall|i: int| 0 <= i < v2.ob.len() ==> (#[trigger] v2.ob[i]) < v2.mem.objs.len()
            && (v2.mem.objs[v2.ob[i] as int].kind is Stack || v.ob.contains(v2.ob[i]) && v.mem.objs.len() <= v2.mem.objs.len() && v2.mem.objs[v2.ob[i] as int].kind == v.mem.objs[v2.ob[i] as int].kind),
    ensures owned(v2),
{
    reveal(owned);
}

/// After writes.
pub proof fn lemma_owned_same(v: Vw, m2: Mem)
    requires owned(v), m2.objs.len() == v.mem.objs.len(), forall|k: int| 0 <= k < m2.objs.len() ==> (#[trigger] m2.objs[k]).kind == v.mem.objs[k].kind,
    ensures owned(Vw { mem: m2, ..v }),
{
    reveal(owned);
}

pub proof fn lemma_owned_in(v: Vw, i: int)
    requires owned(v), 0 <= i < v.ob.len(),
    ensures v.ob[i] < v.mem.objs.len(), v.mem.objs[v.ob[i] as int].kind is Stack,
{
    reveal(owned);
}

/// The memory relation says so, but for MIR's addresses.
pub proof fn lemma_seats(kn: Known, mem: Mem, l: Lie, s: MState)
    requires mem_rep(kn, mem, l, s), forall|k: int| 0 <= k < mem.objs.len() && ((#[trigger] mem.objs[k]).live || mem.objs[k].kind is Stack) ==> mem.objs[k].addr > 0,
    ensures seats(kn, mem, l),
{
    hide(bytes_rep);
    reveal(seats);
}

/// The objects of `mem` are where they were, dead perhaps; the new ones are not seen.
pub open spec fn grown(mem: Mem, mem2: Mem, l: Lie) -> bool {
    &&& mem.objs.len() <= mem2.objs.len()
    &&& forall|k: int| 0 <= k < mem.objs.len() ==> (#[trigger] mem2.objs[k]).addr == mem.objs[k].addr && mem2.objs[k].size == mem.objs[k].size && mem2.objs[k].kind == mem.objs[k].kind && (mem2.objs[k].live ==> mem.objs[k].live)
    &&& forall|k: int| mem.objs.len() <= k < mem2.objs.len() ==> (#[trigger] mem2.objs[k]).addr > 0 && (l.at)(k as nat) is None
}

pub proof fn lemma_seats_grown(kn: Known, mem: Mem, mem2: Mem, l: Lie)
    requires seats(kn, mem, l), grown(mem, mem2, l),
    ensures seats(kn, mem2, l),
{
    reveal(seats);
    assert forall|k: nat| #[trigger] seen(mem2, l, k) implies 0 < (l.at)(k)->Some_0 && (l.at)(k)->Some_0 + mem2.objs[k as int].size <= u64::MAX by { assert(k < mem.objs.len()); assert(seen(mem, l, k)); }
}

/// `shift` of a pointer that the machine has as a word.
proof fn lemma_shift_word(v: Vw, p: PV, d: int, x: u64, y: u64)
    requires seats(v.kn, v.mem, v.l), ptr_rep(v.kn, v.mem, v.l, p, x as nat), shift(v.mem, p, d) is Ok, y == wrap(x + wrap(d)),
    ensures ptr_rep(v.kn, v.mem, v.l, shift(v.mem, p, d)->Ok_0, y as nat),
{
    hide(wrap);
    reveal(seats);
    assert(y == wrap(x + d)) by { lemma_wrap_id(x); lemma_wraps(x as int, d); }
    if d == 0 { lemma_wrap_id(x); } else {
        let id = p.prov->Some_0->id;
        let o = v.mem.objs[id as int];
        let to = |a: nat| a + p.addr - o.addr;
        assert forall|a: nat| x == wrap(#[trigger] to(a)) implies y == wrap(to(a) + d) by { lemma_wraps(to(a), d); }
        let p2 = shift(v.mem, p, d)->Ok_0;
        assert(target(v.mem, p, 0) is Some && p2.addr == p.addr + d && p2.prov == p.prov);
        if frozen(v.mem, id) {
            let a = choose|a: nat| #[trigger] v.kn.copy.contains((id, a)) && x == wrap(a + p.addr - o.addr);
            assert(x == wrap(to(a)));
            assert(to(a) + d == a + p2.addr - o.addr);
            assert(v.kn.copy.contains((id, a)));
            lemma_wrap_id((to(a) + d) as u64);
        } else {
            let a = (v.l.at)(id)->Some_0;
            assert(x == wrap(to(a)));
            assert(to(a) + d == a + p2.addr - o.addr);
            assert(seen(v.mem, v.l, id));
            lemma_wrap_id((to(a) + d) as u64);
        }
    }
}

/// A pointer that `shift` moves up is no lower in the machine: no object goes round the end of the addresses.
pub proof fn lemma_shift_up(v: Vw, p: PV, d: int, x: u64, y: u64)
    requires seats(v.kn, v.mem, v.l), ptr_rep(v.kn, v.mem, v.l, p, x as nat), shift(v.mem, p, d) is Ok, y == wrap(x + wrap(d)), d >= 0,
    ensures y >= x,
{
    hide(wrap);
    reveal(seats);
    assert(y == wrap(x + d)) by { lemma_wrap_id(x); lemma_wraps(x as int, d); }
    if d == 0 { lemma_wrap_id(x); } else {
        let id = p.prov->Some_0->id;
        let o = v.mem.objs[id as int];
        assert(target(v.mem, p, 0) is Some);
        let a: nat = if frozen(v.mem, id) { choose|a: nat| #[trigger] v.kn.copy.contains((id, a)) && x == wrap(a + p.addr - o.addr) } else { (v.l.at)(id)->Some_0 };
        if !frozen(v.mem, id) { assert(seen(v.mem, v.l, id)); }
        assert(a + o.size <= u64::MAX);
        lemma_wrap_id((a + p.addr - o.addr) as u64);
        assert(x == a + p.addr - o.addr);
        lemma_wrap_id((x + d) as u64);
    }
}

/// `shift` on both kinds of pointer, `w` being the displacement as a machine word.
proof fn lemma_shift(v: Vw, ns0: Seq<Node>, ns: Seq<Node>, q: Rho, k: PK, r: PK, p: PV, d: int, w: u64)
    requires
        pk_ok(v, ns0, q, k, p), sized(v), shift(v.mem, p, d) is Ok, w == wrap(d),
        match (k, r) {
            (PK::Word(t), PK::Word(u)) => val(ns, q, u) == wrap(val(ns0, q, t) + w),
            (PK::Own { ob, off }, PK::Own { ob: o2, off: u }) => o2 == ob && val(ns, q, u) == wrap(val(ns0, q, off) + w),
            _ => false,
        },
    ensures pk_ok(v, ns, q, r, shift(v.mem, p, d)->Ok_0),
{
    hide(val);
    match k {
        PK::Word(t) => { lemma_shift_word(v, p, d, val(ns0, q, t), val(ns, q, r->Word_0)); },
        PK::Own { ob, off } => {
            if d != 0 { assert(val(ns0, q, off) + d <= v.mem.objs[v.ob[ob as int] as int].size); }
            assert(0 <= val(ns0, q, off) + d <= u64::MAX);
        },
    }
}

pub proof fn lemma_wrap_id(x: u64)
    ensures wrap(x as int) == x,
{
}

pub proof fn lemma_wraps(a: int, d: int)
    ensures wrap(wrap(a) + wrap(d)) == wrap(a + d),
{
    vstd::arithmetic::div_mod::lemma_add_mod_noop(a, d, 0x1_0000_0000_0000_0000);
}

/// `k` moved by `w` bytes.
pub fn moved(a: &mut Arena, k: PK, w: usize) -> (r: PK)
    requires old(a).wf(), pk_in(old(a).ns@, k), old(a).has(w),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), pk_in(final(a).ns@, r),
        forall|v: Vw, q: Rho, p: PV, d: int| #[trigger] pk_ok(v, old(a).ns@, q, k, p) && sized(v) && (#[trigger] shift(v.mem, p, d)) is Ok && val(old(a).ns@, q, w) == wrap(d)
            ==> pk_ok(v, final(a).ns@, q, r, shift(v.mem, p, d)->Ok_0),
{
    let ghost a0 = *a;
    let r = match k {
        PK::Word(t) => PK::Word(bin(a, Op::Add, t, w, 8)),
        PK::Own { ob, off } => PK::Own { ob, off: bin(a, Op::Add, off, w, 8) },
    };
    proof {
        lemma_ext(a0, *a);
        assert forall|v: Vw, q: Rho, p: PV, d: int| #[trigger] pk_ok(v, a0.ns@, q, k, p) && sized(v) && (#[trigger] shift(v.mem, p, d)) is Ok && val(a0.ns@, q, w) == wrap(d)
            implies pk_ok(v, a.ns@, q, r, shift(v.mem, p, d)->Ok_0) by { lemma_shift(v, a0.ns@, a.ns@, q, k, r, p, d, val(a0.ns@, q, w)); }
    }
    r
}

/// Field `i`, of type `ft`: `sem_eff_ev::fld_pl`. Refused: a field of unsized type.
pub fn field(a: &mut Arena, c: &Cx, pl: SPl, i: usize, ft: Ty) -> (r: Option<SPl>)
    requires old(a).wf(), cx_ok(*c), pl_in(old(a).ns@, pl),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(s) ==> pl_in(final(a).ns@, s) && forall|v: Vw, q: Rho, p: Pl|
            #[trigger] pl_ok(v, old(a).ns@, q, pl, p) && sized(v) ==> (fld_pl(*c.m, v.mem, p, i as nat, ft) matches Ok(p2) ==> pl_ok(v, final(a).ns@, q, s, p2)),
{
    let l = x_layout(c, pl.ty)?;
    let o = match pl.var {
        Some(k) => x_off_at(x_var_offs(l, k)?, i)?,
        None => match &l.fields {
            FieldsShape::Union(_) => 0,
            FieldsShape::Arbitrary { .. } => x_off_at(x_var_offs(l, 0)?, i)?,
            _ => return None,
        },
    };
    if x_unsz(x_layout(c, ft)?) { return None; }
    let ghost a0 = *a;
    let w = konst(a, o as u64);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let k = moved(a, pl.p, w);
    let s = SPl { p: k, meta: None, ty: ft, var: None };
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|v: Vw, q: Rho, p: Pl| #[trigger] pl_ok(v, a0.ns@, q, pl, p) && sized(v) implies
            (fld_pl(*c.m, v.mem, p, i as nat, ft) matches Ok(p2) ==> pl_ok(v, a.ns@, q, s, p2)) by {
            if fld_pl(*c.m, v.mem, p, i as nat, ft) is Ok {
                let b = match p.var { Some(k) => ctmir::sem_eff_ty::guard(v.mem, p.p, p.ty, k), None => p.p };
                assert(pk_ok(v, a1.ns@, q, pl.p, b));
                assert(round(o as nat, 1) == o);
                vstd::arithmetic::div_mod::lemma_small_mod(o as nat, 0x1_0000_0000_0000_0000);
                assert(shift(v.mem, b, (o as nat) as int) is Ok);
            }
        }
    }
    Some(s)
}

/// Element `i` (a term): `sem_eff_ev::elem_pl`.
pub fn element(a: &mut Arena, c: &Cx, pl: SPl, i: usize) -> (r: Option<SPl>)
    requires old(a).wf(), cx_ok(*c), pl_in(old(a).ns@, pl), old(a).has(i),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(s) ==> pl_in(final(a).ns@, s) && forall|v: Vw, q: Rho, p: Pl|
            #[trigger] pl_ok(v, old(a).ns@, q, pl, p) && sized(v) ==> (elem_pl(*c.m, v.mem, p, val(old(a).ns@, q, i) as nat) matches Ok(p2) ==> pl_ok(v, final(a).ns@, q, s, p2)),
{
    let (e, z) = x_elem(c, pl.ty)?;
    let ghost a0 = *a;
    let w = bin_c(a, Op::Mul, i, z as u64, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let k = moved(a, pl.p, w);
    let s = SPl { p: k, meta: None, ty: e, var: None };
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|v: Vw, q: Rho, p: Pl| #[trigger] pl_ok(v, a0.ns@, q, pl, p) && sized(v) implies
            (elem_pl(*c.m, v.mem, p, val(a0.ns@, q, i) as nat) matches Ok(p2) ==> pl_ok(v, a.ns@, q, s, p2)) by {
            let n = val(a0.ns@, q, i) as nat;
            if elem_pl(*c.m, v.mem, p, n) is Ok {
                assert(pk_ok(v, a1.ns@, q, pl.p, p.p));
                assert(n * z >= 0) by (nonlinear_arith);
                let d = (n * z) as nat;
                assert(shift(v.mem, p.p, d as int) is Ok);
            }
        }
    }
    Some(s)
}

/// `n` bytes at `off` (a term that must be a constant) of private object `ob`: `sem_eff::load`.
pub fn load_own(a: &mut Arena, obs: &Vec<Ob>, ob: usize, off: usize, n: usize) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), old(a).has(off), forall|i: int| 0 <= i < obs@.len() ==> cks_in(old(a).ns@, (#[trigger] obs@[i]).cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(x) ==> cks_in(final(a).ns@, x@) && forall|v: Vw, q: Rho, p: PV, al: nat|
            #[trigger] pk_ok(v, old(a).ns@, q, PK::Own { ob, off }, p) && obs_ok(v, old(a).ns@, q, obs@)
                ==> (#[trigger] load(false, v.mem, p, n as nat, al) matches Ok(bs) ==> cks_ok(v, final(a).ns@, q, x@, bs)),
        r is Some ==> ob < obs@.len() && obs@[ob as int].live && forall|q: Rho, g: Told, o: int| #[trigger] tells(old(a).ns@, q, obs@[ob as int].cs@, g, o)
            ==> tells(final(a).ns@, q, r->Some_0@, g, o + val(old(a).ns@, q, off)),
{
    hide(cks_ok);
    hide(tells);
    if ob >= obs.len() || !obs[ob].live { return None; }
    let c = as_const(a, off)?;
    let o = c as usize;
    if o as u64 != c { return None; }
    assert forall|q: Rho| #[trigger] val(a.ns@, q, off) == c by { reveal_with_fuel(val, 1); }
    let ghost a0 = *a;
    let cs = &obs[ob].cs;
    let (_, y) = match split(a, cs, 0, o) { Some(z) => z, None => return None };
    let ghost a1 = *a;
    let (x, _) = match split(a, &y, 0, n) { Some(z) => z, None => return None };
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert(cs@.skip(0) =~= cs@ && y@.skip(0) =~= y@);
        assert forall|q: Rho, g: Told, i: int| #[trigger] tells(a0.ns@, q, cs@, g, i) implies tells(a.ns@, q, x@, g, i + val(a0.ns@, q, off)) by {
            assert(tells(a1.ns@, q, y@, g, i + o));
        }
        assert forall|v: Vw, q: Rho, p: PV, al: nat| #[trigger] pk_ok(v, a0.ns@, q, PK::Own { ob, off }, p) && obs_ok(v, a0.ns@, q, obs@) implies
            (#[trigger] load(false, v.mem, p, n as nat, al) matches Ok(bs) ==> cks_ok(v, a.ns@, q, x@, bs)) by {
            if load(false, v.mem, p, n as nat, al) is Ok {
                let b = v.mem.objs[v.ob[ob as int] as int].bytes;
                assert(cks_ok(v, a0.ns@, q, cs@, b));
                assert(cks_ok(v, a1.ns@, q, y@, b.skip(o as int)));
                assert(val(a0.ns@, q, off) == o);
                assert(load(false, v.mem, p, n as nat, al)->Ok_0 =~= b.skip(o as int).take(n as int));
            }
        }
    }
    Some(x)
}

} // verus!
