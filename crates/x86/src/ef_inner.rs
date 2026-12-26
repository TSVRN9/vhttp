//! **What a move says of the numbers within the value** (docs/x86/calls.md §2.4a). A typed copy of a struct is undefined if a field is outside its type's range, just as a read of the field alone
//! is (`ef_range`). So the capacity of a `Vec` that is moved within a struct is at most `isize::MAX`, and an enum that keeps its variant in the numbers which that capacity cannot be tells its
//! variants apart.
use crate::ef_callee::SV;
use crate::ef_end::*;
use crate::ef_range::{among_x, Rg};
#[cfg(verus_keep_ghost)]
use crate::ef_range::{among, lemma_got_ty, lemma_oper_ext, rg_has};
use crate::ef_pow::lone;
#[cfg(verus_keep_ghost)]
use crate::ef_pow::lemma_pow_bit;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::under;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_term::*;
use ctmir::mir::{Body, MachineSize, Operand, Place, RigidTy, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{LayoutShape, MirCrate};
#[cfg(verus_keep_ghost)]
use ctmir::sem::{adt_row, layout, rigid, tfuel};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_fld_tys, x_layout, x_off_at, x_prim, x_rigid, x_row, x_szal, x_tag_at, x_tag_range, x_var_offs, Cx as Dump};
#[cfg(verus_keep_ghost)]
use ctmir::sem::offs_of;
use vstd::prelude::*;

verus! {

/// The `n` bytes at `o` of a value are a number of `g`.
#[derive(Clone, Copy)]
pub struct Inr { pub o: usize, pub n: usize, pub g: Rg }

pub open spec fn num_in(y: Seq<AB>, o: int, n: usize, g: Rg) -> bool { 0 <= o && o + n <= y.len() && (dec(part(y, o as nat, n as nat)) matches Some(x) && rg_has(g, x)) }

#[verifier::opaque]
pub open spec fn inner(m: MirCrate, t: Ty, e: Inr) -> bool { forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) matches Ok(y) ==> num_in(y, e.o as int, e.n, e.g) }

pub open spec fn inners(m: MirCrate, t: Ty, r: Seq<Inr>) -> bool { forall|i: int| 0 <= i < r.len() ==> inner(m, t, #[trigger] r[i]) }

/// Field `k` has none of the bytes from `lo` to `hi`.
pub open spec fn fld_off(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, k: int, lo: int, hi: int) -> bool {
    szal(m, ts[k]) matches Some((z, _)) && off_at(os, k as nat) matches Some(o) && (z == 0 || o + z <= lo || hi <= o)
}

/// No other field has them.
pub open spec fn flds_off(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, i: int, k: int, lo: int, hi: int) -> bool {
    forall|j: int| 0 <= j < k && j != i ==> #[trigger] fld_off(m, ts, os, j, lo, hi)
}

proof fn lemma_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, f: nat, i: int, n: nat, oi: nat, zi: nat, e: Inr)
    requires
        0 <= i < ts.len(), n <= ts.len(), off_at(os, i as nat) == Some(oi), szal(m, ts[i]) matches Some((z, _)) && z == zi, flds_off(m, ts, os, i, ts.len() as int, oi as int, (oi + zi) as int),
        norm_flds(m, ts, os, bs, f, n) is Ok, inner(m, ts[i], e), e.o + e.n <= zi,
    ensures norm_flds(m, ts, os, bs, f, n) matches Ok(y) && y.len() == bs.len() && (n > i ==> num_in(y, oi + e.o, e.n, e.g)),
    decreases n,
{
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_flds(m, ts, os, bs, f, i, k, oi, zi, e);
        let acc = norm_flds(m, ts, os, bs, f, k)->Ok_0;
        let (o, z) = (off_at(os, k)->Some_0, szal(m, ts[k as int])->Some_0.0);
        let x = norm(m, ts[k as int], part(bs, o, z), f)->Ok_0;
        ctmir::sem_eff_agree_n::lemma_norm_len(m, ts[k as int], part(bs, o, z), f);
        let y = over(acc, o, x);
        if k == i {
            assert(num_in(x, e.o as int, e.n, e.g)) by { reveal(inner); }
            assert(part(y, (oi + e.o) as nat, e.n as nat) =~= part(x, e.o as nat, e.n as nat));
        } else if k > i {
            assert(fld_off(m, ts, os, k as int, oi as int, (oi + zi) as int));
            assert(part(y, (oi + e.o) as nat, e.n as nat) =~= part(acc, (oi + e.o) as nat, e.n as nat));
        }
    }
}

/// The fields of a value that has one variant.
pub open spec fn flds_of(m: MirCrate, t: Ty, ts: Seq<Ty>, os: Seq<MachineSize>) -> bool {
    &&& prim(m, t) is None && fld_tys(m, t, 0) == Some(ts)
    &&& match rigid(m, t) {
        Some(RigidTy::Tuple(_)) => offs_of(layout(m, t)->Some_0.fields) == Some(os) && ts.len() == os.len(),
        Some(RigidTy::Adt(_, _)) => adt_row(m, t) matches Some(a) && a.variants@.len() == 1 && !(a.kind is Union) && (layout(m, t) matches Some(l) && l.variants is Single && var_offs(l, 0) == Some(os)),
        _ => false,
    }
}

proof fn lemma_in(m: MirCrate, t: Ty, ts: Seq<Ty>, os: Seq<MachineSize>, i: int, oi: usize, zi: usize, e: Inr, r: Inr)
    requires
        flds_of(m, t, ts, os), 0 <= i < ts.len(), off_at(os, i as nat) == Some(oi as nat), szal(m, ts[i]) matches Some((z, _)) && z == zi, flds_off(m, ts, os, i, ts.len() as int, oi as int, oi + zi),
        inner(m, ts[i], e), e.o + e.n <= zi, r.o == oi + e.o, r.n == e.n, r.g == e.g,
    ensures inner(m, t, r),
{
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok implies num_in(norm(m, t, bs, f)->Ok_0, r.o as int, r.n, r.g) by {
        if rigid(m, t)->Some_0 is Adt { assert(active(m, t, bs) is Ok); assert(active(m, t, bs)->Ok_0 == 0); }
        lemma_flds(m, ts, os, bs, (f - 1) as nat, i, ts.len(), oi as nat, zi as nat, e);
    }
    reveal(inner);
}

/// The tag of an enum is in its range, whatever comes beside it.
proof fn lemma_tag_in(m: MirCrate, t: Ty, l: LayoutShape, e: Inr)
    requires
        rigid(m, t) matches Some(RigidTy::Adt(_, _)), prim(m, t) is None, adt_row(m, t) matches Some(a) && !(a.kind is Union), layout(m, t) == Some(l), l.variants is Multiple,
        tag_at(l) matches Some((o, k, _)) && o == e.o && k == e.n, tag_range(l) == (e.g.lo as u128, e.g.hi as u128), e.g.lo <= e.g.hi, !e.g.pow,
    ensures inner(m, t, e),
{
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok implies num_in(norm(m, t, bs, f)->Ok_0, e.o as int, e.n, e.g) by {
        let y = norm(m, t, bs, f)->Ok_0;
        ctmir::sem_eff_agree_n::lemma_norm_len(m, t, bs, f);
        assert(active(m, t, y) is Ok);
    }
    reveal(inner);
}

fn tag_x(c: &Dump, t: Ty) -> (r: Option<Inr>)
    requires cx_ok(*c), rigid(*c.m, t) matches Some(RigidTy::Adt(_, _)), prim(*c.m, t) is None,
    ensures r matches Some(e) ==> inner(*c.m, t, e),
{
    let (a, l) = (x_row(c, t)?, x_layout(c, t)?);
    if matches!(a.kind, ctmir::mir::AdtKind::Union) || !matches!(l.variants, ctmir::mir::VariantsShape::Multiple { .. }) { return None; }
    let (o, k, _) = x_tag_at(l)?;
    let (lo, hi) = x_tag_range(l);
    if lo > hi || hi > u64::MAX as u128 { return None; }
    let e = Inr { o, n: k, g: Rg { lo: lo as u64, hi: hi as u64, pow: false, ptr: false } };
    proof { lemma_tag_in(*c.m, t, *l, e); }
    Some(e)
}

fn off_x(c: &Dump, ts: &Vec<Ty>, os: &Vec<MachineSize>, i: usize, lo: usize, hi: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> flds_off(*c.m, ts@, os@, i as int, ts@.len() as int, lo as int, hi as int),
{
    let mut k: usize = 0;
    while k < ts.len()
        invariant k <= ts@.len(), cx_ok(*c), flds_off(*c.m, ts@, os@, i as int, k as int, lo as int, hi as int),
        decreases ts@.len() - k,
    {
        if k != i {
            let (z, o) = match (x_szal(c, ts[k]), x_off_at(os, k)) { (Some((z, _)), Some(o)) => (z, o), _ => return false };
            if !(z == 0 || hi <= o || (o <= lo && z <= lo - o)) { return false; }
            assert(fld_off(*c.m, ts@, os@, k as int, lo as int, hi as int));
        }
        k += 1;
    }
    true
}

/// How many numbers of one value are told of.
const MOST: usize = 32;

/// The numbers within a value of type `t` of which the type tells something, looking at most `f` fields deep.
pub fn inner_x(c: &Dump, t: Ty, f: usize) -> (r: Vec<Inr>)
    requires cx_ok(*c),
    ensures inners(*c.m, t, r@),
    decreases f,
{
    let mut r: Vec<Inr> = Vec::new();
    if f == 0 { return r; }
    let n = match x_szal(c, t) { Some((n, _)) => n, None => return r };
    if n == 0 { return r; }
    if let Some(g) = among_x(c, t, f) {
        if g.ptr { return r; }
        let e = Inr { o: 0, n, g };
        proof {
            reveal(among);
            assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(*c.m, t, bs, f)) is Ok implies num_in(norm(*c.m, t, bs, f)->Ok_0, 0, n, g) by {
                ctmir::sem_eff_agree_n::lemma_norm_len(*c.m, t, bs, f);
                let y = norm(*c.m, t, bs, f)->Ok_0;
                assert(part(y, 0, n as nat) =~= y);
            }
            reveal(inner);
        }
        r.push(e);
        return r;
    }
    if x_prim(c, t).is_some() { return r; }
    let (ts, os) = match x_rigid(c, t) {
        Some(RigidTy::Tuple(_)) => {
            let l = match x_layout(c, t) { Some(l) => l, None => return r };
            match (x_fld_tys(c, t, 0), ctmir::sem_eff_xt::x_offs_of(&l.fields)) { (Some(ts), Some(os)) => if ts.len() == os.len() { (ts, os) } else { return r }, _ => return r }
        },
        Some(RigidTy::Adt(_, _)) => {
            if let Some(e) = tag_x(c, t) { r.push(e); return r; }
            let (a, l) = match (x_row(c, t), x_layout(c, t)) { (Some(a), Some(l)) => (a, l), _ => return r };
            if a.variants.len() != 1 || matches!(a.kind, ctmir::mir::AdtKind::Union) || !matches!(l.variants, ctmir::mir::VariantsShape::Single { .. }) { return r; }
            match (x_fld_tys(c, t, 0), x_var_offs(l, 0)) { (Some(ts), Some(os)) => (ts, os), _ => return r }
        },
        _ => return r,
    };
    assert(flds_of(*c.m, t, ts@, os@));
    let mut k: usize = 0;
    while k < ts.len()
        invariant k <= ts@.len(), cx_ok(*c), f > 0, inners(*c.m, t, r@), flds_of(*c.m, t, ts@, os@),
        decreases ts@.len() - k,
    {
        if let (Some((z, _)), Some(o)) = (x_szal(c, ts[k]), x_off_at(os, k)) {
            if z > 0 && z <= usize::MAX - o {
                let es = inner_x(c, ts[k], f - 1);
                if es.len() > 0 && off_x(c, ts, os, k, o, o + z) {
                    let mut i: usize = 0;
                    while i < es.len() && r.len() < MOST
                        invariant
                            i <= es@.len(), k < ts@.len(), inners(*c.m, t, r@), inners(*c.m, ts@[k as int], es@), flds_of(*c.m, t, ts@, os@), o + z <= usize::MAX, off_at(os@, k as nat) == Some(o as nat),
                            szal(*c.m, ts@[k as int]) matches Some((s, _)) && s == z, flds_off(*c.m, ts@, os@, k as int, ts@.len() as int, o as int, o + z),
                        decreases es@.len() - i,
                    {
                        let e = es[i];
                        if e.o <= z && e.n <= z - e.o {
                            let e2 = Inr { o: o + e.o, n: e.n, g: e.g };
                            proof { lemma_in(*c.m, t, ts@, os@, k as int, o, z, e, e2); }
                            r.push(e2);
                        }
                        i += 1;
                    }
                }
            }
        }
        k += 1;
    }
    r
}

// ---- the chunks ----

/// How many bytes the first `j` chunks have.
pub open spec fn upto(cs: Seq<Ck>, j: nat) -> nat
    decreases j,
{
    if j == 0 { 0 } else { upto(cs, (j - 1) as nat) + cs[j - 1].n as nat }
}

pub proof fn lemma_upto(cs: Seq<Ck>, j: nat)
    requires 0 < j <= cs.len(),
    ensures upto(cs, j) == cs[0].n + upto(cs.drop_first(), (j - 1) as nat),
    decreases j,
{
    if j > 1 { lemma_upto(cs, (j - 1) as nat); assert(cs[j - 1] == cs.drop_first()[j - 2]); } else { assert(upto(cs, 0) == 0 && upto(cs.drop_first(), 0) == 0); }
}

/// Chunk `j` alone.
proof fn lemma_nth(v: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Ck>, bs: Seq<AB>, j: nat)
    requires cks_ok(v, ns, q, cs, bs), j < cs.len(),
    ensures upto(cs, j) + cs[j as int].n <= bs.len(), ck_ok(v, ns, q, cs[j as int], part(bs, upto(cs, j), cs[j as int].n as nat)),
    decreases j,
{
    let n = cs[0].n as nat;
    if j == 0 { assert(part(bs, 0, n) =~= bs.take(n as int)); } else {
        lemma_nth(v, ns, q, cs.drop_first(), bs.skip(n as int), (j - 1) as nat);
        lemma_upto(cs, j);
        assert(cs[j as int] == cs.drop_first()[j - 1]);
        assert(part(bs, upto(cs, j), cs[j as int].n as nat) =~= part(bs.skip(n as int), upto(cs.drop_first(), (j - 1) as nat), cs[j as int].n as nat));
    }
}

// ---- the read ----

/// The bytes are those of a value of the type as a copy leaves it.
pub open spec fn copied(m: MirCrate, t: Ty, bs: Seq<AB>) -> bool { exists|x: Seq<AB>| #[trigger] norm(m, t, x, tfuel(m)) == Ok::<Seq<AB>, Er>(bs) }

/// Of such a value, with the chunks `cs`, the facts `f2` hold where `f1` do.
#[verifier::opaque]
pub open spec fn tells(m: MirCrate, t: Ty, cs: Seq<Ck>, n1: Seq<Node>, f1: Seq<Fact>, n2: Seq<Node>, f2: Seq<Fact>) -> bool {
    forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, n1, q, cs, bs) && copied(m, t, bs) && facts_ok(n1, q, f1) ==> facts_ok(n2, q, f2)
}

proof fn lemma_got_copied(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    ensures get(m, e, mem, pl) matches Ok(r) ==> r.ty == pl.ty && copied(m, pl.ty, r.bs),
{
    hide(gd_ok);
    hide(as_nums);
    hide(stripped);
    if let Ok(r) = get(m, e, mem, pl) {
        let (n, al) = szal(m, pl.ty)->Some_0;
        let bs = ctmir::sem_eff::load(e.strict, mem, pl.p, n, al)->Ok_0;
        assert(norm(m, pl.ty, bs, tfuel(m)) is Ok);
        if let Some(f) = e.num {
            let u = as_nums(bs, tnorm(m, pl.ty, bs)->Ok_0, f(mem, pl.p));
            if stripped(bs, tnorm(m, pl.ty, bs)->Ok_0) { assert(norm(m, pl.ty, u, tfuel(m)) is Ok); }
        }
    }
}

pub proof fn lemma_oper_copied(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, x: Operand, y: Place)
    requires x == Operand::Copy(y) || x == Operand::Move(y),
    ensures oper(m, e, bd, mem, fr, x) matches Ok(r) ==> copied(m, r.ty, r.bs),
{
    hide(get);
    hide(place);
    if let Ok(pl) = place(m, e, bd, mem, fr, y) { lemma_got_copied(m, e, mem, pl); }
}

proof fn lemma_tells_goes(w: Side, bd: Body, x: Operand, y: Place, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, a2: Arena, f1: Seq<Fact>, f2: Seq<Fact>, sv: SV)
    requires
        x == Operand::Copy(y) || x == Operand::Move(y), ext(a1, a2), st_in(a1.ns@, st), facts_in(a1.ns@, f1), cks_in(a1.ns@, sv.cs@), tells(w.m, sv.ty, sv.cs@, a1.ns@, f1, a2.ns@, f2),
        oper_goes(w, bd, x, n0, f0, st, a1.ns@, f1, sv),
    ensures oper_goes(w, bd, x, n0, f0, st, a2.ns@, f2, sv),
{
    hide(mir_ok);
    hide(oper);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a2.ns@, f2, st, sv, b, v, p, ch1, o) by {
        reveal(oper_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a1.ns@, f1, st, sv, b, v, p, ch1, o);
        if let Ok(r) = o {
            crate::ef_take::lemma_under_env(w, ch1);
            let e = choose|e: EEnv| #[trigger] under(w, e, ch1);
            assert(oper(w.m, e, bd, p.c.mem, p.c.stk.last(), x) == o);
            lemma_oper_copied(w.m, e, bd, p.c.mem, p.c.stk.last(), x, y);
            assert(cks_ok(v, a1.ns@, b.q, sv.cs@, r.bs));
            assert(facts_ok(a2.ns@, b.q, f2)) by { reveal(tells); }
            lemma_mir_ext(a1, a2, st, b, v, Pt { ch: ch1, ..p });
            lemma_cks_ext(a1, a2, v, b.q, sv.cs@, r.bs);
        }
        assert(oper_at(w, bd, x, a2.ns@, f2, st, sv, b, v, p, ch1, o));
    }
    reveal(oper_goes);
}

/// The facts, and that the term `t` is in the range.
fn say(a: &mut Arena, mut r: Vec<Fact>, t: usize, rg: Rg) -> (r2: Vec<Fact>)
    requires old(a).wf(), old(a).has(t), facts_in(old(a).ns@, r@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r2@),
        forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, r@) && rg_has(rg, val(old(a).ns@, q, t) as nat) ==> facts_ok(final(a).ns@, q, r2@),
{
    let ghost (a2, f0) = (*a, r@);
    proof { lemma_ext_refl(a2); }
    let Rg { lo, hi, pow, ptr: _ } = rg;
    if hi < u64::MAX {
        let z = bin_c(a, Op::Lt, t, hi + 1, 8);
        r.push(Fact { t: z, v: 1 });
    }
    let ghost (a3, g3) = (*a, r@);
    if lo > 0 {
        let z = if lo == 1 { bin_c(a, Op::Eq, t, 0, 8) } else { bin_c(a, Op::Lt, t, lo, 8) };
        r.push(Fact { t: z, v: 0 });
    } else { proof { lemma_ext_refl(a3); } }
    let ghost (a4, g4) = (*a, r@);
    if pow {
        let z = lone(a, t);
        r.push(Fact { t: z, v: 0 });
    } else { proof { lemma_ext_refl(a4); } }
    proof {
        lemma_ext_trans(a2, a3, a4);
        lemma_ext_trans(a2, a4, *a);
        lemma_ext_trans(a3, a4, *a);
        lemma_facts_ext(a2, *a, f0);
        assert forall|q: Rho| #[trigger] facts_ok(a2.ns@, q, f0) && rg_has(rg, val(a2.ns@, q, t) as nat) implies facts_ok(a.ns@, q, r@) by {
            lemma_ext_val(a2, a3, q, t);
            lemma_ext_val(a2, a4, q, t);
            assert(facts_ok(a.ns@, q, f0));
            if hi < u64::MAX { lemma_ext_val(a3, *a, q, g3.last().t); }
            if lo > 0 { lemma_ext_val(a4, *a, q, g4.last().t); }
            if pow { lemma_pow_bit(val(a2.ns@, q, t)); }
            assert forall|i: int| 0 <= i < r@.len() implies val(a.ns@, q, (#[trigger] r@[i]).t) == r@[i].v by {
                if i < f0.len() { assert(r@[i] == f0[i]); } else if i < g3.len() { assert(r@[i] == g3.last()); } else if i < g4.len() { assert(r@[i] == g4.last()); } else { assert(r@[i] == r@.last()); }
            }
        }
    }
    r
}

/// The chunk that is the `n` bytes at `o`, where it is a term that is no constant.
fn chunk_at(cs: &Vec<Ck>, o: usize, n: usize) -> (r: Option<usize>)
    ensures r matches Some(j) ==> j < cs@.len() && upto(cs@, j as nat) == o && cs@[j as int].n == n && cs@[j as int].k is Int,
{
    let (mut j, mut at): (usize, usize) = (0, 0);
    while j < cs.len() && at <= o
        invariant j <= cs@.len(), at == upto(cs@, j as nat),
        decreases cs@.len() - j,
    {
        if at == o && cs[j].n == n && matches!(cs[j].k, CK::Int(_)) { return Some(j); }
        if cs[j].n > usize::MAX - at { return None; }
        at += cs[j].n;
        j += 1;
    }
    None
}

/// One number more.
fn one_x(a: &mut Arena, c: &Dump, fs: Vec<Fact>, sv: &SV, e: Inr) -> (r: Vec<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), cks_in(old(a).ns@, sv.cs@), inner(*c.m, sv.ty, e),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), tells(*c.m, sv.ty, sv.cs@, old(a).ns@, fs@, final(a).ns@, r@),
{
    let ghost a1 = *a;
    proof { lemma_ext_refl(a1); assert(tells(*c.m, sv.ty, sv.cs@, a1.ns@, fs@, a1.ns@, fs@)) by { reveal(tells); } }
    let j = match chunk_at(&sv.cs, e.o, e.n) { Some(j) => j, None => return fs };
    let ck = sv.cs[j];
    assert(ck_in(a1.ns@, sv.cs@[j as int]));
    if let CK::Int(t0) = ck.k { if let Node::Const(_) = a.ns[t0] { return fs; } }
    let mut one: Vec<Ck> = Vec::new();
    one.push(ck);
    assert(cks_in(a1.ns@, one@));
    let t = number(a, &one, e.n);
    let ghost a2 = *a;
    proof {
        lemma_facts_ext(a1, a2, fs@);
        assert(tells(*c.m, sv.ty, sv.cs@, a1.ns@, fs@, a2.ns@, fs@)) by { reveal(tells); }
    }
    let t = match t { Some(t) => t, None => return fs };
    let ghost f0 = fs@;
    let r = say(a, fs, t, e.g);
    proof {
        lemma_ext_trans(a1, a2, *a);
        assert(tells(*c.m, sv.ty, sv.cs@, a1.ns@, f0, a.ns@, r@)) by {
            assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a1.ns@, q, sv.cs@, bs) && copied(*c.m, sv.ty, bs) && facts_ok(a1.ns@, q, f0) implies facts_ok(a.ns@, q, r@) by {
                lemma_nth(v, a1.ns@, q, sv.cs@, bs, j as nat);
                let ps = part(bs, e.o as nat, e.n as nat);
                assert(cks_ok(v, a1.ns@, q, one@, ps)) by {
                    assert(ps.take(ck.n as int) =~= ps);
                    assert(cks_ok(v, a1.ns@, q, one@.drop_first(), ps.skip(ck.n as int)));
                }
                assert(num_in(bs, e.o as int, e.n, e.g)) by { reveal(inner); }
                assert(facts_ok(a2.ns@, q, f0));
            }
            reveal(tells);
        }
    }
    r
}

/// How many numbers of its size the range leaves out: what an enum around the value may keep its variant in.
fn spare(e: &Inr) -> u64 {
    let top = if e.n == 1 { 0xff } else if e.n == 2 { 0xffff } else if e.n == 4 { 0xffff_ffff } else { u64::MAX };
    if e.g.lo > e.g.hi || e.g.hi > top { 0 } else { top - (e.g.hi - e.g.lo) }
}

/// How deep `inner_x` looks.
const DEEP: usize = 12;

/// **What the read of `y` says of the numbers within the value.** Only of those that leave out most: it is there that an enum around the value keeps its variant, and a fact costs all that come
/// after it.
pub fn within_x(a: &mut Arena, c: &Dump, fs: Vec<Fact>, sv: &SV, Ghost(st): Ghost<SSt>, Ghost(bd): Ghost<Body>, Ghost(x): Ghost<Operand>, Ghost(y): Ghost<Place>, Ghost(n0): Ghost<Seq<Node>>, Ghost(f0): Ghost<Seq<Fact>>) -> (r: Vec<Fact>)
    requires old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), cks_in(old(a).ns@, sv.cs@), st_in(old(a).ns@, st), x == Operand::Copy(y) || x == Operand::Move(y),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@),
        forall|w: Side| w.m == *c.m && oper_goes(w, bd, x, n0, f0, st, old(a).ns@, fs@, *sv) ==> #[trigger] oper_goes(w, bd, x, n0, f0, st, final(a).ns@, r@, *sv),
{
    let ghost (a1, f1) = (*a, fs@);
    proof { lemma_ext_refl(a1); }
    if sv.cs.len() < 2 { return fs; }
    let es = inner_x(c, sv.ty, DEEP);
    let mut top: u64 = 0;
    let mut i: usize = 0;
    while i < es.len()
        decreases es@.len() - i,
    {
        let s = spare(&es[i]);
        if s > top { top = s; }
        i += 1;
    }
    if top == 0 { return fs; }
    let mut r = fs;
    let mut i: usize = 0;
    proof { assert(tells(*c.m, sv.ty, sv.cs@, a1.ns@, f1, a1.ns@, f1)) by { reveal(tells); } }
    while i < es.len()
        invariant
            i <= es@.len(), a.wf(), ext(a1, *a), facts_in(a.ns@, r@), cks_in(a1.ns@, sv.cs@), inners(*c.m, sv.ty, es@), tells(*c.m, sv.ty, sv.cs@, a1.ns@, f1, a.ns@, r@),
        decreases es@.len() - i,
    {
        if spare(&es[i]) == top {
            let ghost (a2, f2) = (*a, r@);
            proof { lemma_cks_ext(a1, a2, arbitrary(), arbitrary(), sv.cs@, arbitrary()); }
            r = one_x(a, c, r, sv, es[i]);
            proof {
                lemma_ext_trans(a1, a2, *a);
                assert(tells(*c.m, sv.ty, sv.cs@, a1.ns@, f1, a.ns@, r@)) by {
                    reveal(tells);
                    assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a1.ns@, q, sv.cs@, bs) && copied(*c.m, sv.ty, bs) && facts_ok(a1.ns@, q, f1) implies facts_ok(a.ns@, q, r@) by {
                        lemma_cks_ext(a1, a2, v, q, sv.cs@, bs);
                        assert(cks_ok(v, a2.ns@, q, sv.cs@, bs));
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|w: Side| w.m == *c.m && oper_goes(w, bd, x, n0, f0, st, a1.ns@, f1, *sv) implies #[trigger] oper_goes(w, bd, x, n0, f0, st, a.ns@, r@, *sv) by {
            lemma_tells_goes(w, bd, x, y, n0, f0, st, a1, *a, f1, r@, *sv);
        }
    }
    r
}

} // verus!
