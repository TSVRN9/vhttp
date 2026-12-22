//! **Two runs' rvalues** (`leak_ev` has the places and operands). An operation on public operands gives one result. On secret
//! ones only these are allowed: a copy, integer arithmetic to a secret result, an integer cast, a transmute, and a value or an
//! array built of parts. A divisor, a dividend and a shift's count are never secret: the CPU's time depends on them.
#[allow(unused_imports)]
use crate::leak_ev::*;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, bin_ok, const_usize, core_bin, in_range, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::lemma_enc;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, cast, ival, unop};
#[allow(unused_imports)]
use ctcore::syntax::{BinOp as COp, IntTy as CTy, UnOp as CUn};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ operators

/// A division or a shift: which of the operands must be public.
pub open spec fn is_div(op: BinOp) -> bool { op is Div || op is Rem }

pub open spec fn is_shift(op: BinOp) -> bool { op is Shl || op is ShlUnchecked || op is Shr || op is ShrUnchecked }

/// Operands of classes `l` and `r` may give a result of classes `k`: public ones, or a secret result of an operation
/// whose time no operand decides.
pub open spec fn bin_to(op: BinOp, l: Seq<Cb>, r: Seq<Cb>, k: Seq<Cb>) -> bool {
    pb(l) && pb(r) || alls(k) && !(op is Offset) && !is_div(op) && (is_shift(op) ==> pb(r))
}

/// An integer in two runs.
pub proof fn lemma_int_val(l: Seq<Cb>, x: Seq<AB>, y: Seq<AB>)
    requires
        lo(l, x, y),
    ensures
        int_val(x) is Ok <==> int_val(y) is Ok,
        int_val(x) is Err ==> int_val(x) == int_val(y),
        pb(l) ==> int_val(x) == int_val(y),
{
    lemma_lo_dec(l, x, y);
}

/// Two results of one length without provenance, in secret classes.
pub proof fn lemma_enc_s(k: Seq<Cb>, u: nat, v: nat, n: nat)
    requires
        alls(k),
        lo(k, enc(u, n, None), enc(u, n, None)),
    ensures
        lo(k, enc(u, n, None), enc(v, n, None)),
{
    lemma_enc(u, n, None);
    lemma_lo_enc(k, u, v, n);
}

pub proof fn lemma_rbin(m: MirCrate, lm: Lm, a: Mem, c: Mem, op: BinOp, x: EV, y: EV, x2: EV, y2: EV, dt: Ty, l: Seq<Cb>, r: Seq<Cb>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        x.ty == x2.ty && lo(l, x.bs, x2.bs),
        y.ty == y2.ty && lo(r, y.bs, y2.bs),
        bin_to(op, l, r, k),
        out_to(k, rbin(m, a, op, x, y, dt)),
    ensures
        rb(k, rbin(m, a, op, x, y, dt), rbin(m, c, op, x2, y2, dt)),
{
    if pb(l) && pb(r) {
        lemma_lo_pub(l, x.bs, x2.bs);
        lemma_lo_pub(r, y.bs, y2.bs);
        if op is Offset { lemma_bin_offset(m, lm, a, c, x, y); }
    } else {
        lemma_int_val(l, x.bs, x2.bs);
        lemma_int_val(r, y.bs, y2.bs);
        if let (Some(it), Some(rt), Ok(u), Ok(w), Ok(u2), Ok(w2)) = (cmp_prim(m, x.ty), cmp_prim(m, y.ty), int_val(x.bs), int_val(y.bs), int_val(x2.bs), int_val(y2.bs)) {
            if let Some(cop) = core_bin(op) {
                let rel = cop is Eq || cop is Lt || cop is Le || cop is Ne || cop is Ge || cop is Gt;
                let t = if rel { CTy::Bool } else { it };
                if rbin(m, a, op, x, y, dt) is Ok { lemma_enc_s(k, binop(cop, it, u, w) as nat, binop(cop, it, u2, w2) as nat, pbytes(t)); }
            } else if op is Cmp { lemma_enc_s(k, cmp_byte(ival(it, u), ival(it, w)) as nat, cmp_byte(ival(it, u2), ival(it, w2)) as nat, 1); }
        }
    }
}

pub proof fn lemma_bin_offset(m: MirCrate, lm: Lm, a: Mem, c: Mem, x: EV, y: EV)
    requires
        ml(lm, a, c),
    ensures
        bin_offset(m, a, x, y) == bin_offset(m, c, x, y),
{
    if let (Some(q), Some(it), Some(p), Ok(i)) = (pointee(m, x.ty), prim(m, y.ty), dec_pv(x.bs), int_val(y.bs)) {
        if let Some((z, _)) = szal(m, q) { lemma_shift(lm, a, c, p, ival(it, i) * z); }
    }
}

pub open spec fn un_to(op: UnOp, l: Seq<Cb>, k: Seq<Cb>) -> bool { pb(l) || alls(k) && !(op is PtrMetadata) }

pub proof fn lemma_runary(m: MirCrate, op: UnOp, x: EV, x2: EV, dt: Ty, l: Seq<Cb>, k: Seq<Cb>)
    requires
        x.ty == x2.ty && lo(l, x.bs, x2.bs),
        un_to(op, l, k),
        out_to(k, runary(m, op, x, dt)),
    ensures
        rb(k, runary(m, op, x, dt), runary(m, op, x2, dt)),
{
    lemma_int_val(l, x.bs, x2.bs);
    if pb(l) { lemma_lo_pub(l, x.bs, x2.bs); } else {
        if let (Some(it), Ok(u), Ok(u2)) = (prim(m, x.ty), int_val(x.bs), int_val(x2.bs)) {
            let o = if op is Not { CUn::Not } else { CUn::Neg };
            if runary(m, op, x, dt) is Ok { lemma_enc_s(k, unop(o, it, u) as nat, unop(o, it, u2) as nat, pbytes(it)); }
        }
    }
}

/// A cast: of public bytes, of an integer to a secret one, a transmute as a typed copy.
pub open spec fn cast_to(m: MirCrate, ck: CastKind, to: Ty, l: Seq<Cb>, k: Seq<Cb>) -> bool {
    match ck {
        CastKind::Transmute => nl(m, to, l, k, tfuel(m)),
        CastKind::Subtype => lle(l, k),
        CastKind::IntToInt => pb(l) || alls(k),
        _ => pb(l),
    }
}

pub proof fn lemma_rcast(m: MirCrate, e: EEnv, f: EEnv, ck: CastKind, x: EV, x2: EV, to: Ty, l: Seq<Cb>, k: Seq<Cb>)
    requires
        ee(e, f),
        x.ty == x2.ty && lo(l, x.bs, x2.bs),
        cast_to(m, ck, to, l, k),
        out_to(k, rcast(m, e, ck, x, to)),
    ensures
        rb(k, rcast(m, e, ck, x, to), rcast(m, f, ck, x2, to)),
{
    match ck {
        CastKind::Transmute => lemma_norm(m, to, l, k, x.bs, x2.bs, tfuel(m)),
        CastKind::Subtype => lemma_lo_le(l, k, x.bs, x2.bs),
        CastKind::IntToInt => {
            lemma_int_val(l, x.bs, x2.bs);
            if !pb(l) {
                if let (Some(g), Some(t), Ok(u), Ok(u2)) = (prim(m, x.ty), prim(m, to), int_val(x.bs), int_val(x2.bs)) {
                    lemma_enc_s(k, cast(g, t, u) as nat, cast(g, t, u2) as nat, pbytes(t));
                }
            }
        },
        _ => {
            lemma_lo_pub(l, x.bs, x2.bs);
            lemma_unsize(m, e, f, x.ty, to);
        },
    }
}

proof fn lemma_unsize(m: MirCrate, e: EEnv, f: EEnv, t: Ty, to: Ty)
    requires
        ee(e, f),
    ensures
        inner_ptr(m, t, tfuel(m)) matches Some(p) ==> (inner_ptr(m, to, tfuel(m)) matches Some(q) ==> unsize_meta(m, e, p, q) == unsize_meta(m, f, p, q)),
{
}

// ------------------------------------------------------------------ values made of parts

/// Part `i`, of classes `ks[i]`, goes to `k` from its offset on.
pub open spec fn parts_to(os: Seq<Option<nat>>, ks: Seq<Seq<Cb>>, k: Seq<Cb>) -> bool {
    os.len() == ks.len() && forall|i: int| 0 <= i < ks.len() ==> ((#[trigger] os[i]) matches Some(o) ==> (o + ks[i].len() <= k.len() ==> lle(ks[i], cpart(k, o, ks[i].len()))))
}

pub open spec fn offs(os: Seq<MachineSize>, n: nat) -> Seq<Option<nat>> { Seq::new(n, |i: int| off_at(os, i as nat)) }

/// Element `i` of an array at stride `z`.
pub open spec fn strides(z: nat, n: nat) -> Seq<Option<nat>> { Seq::new(n, |i: int| Some((i * z) as nat)) }

pub proof fn lemma_build(os: Seq<MachineSize>, ks: Seq<Seq<Cb>>, k: Seq<Cb>, us: Seq<EV>, vs: Seq<EV>, j: nat)
    requires
        vls(ks, us, vs),
        parts_to(offs(os, ks.len()), ks, k),
    ensures
        rb(k, build(os, us, k.len(), j), build(os, vs, k.len(), j)),
    decreases j,
{
    if j == 0 { lemma_lo_blank(k, k.len()); } else if j <= ks.len() {
        lemma_build(os, ks, k, us, vs, (j - 1) as nat);
        let (u, v, q) = (us[j - 1], vs[j - 1], ks[j - 1]);
        assert(us[j - 1].ty == vs[j - 1].ty);
        assert(offs(os, ks.len())[j - 1] == off_at(os, (j - 1) as nat));
        if let (Ok(x), Ok(y), Some(o)) = (build(os, us, k.len(), (j - 1) as nat), build(os, vs, k.len(), (j - 1) as nat), off_at(os, (j - 1) as nat)) {
            if o + q.len() <= k.len() {
                lemma_lo_le(q, cpart(k, o, q.len()), u.bs, v.bs);
                lemma_lo_over(k, x, y, o, q.len(), u.bs, v.bs);
            }
        }
    }
}

pub proof fn lemma_build_arr(z: nat, ks: Seq<Seq<Cb>>, k: Seq<Cb>, us: Seq<EV>, vs: Seq<EV>, j: nat)
    requires
        vls(ks, us, vs),
        parts_to(strides(z, ks.len()), ks, k),
    ensures
        rb(k, build_arr(z, us, k.len(), j), build_arr(z, vs, k.len(), j)),
    decreases j,
{
    if j == 0 { lemma_lo_blank(k, k.len()); } else if j <= ks.len() {
        lemma_build_arr(z, ks, k, us, vs, (j - 1) as nat);
        let (u, v, q) = (us[j - 1], vs[j - 1], ks[j - 1]);
        let o = ((j - 1) * z) as nat;
        assert(us[j - 1].ty == vs[j - 1].ty);
        assert(strides(z, ks.len())[j - 1] == Some(o));
        assert(o + z == j * z) by (nonlinear_arith) requires j > 0, o == ((j - 1) * z) as nat;
        if let (Ok(x), Ok(y)) = (build_arr(z, us, k.len(), (j - 1) as nat), build_arr(z, vs, k.len(), (j - 1) as nat)) {
            if q.len() == z && o + z <= k.len() {
                lemma_lo_le(q, cpart(k, o, z), u.bs, v.bs);
                lemma_lo_over(k, x, y, o, z, u.bs, v.bs);
            }
        }
    }
}

} // verus!
