//! Labels of one run: rvalues. What a run computes for an assignment has the cells `leak_ca::arval` says, and they meet
//! `leak_rval::rval_to`, the rule for two runs.
#[allow(unused_imports)]
use crate::leak_ca::*;
#[allow(unused_imports)]
use crate::leak_cm::*;
#[allow(unused_imports)]
use crate::leak_cp::*;
#[allow(unused_imports)]
use crate::leak_cr::*;
#[allow(unused_imports)]
use crate::leak_ct::*;
#[allow(unused_imports)]
use crate::leak_cv::*;
#[allow(unused_imports)]
use crate::leak_ev::*;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rv::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rval::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, bin_ok, const_usize, core_bin, find, in_range, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::ival;
#[allow(unused_imports)]
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

/// No provenance in initialised bytes.
pub open spec fn plain(bs: Seq<AB>) -> bool { forall|i: int| 0 <= i < bs.len() ==> ((#[trigger] bs[i]) is By ==> bs[i]->By_1 is None) }

pub open spec fn vokr(c: Cert, rm: Rm, mem: Mem, k: Cs, r: Result<Seq<AB>, Er>) -> bool { r matches Ok(x) ==> vok(c, rm, mem, k, x) }

// ------------------------------------------------------------------ operators

pub proof fn lemma_abin(c: Cert, rm: Rm, m: MirCrate, mem: Mem, op: BinOp, u: EV, v: EV, l: Cs, r: Cs, dt: Ty, n: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        abin(c, m, op, l, r, dt, n) is Some,
        vok(c, rm, mem, l, u.bs),
        pds_ok(c, l),
    ensures
        vokr(c, rm, mem, abin(c, m, op, l, r, dt, n)->Some_0, rbin(m, mem, op, u, v, dt)),
{
    let k = abin(c, m, op, l, r, dt, n)->Some_0;
    if let Ok(x) = rbin(m, mem, op, u, v, dt) {
        if op is Offset { lemma_aoffset(c, rm, m, mem, u, v, l, dt); } else {
            if op is Cmp { lemma_enc(cmp_byte(ival(cmp_prim(m, u.ty)->Some_0, int_val(u.bs)->Ok_0), ival(cmp_prim(m, v.ty)->Some_0, int_val(v.bs)->Ok_0)) as nat, 1, None); }
            else { lemma_enc(dec(x)->Some_0, n, None); lemma_int_plain(m, op, u, v, dt, mem); }
            lemma_num(c, rm, mem, n, nos(l) && nos(r), x);
        }
    }
}

proof fn lemma_int_plain(m: MirCrate, op: BinOp, u: EV, v: EV, dt: Ty, mem: Mem)
    requires
        !(op is Offset),
        !(op is Cmp),
    ensures
        rbin(m, mem, op, u, v, dt) matches Ok(x) ==> plain(x) && num_len(m, dt, x.len()),
{
    if let Ok(x) = rbin(m, mem, op, u, v, dt) {
        assert(core_bin(op) is Some);
        let it = prim(m, dt)->Some_0;
        assert(exists|w: u128| x == #[trigger] enc_int(it, w));
        let w = choose|w: u128| x == #[trigger] enc_int(it, w);
        lemma_enc(w as nat, pbytes(it), None);
    }
}

proof fn lemma_aoffset(c: Cert, rm: Rm, m: MirCrate, mem: Mem, u: EV, v: EV, l: Cs, dt: Ty)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        vok(c, rm, mem, l, u.bs),
        pds_ok(c, l),
        aptr(l) is Some,
        u.ty == dt,
        pointee(m, dt) matches Some(q) && szal(m, q) is Some,
    ensures
        ({
            let d = aptr(l)->Some_0;
            let z = szal(m, pointee(m, dt)->Some_0)->Some_0.0;
            vokr(c, rm, mem, if alnn(l) { fill(Cell::N, 8) } else { pw(pstep(reg_of(c, d.reg as nat), d, z, None)) }, bin_offset(m, mem, u, v))
        }),
{
    if let Ok(x) = bin_offset(m, mem, u, v) {
        let d = aptr(l)->Some_0;
        let z = szal(m, pointee(m, dt)->Some_0)->Some_0.0;
        let p = dec_pv(u.bs)->Some_0;
        let i = ival(prim(m, v.ty)->Some_0, int_val(v.bs)->Ok_0);
        assert(l[0] == l[0]);
        lemma_aptr(c, rm, mem, l, u.bs);
        let q = shift(mem, p, i * z)->Ok_0;
        if alnn(l) {
            if p.prov is Some { lemma_shared(u.bs, 0); assert(bok(rm, l[0], u.bs[0])); }
            lemma_enc(q.addr, 8, None);
            lemma_raw_num(c, rm, mem, fill(Cell::N, 8), x);
        } else {
            lemma_shift_step(c, rm, mem, d, p, z, i, None);
            lemma_pw(c, rm, mem, pstep(reg_of(c, d.reg as nat), d, z, None), q);
        }
    }
}

/// Numbers built into a struct.
proof fn lemma_build_plain(os: Seq<MachineSize>, vs: Seq<EV>, n: nat, j: nat)
    requires
        forall|i: int| 0 <= i < vs.len() ==> plain((#[trigger] vs[i]).bs),
    ensures
        build(os, vs, n, j) matches Ok(x) ==> plain(x) && x.len() == n,
    decreases j,
{
    if 0 < j <= vs.len() {
        lemma_build_plain(os, vs, n, (j - 1) as nat);
        if let (Ok(a), Some(o)) = (build(os, vs, n, (j - 1) as nat), off_at(os, (j - 1) as nat)) {
            let v = vs[j - 1].bs;
            assert(plain(v));
            assert forall|i: int| 0 <= i < n implies ((#[trigger] over(a, o, v)[i]) is By ==> over(a, o, v)[i]->By_1 is None) by {
                if o <= i < o + v.len() { assert(v[i - o] is By ==> v[i - o]->By_1 is None); } else { assert(a[i] is By ==> a[i]->By_1 is None); }
            }
        }
    }
}

pub proof fn lemma_achk(c: Cert, rm: Rm, m: MirCrate, mem: Mem, op: BinOp, u: EV, v: EV, dt: Ty, n: nat, p: bool)
    requires
        szal(m, dt) matches Some((k, _)) && k == n,
    ensures
        vokr(c, rm, mem, num(n, p), rchecked(m, op, u, v, dt)),
{
    if let Ok(x) = rchecked(m, op, u, v, dt) {
        let it = prim(m, u.ty)->Some_0;
        let (a, w) = (int_val(u.bs)->Ok_0, int_val(v.bs)->Ok_0);
        let (cop, exact) = match op {
            BinOp::Add => (ctcore::syntax::BinOp::Add, ival(it, a) + ival(it, w)),
            BinOp::Sub => (ctcore::syntax::BinOp::Sub, ival(it, a) - ival(it, w)),
            _ => (ctcore::syntax::BinOp::Mul, ival(it, a) * ival(it, w)),
        };
        let vs = seq![EV { ty: u.ty, bs: enc_int(it, ctcore::sem::binop(cop, it, a, w)) }, EV { ty: u.ty, bs: enc(if in_range(it, exact) { 0 } else { 1 }, 1, None) }];
        lemma_enc(ctcore::sem::binop(cop, it, a, w) as nat, pbytes(it), None);
        lemma_enc(if in_range(it, exact) { 0 } else { 1 }, 1, None);
        let os = offs_of(layout(m, dt)->Some_0.fields)->Some_0;
        assert(x == build(os, vs, n, 2)->Ok_0);
        lemma_build_plain(os, vs, n, 2);
        lemma_num(c, rm, mem, n, p, x);
    }
}

pub proof fn lemma_aun(c: Cert, rm: Rm, m: MirCrate, mem: Mem, op: UnOp, u: EV, l: Cs, dt: Ty, n: nat)
    requires
        aun(m, op, l, dt, n) is Some,
        vok(c, rm, mem, l, u.bs),
    ensures
        vokr(c, rm, mem, aun(m, op, l, dt, n)->Some_0, runary(m, op, u, dt)),
{
    if let Ok(x) = runary(m, op, u, dt) {
        if op is PtrMetadata {
            if l.len() == 16 {
                lemma_raw_part(c, rm, mem, l, u.bs, 8, 8);
                let k = csub(l, 8, 8);
                assert forall|i: int| 0 <= i < 8 implies #[trigger] whole(k, i) by { assert(isn(k[i]) || k[i] is W); }
            } else { lemma_raw_num(c, rm, mem, seq![], x); }
        } else {
            let it = prim(m, dt)->Some_0;
            assert(exists|w: u128| x == #[trigger] enc_int(it, w));
            let w = choose|w: u128| x == #[trigger] enc_int(it, w);
            lemma_enc(w as nat, pbytes(it), None);
            lemma_num(c, rm, mem, n, nos(l), x);
        }
    }
}

// ------------------------------------------------------------------ casts

/// A pointer word is whole.
proof fn lemma_aptr_wf(l: Cs)
    requires
        aptr(l) is Some,
    ensures
        wf(l),
        l.len() == 8,
        nos(l),
{
    if pubw(l) { assert forall|i: int| 0 <= i < 8 implies #[trigger] whole(l, i) by { assert(isn(l[i]) || l[i] is W); } } else {
        let d = l[0]->P_0;
        if d.reg == 0 { assert(pw(d)[0] is W); }
        assert(full(l, 0, d)) by { assert forall|j: int| 0 <= j < 8 implies #[trigger] l[0 + j] == Cell::P(d, j as u8) by { assert(pw(d)[j] == Cell::P(d, j as u8)); } }
        assert forall|i: int| 0 <= i < 8 implies #[trigger] whole(l, i) && !(l[i] is S) by { assert(pw(d)[i] == l[i]); assert(i - (i as u8) == 0); }
    }
}

pub proof fn lemma_unsize_w(rm: Rm, m: MirCrate, e: EEnv, p: Ty, q: Ty)
    requires
        glob_w(m, rm),
    ensures
        unsize_meta(m, e, p, q) matches Ok(d) ==> wptr(rm, d),
{
    if let Some(k) = vtable_for(m, p, q) { lemma_alloc_pv_w(rm, m, e, m.allocs@[k as int].id); }
}

pub proof fn lemma_acast(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, ck: CastKind, u: EV, l: Cs, to: Ty, n: nat)
    requires
        glob_w(m, rm),
        acast(m, ck, l, to, n) matches Some(k) && k.len() == n,
        szal(m, to) matches Some((z, _)) && z == n,
        vok(c, rm, mem, l, u.bs),
    ensures
        vokr(c, rm, mem, acast(m, ck, l, to, n)->Some_0, rcast(m, e, ck, u, to)),
{
    hide(unsize_meta); hide(inner_ptr); hide(reified); hide(norm); hide(tc); hide(nl); hide(aptr); hide(wf);
    let k = acast(m, ck, l, to, n)->Some_0;
    lemma_nos_pb(l);
    lemma_num_cls(n, nos(l));
    match ck {
        CastKind::IntToInt | CastKind::PointerExposeAddress => {
            if let Ok(x) = rcast(m, e, ck, u, to) {
                let it = prim(m, to)->Some_0;
                assert(exists|w: u128| x == #[trigger] enc_int(it, w));
                let w = choose|w: u128| x == #[trigger] enc_int(it, w);
                lemma_enc(w as nat, pbytes(it), None);
                lemma_num(c, rm, mem, n, nos(l), x);
            }
        },
        CastKind::PtrToPtr => if l.len() == 16 && n == 8 { lemma_raw_part(c, rm, mem, l, u.bs, 0, 8); lemma_aptr_wf(csub(l, 0, 8)); },
        CastKind::Transmute => lemma_tc(c, rm, mem, m, to, l, u.bs, tfuel(m)),
        CastKind::PointerCoercion(pc) => match pc {
            PointerCoercion::ReifyFnPointer(_) | PointerCoercion::ClosureFnPointer(_) => {
                if let Some(i) = reified(m, u.ty) { lemma_w_ptr(c, rm, mem, PV { addr: (e.func)(i), prov: Some(Prov::Fun(i)) }); }
            },
            PointerCoercion::Unsize => {
                lemma_aptr_wf(l);
                if let Ok(x) = rcast(m, e, ck, u, to) {
                    let (p, q) = (inner_ptr(m, u.ty, tfuel(m))->Some_0, inner_ptr(m, to, tfuel(m))->Some_0);
                    lemma_unsize_w(rm, m, e, p, q);
                    let d = unsize_meta(m, e, p, q)->Ok_0;
                    lemma_w_ptr(c, rm, mem, d);
                    lemma_vok_cat(c, rm, mem, l, fill(Cell::W, 8), u.bs, enc_pv(d));
                }
            },
            _ => { assert(lle(clss(l), clss(l))); },
        },
        _ => { assert(lle(clss(l), clss(l))); },
    }
}

/// The classes, whatever the run.
pub proof fn lemma_acast_to(c: Cert, m: MirCrate, ck: CastKind, l: Cs, to: Ty, n: nat)
    requires
        acast(m, ck, l, to, n) is Some,
        wf(l),
    ensures
        cast_to(m, ck, to, clss(l), clss(acast(m, ck, l, to, n)->Some_0)),
{
    hide(norm); hide(tc); hide(nl); hide(aptr); hide(wf);
    lemma_nos_pb(l);
    lemma_num_cls(n, nos(l));
    if ck is Transmute {
        let mem = Mem { objs: seq![], log: seq![], maps: seq![] };
        lemma_raw_blank(c, seq![], mem, l);
        lemma_tc(c, seq![], mem, m, to, l, blank(l.len()), tfuel(m));
    }
    if ck matches CastKind::PointerCoercion(PointerCoercion::Unsize) { lemma_aptr_wf(l); }
    assert(lle(clss(l), clss(l)));
}

// ------------------------------------------------------------------ aggregates

/// Parts laid down in order, whatever lays them: `leak_ca::abuild` for `build` and `build_arr`.
pub open spec fn lay(os: Seq<Option<nat>>, vs: Seq<EV>, n: nat, j: nat) -> Option<Seq<AB>>
    decreases j,
{
    if j == 0 { Some(blank(n)) } else if j > vs.len() || j > os.len() { None } else {
        match (lay(os, vs, n, (j - 1) as nat), os[j - 1]) {
            (Some(a), Some(o)) => if o + vs[j - 1].bs.len() <= n { Some(over(a, o, vs[j - 1].bs)) } else { None },
            _ => None,
        }
    }
}

pub proof fn lemma_lay_build(os: Seq<MachineSize>, vs: Seq<EV>, n: nat, j: nat)
    requires
        j <= vs.len(),
    ensures
        build(os, vs, n, j) matches Ok(x) ==> lay(offs(os, vs.len()), vs, n, j) == Some(x),
    decreases j,
{
    if j > 0 { lemma_lay_build(os, vs, n, (j - 1) as nat); assert(offs(os, vs.len())[j - 1] == off_at(os, (j - 1) as nat)); }
}

proof fn lemma_lay_arr(z: nat, vs: Seq<EV>, n: nat, j: nat)
    requires
        j <= vs.len(),
    ensures
        build_arr(z, vs, n, j) matches Ok(x) ==> lay(strides(z, vs.len()), vs, n, j) == Some(x),
    decreases j,
{
    if j > 0 {
        lemma_lay_arr(z, vs, n, (j - 1) as nat);
        assert(strides(z, vs.len())[j - 1] == Some(((j - 1) * z) as nat));
        assert((j - 1) * z + z == j * z) by (nonlinear_arith);
    }
}

pub proof fn lemma_abuild(c: Cert, rm: Rm, mem: Mem, os: Seq<Option<nat>>, ks: Seq<Cs>, vs: Seq<EV>, n: nat, j: nat)
    requires
        vsok(c, rm, mem, ks, vs),
        abuild(os, ks, n, j) is Some,
    ensures
        lay(os, vs, n, j) matches Some(x) ==> raw(c, rm, mem, abuild(os, ks, n, j)->Some_0, x),
        abuild(os, ks, n, j)->Some_0.len() == n,
    decreases j,
{
    lemma_raw_blank(c, rm, mem, fill(Cell::N, n));
    if j > 0 {
        lemma_abuild(c, rm, mem, os, ks, vs, n, (j - 1) as nat);
        assert(vok(c, rm, mem, ks[j - 1], vs[j - 1].bs));
        if let Some(a) = lay(os, vs, n, (j - 1) as nat) { lemma_put(c, rm, mem, abuild(os, ks, n, (j - 1) as nat)->Some_0, a, os[j - 1]->Some_0, ks[j - 1], vs[j - 1].bs); }
    }
}

/// Every part's cells are in the whole's.
proof fn lemma_abuild_up(os: Seq<Option<nat>>, ks: Seq<Cs>, n: nat, j: nat, i: int)
    requires
        abuild(os, ks, n, j) is Some,
        0 <= i < j,
    ensures
        abuild(os, ks, n, j)->Some_0.len() == n,
        j <= ks.len() && j <= os.len(),
        os[i] matches Some(o) && o + ks[i].len() <= n && jup(ks[i], csub(abuild(os, ks, n, j)->Some_0, o, ks[i].len())),
    decreases j,
{
    let a = abuild(os, ks, n, (j - 1) as nat)->Some_0;
    let b = abuild(os, ks, n, j)->Some_0;
    let (o, v) = (os[j - 1]->Some_0, ks[j - 1]);
    lemma_abuild_len(os, ks, n, (j - 1) as nat);
    if i == j - 1 {
        assert forall|q: int| 0 <= q < v.len() implies up1(#[trigger] v[q], csub(b, o, v.len())[q]) by { assert(b[o + q] == cjoin(a[o + q], v[q])); }
    } else {
        lemma_abuild_up(os, ks, n, (j - 1) as nat, i);
        let (p, u) = (os[i]->Some_0, ks[i]);
        assert forall|q: int| 0 <= q < u.len() implies up1(#[trigger] u[q], csub(b, p, u.len())[q]) by {
            assert(up1(u[q], csub(a, p, u.len())[q]));
            assert(csub(a, p, u.len())[q] == a[p + q]);
            assert(b[p + q] == cput(a, o, v)[p + q]);
        }
    }
}

proof fn lemma_abuild_nok(os: Seq<Option<nat>>, ks: Seq<Cs>, n: nat, j: nat)
    ensures
        abuild(os, ks, n, j) matches Some(a) ==> nok(a),
    decreases j,
{
    if j > 0 && abuild(os, ks, n, j) is Some {
        lemma_abuild_nok(os, ks, n, (j - 1) as nat);
        let a = abuild(os, ks, n, (j - 1) as nat)->Some_0;
        lemma_nok_join(a, cover(fill(Cell::N, a.len()), os[j - 1]->Some_0, ks[j - 1]));
    }
}

pub proof fn lemma_abuild_len(os: Seq<Option<nat>>, ks: Seq<Cs>, n: nat, j: nat)
    ensures
        abuild(os, ks, n, j) matches Some(a) ==> a.len() == n,
    decreases j,
{
    if j > 0 { lemma_abuild_len(os, ks, n, (j - 1) as nat); }
}

/// What `ragg` lays down before the tag.
proof fn lemma_ragg_lay(m: MirCrate, ak: AggregateKind, vs: Seq<EV>, dt: Ty)
    requires
        !(ak is RawPtr),
    ensures
        ragg(m, ak, vs, dt) matches Ok(x) ==> (szal(m, dt) matches Some((n, _)) && agg_at(m, ak, vs.len(), dt) matches Some(os) && lay(os, vs, n, vs.len()) matches Some(y)
            && (x == y || exists|o: nat, v: nat, z: nat| x == #[trigger] over(y, o, enc(v, z, None)))),
{
    if let Ok(x) = ragg(m, ak, vs, dt) {
        let n = szal(m, dt)->Some_0.0;
        let l = layout(m, dt)->Some_0;
        match ak {
            AggregateKind::Array(_) => lemma_lay_arr(elem(m, dt)->Some_0.1, vs, n, vs.len()),
            AggregateKind::Tuple | AggregateKind::Closure(_, _) => lemma_lay_build(offs_of(l.fields)->Some_0, vs, n, vs.len()),
            AggregateKind::Adt(_, k, _, _, act) => {
                if act is Some {
                    assert(strides(0, 1)[0] == Some(0nat));
                    reveal_with_fuel(lay, 2);
                } else {
                    let os = var_offs(l, k as nat)->Some_0;
                    lemma_lay_build(os, vs, n, vs.len());
                    let y = build(os, vs, n, vs.len())->Ok_0;
                    if let Ok(Some((o, z, v))) = tag_of(m, dt, k as nat) { assert(x == over(y, o, enc(v, z, None))); }
                }
            },
            _ => {},
        }
    }
}

pub proof fn lemma_aagg(c: Cert, rm: Rm, m: MirCrate, mem: Mem, ak: AggregateKind, ks: Seq<Cs>, vs: Seq<EV>, dt: Ty, n: nat)
    requires
        vsok(c, rm, mem, ks, vs),
        szal(m, dt) matches Some((z, _)) && z == n,
        aagg(m, ak, ks, dt, n) is Some,
    ensures
        vokr(c, rm, mem, aagg(m, ak, ks, dt, n)->Some_0, ragg(m, ak, vs, dt)),
{
    if ak is RawPtr {
        assert(vok(c, rm, mem, ks[0], vs[0].bs) && vok(c, rm, mem, ks[1], vs[1].bs));
        lemma_vok_cat(c, rm, mem, ks[0], ks[1], vs[0].bs, vs[1].bs);
    } else if let Ok(x) = ragg(m, ak, vs, dt) {
        lemma_ragg_lay(m, ak, vs, dt);
        let os = agg_at(m, ak, vs.len(), dt)->Some_0;
        let y = lay(os, vs, n, vs.len())->Some_0;
        let k = abuild(os, ks, n, ks.len())->Some_0;
        lemma_abuild(c, rm, mem, os, ks, vs, n, ks.len());
        if x != y {
            let (o, v, z) = choose|o: nat, v: nat, z: nat| x == #[trigger] over(y, o, enc(v, z, None));
            lemma_abuild_nok(agg_at(m, ak, ks.len(), dt)->Some_0, ks, n, ks.len());
            lemma_num_over(c, rm, mem, k, y, o, v, z);
        }
        lemma_mended(c, rm, mem, k, x);
    }
}

/// Parts laid out meet the rule for two runs.
pub proof fn lemma_abuild_parts(os: Seq<Option<nat>>, ks: Seq<Cs>, n: nat)
    requires
        abuild(os, ks, n, ks.len()) is Some,
        os.len() == ks.len(),
    ensures
        parts_to(os, clsss(ks), clss(mend(abuild(os, ks, n, ks.len())->Some_0))),
{
    let qs = clsss(ks);
    let a = abuild(os, ks, n, ks.len())->Some_0;
    let k = mend(a);
    lemma_abuild_len(os, ks, n, ks.len());
    assert forall|i: int| 0 <= i < qs.len() implies ((#[trigger] os[i]) matches Some(o) ==> (o + qs[i].len() <= n ==> lle(qs[i], cpart(clss(k), o, qs[i].len())))) by {
        lemma_abuild_up(os, ks, n, ks.len(), i);
        let (o, z) = (os[i]->Some_0, ks[i].len());
        lemma_jup_cls(ks[i], csub(a, o, z));
        lemma_mend(a);
        lemma_jup_cls(a, k);
        lemma_lle_part(clss(a), clss(k), o, z);
        lemma_part_cls(a, o, z);
        lemma_lle_trans(clss(ks[i]), clss(csub(a, o, z)), cpart(clss(k), o, z));
    }
}

pub proof fn lemma_aagg_to(m: MirCrate, ak: AggregateKind, ks: Seq<Cs>, dt: Ty, n: nat)
    requires
        aagg(m, ak, ks, dt, n) is Some,
    ensures
        agg_to(m, ak, clsss(ks), clss(aagg(m, ak, ks, dt, n)->Some_0), dt),
{
    let qs = clsss(ks);
    if ak is RawPtr {
        lemma_aptr_wf(ks[0]);
        lemma_nos_pb(ks[0]);
        assert forall|i: int| 0 <= i < 2 implies pb(#[trigger] qs[i]) by { }
    } else {
        let os = agg_at(m, ak, ks.len(), dt)->Some_0;
        lemma_abuild_parts(os, ks, n);
        lemma_abuild_len(os, ks, n, ks.len());
        lemma_mend(abuild(os, ks, n, ks.len())->Some_0);
    }
}

pub proof fn lemma_lle_trans(a: Seq<Cb>, b: Seq<Cb>, d: Seq<Cb>)
    requires
        lle(a, b),
        lle(b, d),
    ensures
        lle(a, d),
{
    assert forall|i: int| 0 <= i < a.len() implies cle(#[trigger] a[i], d[i]) by { assert(cle(a[i], b[i]) && cle(b[i], d[i])); }
}

// ------------------------------------------------------------------ repeats

pub proof fn lemma_arep(c: Cert, rm: Rm, m: MirCrate, mem: Mem, u: EV, l: Cs, x: TyConst, dt: Ty, n: nat)
    requires
        arep(l, n) is Some,
        vok(c, rm, mem, l, u.bs),
    ensures
        vokr(c, rm, mem, arep(l, n)->Some_0, match rrep(m, u, x, dt) { Ok(y) => if y.len() == n { Ok(y) } else { Err(Er::Unsup) }, Err(r) => Err(r) }),
        rep_to(clss(l), clss(arep(l, n)->Some_0)),
{
    let k = arep(l, n)->Some_0;
    if l.len() == 0 {
        if let Ok(y) = rrep(m, u, x, dt) { if y.len() == n { assert(y =~= u.bs); } }
    } else {
        let z = l.len() as int;
        assert forall|i: int| 0 <= i < n implies cle(clss(l)[i % z], #[trigger] clss(k)[i]) by { }
        if let Ok(y) = rrep(m, u, x, dt) { if y.len() == n {
            assert forall|i: int| 0 <= i < n implies bok(rm, #[trigger] k[i], y[i]) && whole(k, i) by {
                vstd::arithmetic::div_mod::lemma_mod_bound(i, z);
                let q = i % z;
                assert(bok(rm, l[q], u.bs[q]) && whole(l, q));
                if let Cell::P(d, j) = l[q] {
                    lemma_rep_block(i, j as int, z, n as int);
                    assert forall|h: int| 0 <= h < 8 implies #[trigger] k[i - j + h] == Cell::P(d, h as u8) by { lemma_rep_at(i, h - j, z); assert(l[q - j + h] == Cell::P(d, h as u8)); }
                }
            }
            assert forall|w: int| #[trigger] wok(c, rm, mem, k, y, w) by {
                if 0 <= w < n && k[w] is P && full(k, w, k[w]->P_0) {
                    let d = k[w]->P_0;
                    let q = w % z;
                    vstd::arithmetic::div_mod::lemma_mod_bound(w, z);
                    assert(k[w + 0] == Cell::P(d, 0));
                    assert(l[q] == Cell::P(d, 0));
                    assert(whole(l, q));
                    assert(full(l, q - 0, d));
                    assert(wok(c, rm, mem, l, u.bs, q));
                    assert forall|h: int| 0 <= h < 8 implies #[trigger] y.subrange(w, w + 8)[h] == u.bs.subrange(q, q + 8)[h] by { lemma_rep_at(w, h, z); }
                    assert(y.subrange(w, w + 8) =~= u.bs.subrange(q, q + 8));
                }
            }
        } }
    }
}

/// `h` further in the same block.
pub proof fn lemma_rep_at(i: int, h: int, z: int)
    requires
        z > 0,
        0 <= i % z + h < z,
    ensures
        (i + h) % z == i % z + h,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, z);
    assert(z * (i / z) == (i / z) * z) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i + h, z, i / z, i % z + h);
}

/// The block around `i` is inside.
pub proof fn lemma_rep_block(i: int, j: int, z: int, n: int)
    requires
        z > 0,
        0 <= i < n,
        n % z == 0,
        0 <= j < 8,
        0 <= i % z - j,
        i % z - j + 8 <= z,
    ensures
        0 <= i - j,
        i - j + 8 <= n,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, z);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, z);
    let (a, b) = (i / z, n / z);
    assert(a >= 0 && a < b) by (nonlinear_arith) requires i == z * a + i % z, n == z * b, 0 <= i < n, 0 <= i % z, i % z < z, z > 0;
    assert(z * a >= 0 && z * a + z <= z * b) by (nonlinear_arith) requires 0 <= a < b, z > 0;
}

// ------------------------------------------------------------------ places as values

pub proof fn lemma_apw(c: Cert, rm: Rm, mem: Mem, a: Ap, p: PV, meta: Option<PV>)
    requires
        ptok(c, rm, mem, a.d, p),
        meta is Some <==> a.wide,
        meta matches Some(q) ==> wptr(rm, q),
    ensures
        vok(c, rm, mem, apw(a), match meta { Some(d) => enc_pv(p) + enc_pv(d), None => enc_pv(p) }),
{
    lemma_pw(c, rm, mem, a.d, p);
    if let Some(q) = meta { lemma_w_ptr(c, rm, mem, q); lemma_vok_cat(c, rm, mem, pw(a.d), fill(Cell::W, 8), enc_pv(p), enc_pv(q)); }
}

pub proof fn lemma_aref(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, a: Ap, pl: Pl, sh: bool, dt: Ty)
    requires
        plok(c, rm, mem, pl, a),
    ensures
        vokr(c, rm, mem, apw(a), rref(m, e, mem, pl, sh, dt)),
        vokr(c, rm, mem, apw(a), raddr(m, pl, dt)),
{
    lemma_apw(c, rm, mem, a, pl.p, pl.meta);
    if let Some(Prov::Obj { id, since, gd }) = pl.p.prov {
        let p = PV { addr: pl.p.addr, prov: Some(Prov::Obj { id, since: Some(mem.log.len()), gd: seq![] }) };
        lemma_apw(c, rm, mem, a, p, pl.meta);
    }
}

pub proof fn lemma_atag(c: Cert, rm: Rm, m: MirCrate, mem: Mem, a: Ap, pl: Pl)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        plok(c, rm, mem, pl, a),
        atag(c, m, a.d, a.ty),
    ensures
        pl_tag(m, labs(c, rm, mem), mem, pl),
{
    if let Some((n, _)) = szal(m, pl.ty) { if n > 0 && target(mem, pl.p, n) is Some {
        lemma_at(c, rm, mem, a.d, pl.p, n);
        let l = cut(reg_of(c, a.d.reg as nat), pos(reg_of(c, a.d.reg as nat), target(mem, pl.p, n)->Some_0.1 as int), n);
        assert(tag_nos(m, a.ty, l));
        if let Some(y) = layout(m, a.ty) { if let Some((off, z, _)) = tag_at(y) { if off + z <= n { lemma_part_cls(l, off, z); lemma_nos_pb(csub(l, off, z)); } } }
    } }
}

// ------------------------------------------------------------------ all rvalues

/// What is known of a run at a statement.
pub open spec fn here(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, fr: EFr, ls: Seq<usize>) -> bool {
    regs_ok(c) && mok(c, rm, mem) && glob_w(m, rm) && !e.strict && locs_ok(c, rm, fr.locs, ls)
}

/// **An rvalue is as computed**: its bytes have cells `k`, and they meet the rule for two runs.
pub open spec fn rvok(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty, k: Cs) -> bool {
    &&& exists|ks: Seq<Seq<Cb>>| #[trigger] rval_to(m, e, labs(c, rm, mem), b, mem, fr, rv, dt, ks, clss(k))
    &&& vokr(c, rm, mem, k, rval(m, e, b, mem, fr, rv, dt))
}

proof fn lemma_rvok(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty, k: Cs, ks: Seq<Seq<Cb>>)
    requires
        szal(m, dt) matches Some((n, _)) && k.len() == n,
        rval_by(m, e, labs(c, rm, mem), b, mem, fr, rv, dt, ks, clss(k)),
        vokr(c, rm, mem, k, rval(m, e, b, mem, fr, rv, dt)),
    ensures
        rvok(c, rm, m, e, b, mem, fr, rv, dt, k),
{
    hide(rval); hide(rval_by);
    if let Ok(x) = rval(m, e, b, mem, fr, rv, dt) { lemma_vok_lo(c, rm, mem, k, x); }
    assert(rval_to(m, e, labs(c, rm, mem), b, mem, fr, rv, dt, ks, clss(k)));
}

/// The rvalues that compute.
proof fn lemma_arv_op(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, rv: Rvalue, dt: Ty)
    requires
        here(c, rm, m, e, mem, fr, ls),
        arval(c, m, b, ls, rv, dt) is Some,
        rv is Use || rv is BinaryOp || rv is CheckedBinaryOp || rv is UnaryOp || rv is Cast || rv is Repeat,
    ensures
        rvok(c, rm, m, e, b, mem, fr, rv, dt, arval(c, m, b, ls, rv, dt)->Some_0),
{
    hide(rval); hide(rvok); hide(oper); hide(oper_to); hide(aop); hide(vok); hide(wf); hide(pds_ok); hide(mok); hide(regs_ok); hide(locs_ok); hide(glob_w); hide(labs);
    hide(abin); hide(aun); hide(acast); hide(arep); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rrep); hide(cast_to); hide(rep_to); hide(norm); hide(szal);
    let k = arval(c, m, b, ls, rv, dt)->Some_0;
    let n = szal(m, dt)->Some_0.0;
    match rv {
        Rvalue::Use(x, j) => { lemma_arv_use(c, rm, m, e, b, mem, fr, ls, x, j, dt); },
        Rvalue::BinaryOp(op, x, y) => {
            let (l, r) = (aop(c, m, b, ls, x)->Some_0, aop(c, m, b, ls, y)->Some_0);
            lemma_aop(c, rm, m, e, b, mem, fr, ls, x);
            lemma_aop(c, rm, m, e, b, mem, fr, ls, y);
            lemma_open_bin(m, e, b, mem, fr, op, x, y, dt);
            if let (Ok(u), Ok(v)) = (oper(m, e, b, mem, fr, x), oper(m, e, b, mem, fr, y)) { lemma_abin(c, rm, m, mem, op, u, v, l, r, dt, n); }
            lemma_abin_to(c, m, op, l, r, dt, n);
            lemma_rvok(c, rm, m, e, b, mem, fr, rv, dt, k, seq![clss(l), clss(r)]);
        },
        Rvalue::CheckedBinaryOp(op, x, y) => {
            let (l, r) = (aop(c, m, b, ls, x)->Some_0, aop(c, m, b, ls, y)->Some_0);
            lemma_aop(c, rm, m, e, b, mem, fr, ls, x);
            lemma_aop(c, rm, m, e, b, mem, fr, ls, y);
            lemma_open_chk(m, e, b, mem, fr, op, x, y, dt);
            if let (Ok(u), Ok(v)) = (oper(m, e, b, mem, fr, x), oper(m, e, b, mem, fr, y)) { lemma_achk(c, rm, m, mem, op, u, v, dt, n, nos(l) && nos(r)); }
            lemma_nos_pb(l);
            lemma_nos_pb(r);
            lemma_num_cls(n, nos(l) && nos(r));
            lemma_rvok(c, rm, m, e, b, mem, fr, rv, dt, k, seq![clss(l), clss(r)]);
        },
        Rvalue::UnaryOp(op, x) => {
            let l = aop(c, m, b, ls, x)->Some_0;
            lemma_aop(c, rm, m, e, b, mem, fr, ls, x);
            lemma_open_un(m, e, b, mem, fr, op, x, dt);
            if let Ok(u) = oper(m, e, b, mem, fr, x) { lemma_aun(c, rm, m, mem, op, u, l, dt, n); }
            lemma_nos_pb(l);
            lemma_num_cls(n, nos(l));
            assert(un_to(op, clss(l), clss(k))) by { reveal(aun); }
            lemma_rvok(c, rm, m, e, b, mem, fr, rv, dt, k, seq![clss(l)]);
        },
        Rvalue::Cast(ck, x, to) => { lemma_arv_cast(c, rm, m, e, b, mem, fr, ls, ck, x, to, dt); },
        Rvalue::Repeat(x, q) => { lemma_arv_rep(c, rm, m, e, b, mem, fr, ls, x, q, dt); },
        _ => {},
    }
}

proof fn lemma_abin_to(c: Cert, m: MirCrate, op: BinOp, l: Cs, r: Cs, dt: Ty, n: nat)
    requires
        abin(c, m, op, l, r, dt, n) is Some,
    ensures
        bin_to(op, clss(l), clss(r), clss(abin(c, m, op, l, r, dt, n)->Some_0)),
{
    lemma_nos_pb(l);
    lemma_nos_pb(r);
    lemma_num_cls(n, nos(l) && nos(r));
    if op is Offset { lemma_aptr_wf(l); }
}

proof fn lemma_arv_use(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, x: Operand, j: crate::json::Json, dt: Ty)
    requires
        here(c, rm, m, e, mem, fr, ls),
        arval(c, m, b, ls, Rvalue::Use(x, j), dt) is Some,
    ensures
        rvok(c, rm, m, e, b, mem, fr, Rvalue::Use(x, j), dt, arval(c, m, b, ls, Rvalue::Use(x, j), dt)->Some_0),
{
    hide(rval); hide(rvok); hide(oper); hide(oper_to); hide(mok); hide(regs_ok); hide(locs_ok); hide(glob_w); hide(labs); hide(szal); hide(vok); hide(wf); hide(pds_ok);
    let k = arval(c, m, b, ls, Rvalue::Use(x, j), dt)->Some_0;
    lemma_aop(c, rm, m, e, b, mem, fr, ls, x);
    lemma_open_use(m, e, b, mem, fr, x, j, dt);
    if x is RuntimeChecks { lemma_enc(0, 1, None); lemma_num(c, rm, mem, 1, true, enc(0, 1, None)); }
    lemma_rvok(c, rm, m, e, b, mem, fr, Rvalue::Use(x, j), dt, k, seq![]);
}

proof fn lemma_arv_cast(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, ck: CastKind, x: Operand, to: Ty, dt: Ty)
    requires
        here(c, rm, m, e, mem, fr, ls),
        arval(c, m, b, ls, Rvalue::Cast(ck, x, to), dt) is Some,
    ensures
        rvok(c, rm, m, e, b, mem, fr, Rvalue::Cast(ck, x, to), dt, arval(c, m, b, ls, Rvalue::Cast(ck, x, to), dt)->Some_0),
{
    hide(rval); hide(rvok); hide(oper); hide(oper_to); hide(aop); hide(vok); hide(wf); hide(pds_ok); hide(mok); hide(regs_ok); hide(locs_ok); hide(glob_w); hide(labs);
    hide(acast); hide(rcast); hide(cast_to); hide(szal);
    let n = szal(m, dt)->Some_0.0;
    let k = arval(c, m, b, ls, Rvalue::Cast(ck, x, to), dt)->Some_0;
    let l = aop(c, m, b, ls, x)->Some_0;
    lemma_aop(c, rm, m, e, b, mem, fr, ls, x);
    lemma_open_cast(m, e, b, mem, fr, ck, x, to, dt);
    if to == dt {
        if let Ok(u) = oper(m, e, b, mem, fr, x) { lemma_acast(c, rm, m, e, mem, ck, u, l, to, n); }
    }
    lemma_acast_to(c, m, ck, l, to, n);
    lemma_rvok(c, rm, m, e, b, mem, fr, Rvalue::Cast(ck, x, to), dt, k, seq![clss(l)]);
}

proof fn lemma_arv_rep(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, x: Operand, q: TyConst, dt: Ty)
    requires
        here(c, rm, m, e, mem, fr, ls),
        arval(c, m, b, ls, Rvalue::Repeat(x, q), dt) is Some,
    ensures
        rvok(c, rm, m, e, b, mem, fr, Rvalue::Repeat(x, q), dt, arval(c, m, b, ls, Rvalue::Repeat(x, q), dt)->Some_0),
{
    hide(rval); hide(rvok); hide(oper); hide(oper_to); hide(aop); hide(vok); hide(wf); hide(pds_ok); hide(mok); hide(regs_ok); hide(locs_ok); hide(glob_w); hide(labs);
    hide(arep); hide(rep_to);
    let n = szal(m, dt)->Some_0.0;
    let k = arval(c, m, b, ls, Rvalue::Repeat(x, q), dt)->Some_0;
    let l = aop(c, m, b, ls, x)->Some_0;
    lemma_aop(c, rm, m, e, b, mem, fr, ls, x);
    lemma_open_rep(m, e, b, mem, fr, x, q, dt);
    lemma_arep_to(l, n);
    if let Ok(u) = oper(m, e, b, mem, fr, x) { lemma_arep(c, rm, m, mem, u, l, q, dt, n); }
    lemma_rvok(c, rm, m, e, b, mem, fr, Rvalue::Repeat(x, q), dt, k, seq![clss(l)]);
}

proof fn lemma_arep_to(l: Cs, n: nat)
    requires
        arep(l, n) is Some,
    ensures
        rep_to(clss(l), clss(arep(l, n)->Some_0)),
{
    let k = arep(l, n)->Some_0;
    if l.len() > 0 { assert forall|i: int| 0 <= i < n implies cle(clss(l)[i % l.len() as int], #[trigger] clss(k)[i]) by { vstd::arithmetic::div_mod::lemma_mod_bound(i, l.len() as int); } }
}

/// The rvalues that name a place, and aggregates.
proof fn lemma_arv_pl(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, rv: Rvalue, dt: Ty)
    requires
        here(c, rm, m, e, mem, fr, ls),
        arval(c, m, b, ls, rv, dt) is Some,
        rv is Ref || rv is Reborrow || rv is AddressOf || rv is Len || rv is Discriminant || rv is CopyForDeref,
    ensures
        rvok(c, rm, m, e, b, mem, fr, rv, dt, arval(c, m, b, ls, rv, dt)->Some_0),
{
    hide(rval); hide(rvok); hide(place); hide(place_pub); hide(aplace); hide(vok); hide(wf); hide(pds_ok); hide(mok); hide(regs_ok); hide(locs_ok); hide(glob_w); hide(labs);
    hide(plok); hide(rref); hide(raddr); hide(rlen); hide(rdiscr); hide(get); hide(get_to); hide(pl_tag); hide(atag); hide(rd); hide(apw); hide(szal); hide(meta_pub);
    let k = arval(c, m, b, ls, rv, dt)->Some_0;
    let n = szal(m, dt)->Some_0.0;
    let none: Seq<Seq<Cb>> = seq![];
    match rv {
        Rvalue::Ref(j, bk, p) => {
            lemma_aplace(c, rm, m, e, b, mem, fr, ls, p);
            lemma_open_ref(m, e, b, mem, fr, j, bk, p, dt);
            let a = aplace(c, m, b, ls, p)->Some_0;
            if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_aref(c, rm, m, e, mem, a, pl, true, dt); lemma_aref(c, rm, m, e, mem, a, pl, false, dt); lemma_meta(c, rm, mem, a, pl); }
            lemma_rvok(c, rm, m, e, b, mem, fr, rv, dt, k, none);
        },
        Rvalue::Reborrow(t, mu, p) => {
            lemma_aplace(c, rm, m, e, b, mem, fr, ls, p);
            lemma_open_reborrow(m, e, b, mem, fr, t, mu, p, dt);
            let a = aplace(c, m, b, ls, p)->Some_0;
            if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_aref(c, rm, m, e, mem, a, pl, false, dt); lemma_meta(c, rm, mem, a, pl); }
            lemma_rvok(c, rm, m, e, b, mem, fr, rv, dt, k, none);
        },
        Rvalue::AddressOf(j, p) => {
            lemma_aplace(c, rm, m, e, b, mem, fr, ls, p);
            lemma_open_addr(m, e, b, mem, fr, j, p, dt);
            let a = aplace(c, m, b, ls, p)->Some_0;
            if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_aref(c, rm, m, e, mem, a, pl, true, dt); }
            lemma_rvok(c, rm, m, e, b, mem, fr, rv, dt, k, none);
        },
        Rvalue::Len(p) => {
            lemma_aplace(c, rm, m, e, b, mem, fr, ls, p);
            lemma_open_len(m, e, b, mem, fr, p, dt);
            if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_rlen(c, rm, m, mem, pl, dt, n); }
            lemma_rvok(c, rm, m, e, b, mem, fr, rv, dt, k, none);
        },
        Rvalue::Discriminant(p) => {
            lemma_aplace(c, rm, m, e, b, mem, fr, ls, p);
            lemma_open_discr(m, e, b, mem, fr, p, dt);
            let a = aplace(c, m, b, ls, p)->Some_0;
            if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_atag(c, rm, m, mem, a, pl); lemma_rdiscr(c, rm, m, e, mem, pl, dt, n); }
            lemma_rvok(c, rm, m, e, b, mem, fr, rv, dt, k, none);
        },
        Rvalue::CopyForDeref(p) => {
            lemma_acopy(c, rm, m, e, b, mem, fr, ls, p);
            lemma_open_deref(m, e, b, mem, fr, p, dt);
            lemma_rvok(c, rm, m, e, b, mem, fr, rv, dt, k, none);
        },
        _ => {},
    }
}

proof fn lemma_meta(c: Cert, rm: Rm, mem: Mem, a: Ap, pl: Pl)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        plok(c, rm, mem, pl, a),
    ensures
        meta_pub(labs(c, rm, mem), mem, pl.meta),
{
    if let Some(d) = pl.meta {
        lemma_wpub(c, rm, mem, PV { addr: d.addr + 8 * 1, prov: d.prov }, 8);
        lemma_wpub(c, rm, mem, PV { addr: d.addr + 8 * 2, prov: d.prov }, 8);
    }
}

proof fn lemma_rlen(c: Cert, rm: Rm, m: MirCrate, mem: Mem, pl: Pl, dt: Ty, n: nat)
    requires
        num_len(m, dt, n),
    ensures
        vokr(c, rm, mem, num(n, true), rlen(m, pl, dt)),
{
    if let Ok(x) = rlen(m, pl, dt) { let w = pl_len(m, pl)->Ok_0 as u128; lemma_enc(w as nat, pbytes(CTy::Usize), None); lemma_num(c, rm, mem, n, true, x); }
}

proof fn lemma_rdiscr(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, pl: Pl, dt: Ty, n: nat)
    requires
        num_len(m, dt, n),
    ensures
        vokr(c, rm, mem, num(n, true), rdiscr(m, e, mem, pl, dt)),
{
    if let Ok(x) = rdiscr(m, e, mem, pl, dt) {
        let it = prim(m, dt)->Some_0;
        assert(exists|w: nat| x == #[trigger] enc(w, pbytes(it), None));
        let w = choose|w: nat| x == #[trigger] enc(w, pbytes(it), None);
        lemma_enc(w, pbytes(it), None);
        lemma_num(c, rm, mem, n, true, x);
    }
}

proof fn lemma_arv_agg(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, ak: AggregateKind, xs: Vec<Operand>, dt: Ty)
    requires
        here(c, rm, m, e, mem, fr, ls),
        arval(c, m, b, ls, Rvalue::Aggregate(ak, xs), dt) is Some,
    ensures
        rvok(c, rm, m, e, b, mem, fr, Rvalue::Aggregate(ak, xs), dt, arval(c, m, b, ls, Rvalue::Aggregate(ak, xs), dt)->Some_0),
{
    hide(rval); hide(rvok); hide(opers); hide(opers_to); hide(aops); hide(vok); hide(wf); hide(pds_ok); hide(mok); hide(regs_ok); hide(locs_ok); hide(glob_w); hide(labs);
    hide(aagg); hide(ragg); hide(agg_to); hide(vsok); hide(szal);
    let n = szal(m, dt)->Some_0.0;
    let k = arval(c, m, b, ls, Rvalue::Aggregate(ak, xs), dt)->Some_0;
    let ks = aops(c, m, b, ls, xs@)->Some_0;
    lemma_aops(c, rm, m, e, b, mem, fr, ls, xs@);
    lemma_open_agg(m, e, b, mem, fr, ak, xs, dt);
    lemma_aagg_to(m, ak, ks, dt, n);
    if let Ok(vs) = opers(m, e, b, mem, fr, xs@, xs@.len()) { lemma_aagg(c, rm, m, mem, ak, ks, vs, dt, n); }
    lemma_rvok(c, rm, m, e, b, mem, fr, Rvalue::Aggregate(ak, xs), dt, k, clsss(ks));
}

/// **An rvalue is as computed.**
pub proof fn lemma_arval(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, rv: Rvalue, dt: Ty)
    requires
        here(c, rm, m, e, mem, fr, ls),
        arval(c, m, b, ls, rv, dt) is Some,
    ensures
        rvok(c, rm, m, e, b, mem, fr, rv, dt, arval(c, m, b, ls, rv, dt)->Some_0),
        szal(m, dt) matches Some((n, _)) && arval(c, m, b, ls, rv, dt)->Some_0.len() == n,
{
    hide(rvok);
    hide(here);
    hide(aop);
    hide(aplace);
    match rv {
        Rvalue::Aggregate(ak, xs) => lemma_arv_agg(c, rm, m, e, b, mem, fr, ls, ak, xs, dt),
        Rvalue::Ref(_, _, _) | Rvalue::Reborrow(_, _, _) | Rvalue::AddressOf(_, _) | Rvalue::Len(_) | Rvalue::Discriminant(_) | Rvalue::CopyForDeref(_) => lemma_arv_pl(c, rm, m, e, b, mem, fr, ls, rv, dt),
        _ => lemma_arv_op(c, rm, m, e, b, mem, fr, ls, rv, dt),
    }
}

} // verus!
