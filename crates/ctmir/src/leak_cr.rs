//! Labels of one run: operands and rvalues. What a run computes has the cells `leak_ca` says, and those cells meet the rule for two runs
//! (`leak_rval::rval_to`).
#[allow(unused_imports)]
use crate::leak_ca::*;
#[allow(unused_imports)]
use crate::leak_cm::*;
#[allow(unused_imports)]
use crate::leak_cp::*;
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
#[allow(unused_imports)]
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

/// The program's own memory is in the world.
pub open spec fn glob_w(m: MirCrate, rm: Rm) -> bool { forall|k: int| 0 <= k < m.allocs@.len() ==> k < rm.len() && #[trigger] rm[k] == 0 }

// ------------------------------------------------------------------ operands

/// A value is the same in two runs as its cells say.
pub proof fn lemma_vok_lo(c: Cert, rm: Rm, mem: Mem, l: Cs, bs: Seq<AB>)
    requires
        raw(c, rm, mem, l, bs),
    ensures
        lo(clss(l), bs, bs),
{
    assert forall|i: int| 0 <= i < l.len() implies bg(#[trigger] clss(l)[i], bs[i], bs[i]) by { assert(bok(rm, l[i], bs[i])); }
}

pub proof fn lemma_nos_pb(l: Cs)
    ensures
        nos(l) <==> pb(clss(l)),
{
    if pb(clss(l)) { assert forall|i: int| 0 <= i < l.len() implies !((#[trigger] l[i]) is S) by { assert(!(clss(l)[i] is S)); } }
}

/// Public words that point into the world.
pub proof fn lemma_w_raw(c: Cert, rm: Rm, mem: Mem, bs: Seq<AB>)
    requires
        forall|i: int| 0 <= i < bs.len() ==> ((#[trigger] bs[i]) matches AB::By(_, p) ==> (p matches Some(Prov::Obj { id, .. }) ==> id < rm.len() && rm[id as int] == 0)),
    ensures
        vok(c, rm, mem, fill(Cell::W, bs.len()), bs),
{
}

/// One pointer.
pub proof fn lemma_w_ptr(c: Cert, rm: Rm, mem: Mem, p: PV)
    requires
        wptr(rm, p),
    ensures
        vok(c, rm, mem, fill(Cell::W, 8), enc_pv(p)),
{
    lemma_enc(p.addr, 8, p.prov);
    lemma_w_raw(c, rm, mem, enc_pv(p));
}

proof fn lemma_alloc_w(c: Cert, rm: Rm, mem: Mem, m: MirCrate, e: EEnv, a: Allocation)
    requires
        glob_w(m, rm),
    ensures
        alloc_bytes(m, e, a) matches Ok(bs) ==> vok(c, rm, mem, fill(Cell::W, bs.len()), bs),
{
    if let Ok(bs) = alloc_bytes(m, e, a) {
        assert forall|i: int| 0 <= i < bs.len() implies ((#[trigger] bs[i]) matches AB::By(_, p) ==> (p matches Some(Prov::Obj { id, .. }) ==> id < rm.len() && rm[id as int] == 0)) by {
            assert(abyte(m, e, a, i as nat) is Some);
            if let Some(k) = prov_row(a, i as nat) {
                crate::sem_subset::lemma_find(a.provenance.ptrs@, |r: (usize, AllocId)| r.0 <= i && i < r.0 + 8, 0);
                let (o, id) = a.provenance.ptrs@[k as int];
                lemma_alloc_pv_w(rm, m, e, id);
                let (p, off) = (alloc_pv(m, e, id)->Some_0, crate::sem::le(a, o as nat, 8)->Some_0);
                lemma_enc(p.addr + off, 8, p.prov);
                assert(bs[i] == enc_pv(PV { addr: p.addr + off, prov: p.prov })[i - o]);
            }
        }
        lemma_w_raw(c, rm, mem, bs);
    }
}

pub proof fn lemma_alloc_pv_w(rm: Rm, m: MirCrate, e: EEnv, id: AllocId)
    requires
        glob_w(m, rm),
    ensures
        alloc_pv(m, e, id) matches Some(p) ==> wptr(rm, p),
{
    crate::sem_subset::lemma_find(m.allocs@, |r: AllocRow| r.id == id, 0);
    if let Some(k) = alloc_row(m, id) { assert(rm[k as int] == 0); if k + 1 < m.allocs@.len() { assert(rm[k as int + 1] == 0); } }
}

/// The value at a place.
pub proof fn lemma_acopy(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, p: Place)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        locs_ok(c, rm, fr.locs, ls),
        aplace(c, m, b, ls, p) matches Some(a) && rd(c, m, a.d, a.ty) is Some,
    ensures
        ({
            let a = aplace(c, m, b, ls, p)->Some_0;
            let l = rd(c, m, a.d, a.ty)->Some_0;
            &&& place_pub(m, e, labs(c, rm, mem), b, mem, fr, p)
            &&& place(m, e, b, mem, fr, p) matches Ok(pl) ==> get_to(m, labs(c, rm, mem), mem, pl, clss(l)) && (get(m, e, mem, pl) matches Ok(v) ==> vok(c, rm, mem, l, v.bs))
            &&& wf(l) && pds_ok(c, l)
        }),
{
    hide(aplace); hide(place); hide(place_pub); hide(rd); hide(get); hide(get_to); hide(vok); hide(wf); hide(pds_ok); hide(mok); hide(regs_ok); hide(ptok); hide(pd_ok);
    let a = aplace(c, m, b, ls, p)->Some_0;
    lemma_aplace(c, rm, m, e, b, mem, fr, ls, p);
    assert(forall|x: int| 0 <= x < ls.len() ==> (#[trigger] ls[x]) < c.regs@.len()) by {
        assert forall|x: int| 0 <= x < ls.len() implies (#[trigger] ls[x]) < c.regs@.len() by { let _ = fr.locs[x]; }
    }
    lemma_aplace_ok(c, m, b, ls, p);
    assert(a.d.reg < c.regs@.len()) by { reveal(pd_ok); }
    lemma_rd_pds(c, m, a.d, a.ty);
    if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_read(c, rm, m, e, mem, a.d, pl); }
    lemma_rd_wf(c, m, a.d, a.ty);
}

proof fn lemma_aconst(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, o: ConstOperand)
    requires
        glob_w(m, rm),
        szal(m, o.const_.ty) is Some,
        tc(m, o.const_.ty, fill(Cell::W, szal(m, o.const_.ty)->Some_0.0), tfuel(m)) is Some,
    ensures
        ({
            let l = tc(m, o.const_.ty, fill(Cell::W, szal(m, o.const_.ty)->Some_0.0), tfuel(m))->Some_0;
            &&& const_ev(m, e, o) matches Ok(v) ==> lo(clss(l), v.bs, v.bs) && vok(c, rm, mem, l, v.bs)
            &&& wf(l) && pds_ok(c, l)
        }),
{
    hide(norm); hide(tc); hide(alloc_bytes); hide(nl);
    let t = o.const_.ty;
    let n = szal(m, t)->Some_0.0;
    let w = fill(Cell::W, n);
    let l = tc(m, t, w, tfuel(m))->Some_0;
    assert(pds_ok(c, w));
    lemma_tc_pds(c, m, t, w, tfuel(m));
    lemma_raw_blank(c, rm, mem, w);
    lemma_tc(c, rm, mem, m, t, w, blank(n), tfuel(m));
    if let Ok(v) = const_ev(m, e, o) {
        match o.const_.kind {
            ConstantKind::Allocated(a) => {
                lemma_alloc_w(c, rm, mem, m, e, a);
                let bs = alloc_bytes(m, e, a)->Ok_0;
                crate::sem_eff_agree_n::lemma_norm_len(m, t, bs, tfuel(m));
                lemma_tc(c, rm, mem, m, t, w, bs, tfuel(m));
            },
            _ => { assert(v.bs =~= blank(0)); lemma_raw_blank(c, rm, mem, l); },
        }
        lemma_vok_lo(c, rm, mem, l, v.bs);
    }
}

/// A number in the program.
proof fn lemma_akon(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, o: ConstOperand)
    requires
        prim(m, o.const_.ty) is Some,
        szal(m, o.const_.ty) is Some,
    ensures
        ({
            let l = kcells(o, szal(m, o.const_.ty)->Some_0.0);
            &&& const_ev(m, e, o) matches Ok(v) ==> lo(clss(l), v.bs, v.bs) && vok(c, rm, mem, l, v.bs)
            &&& wf(l) && pds_ok(c, l)
        }),
{
    let (t, n) = (o.const_.ty, szal(m, o.const_.ty)->Some_0.0);
    let l = kcells(o, n);
    if let Ok(v) = const_ev(m, e, o) {
        match o.const_.kind {
            ConstantKind::Allocated(a) => {
                let bs = alloc_bytes(m, e, a)->Ok_0;
                assert(v.bs == enc(dec(bs)->Some_0, n, None) && bs.len() == n);
                lemma_same_num(bs);
                assert forall|i: int| 0 <= i < n implies bok(rm, #[trigger] l[i], v.bs[i]) by {
                    assert(enc(dec(bs)->Some_0, n, None)[i] == AB::By(bs[i]->By_0, None));
                    if l[i] is K { assert(prov_row(a, i as nat) is None); assert(bs[i] == abyte(m, e, a, i as nat)->Some_0); }
                }
                assert(forall|w: int| #[trigger] wok(c, rm, mem, l, v.bs, w));
            },
            _ => { assert(v.bs =~= blank(0)); assert(l.len() == 0); },
        }
        lemma_vok_lo(c, rm, mem, l, v.bs);
    }
}

/// **An operand.**
pub proof fn lemma_aop(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, x: Operand)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        glob_w(m, rm),
        !e.strict,
        locs_ok(c, rm, fr.locs, ls),
        aop(c, m, b, ls, x) is Some,
    ensures
        oper_to(m, e, labs(c, rm, mem), b, mem, fr, x, clss(aop(c, m, b, ls, x)->Some_0)),
        oper(m, e, b, mem, fr, x) matches Ok(v) ==> vok(c, rm, mem, aop(c, m, b, ls, x)->Some_0, v.bs),
        wf(aop(c, m, b, ls, x)->Some_0),
        pds_ok(c, aop(c, m, b, ls, x)->Some_0),
{
    hide(aplace); hide(place); hide(place_pub); hide(rd); hide(get); hide(get_to); hide(mok); hide(regs_ok); hide(const_ev); hide(tc); hide(glob_w); hide(locs_ok); hide(kcells);
    match x {
        Operand::Copy(p) | Operand::Move(p) => lemma_acopy(c, rm, m, e, b, mem, fr, ls, p),
        Operand::Constant(o) => { if prim(m, o.const_.ty) is Some { lemma_akon(c, rm, m, e, mem, o); } else { lemma_aconst(c, rm, m, e, mem, o); } assert(oper(m, e, b, mem, fr, x) == const_ev(m, e, o)); },
        _ => {
            let l = fill(Cell::N, 1);
            lemma_enc(0, 1, None);
            lemma_raw_num(c, rm, mem, l, enc(0, 1, None));
            lemma_vok_lo(c, rm, mem, l, enc(0, 1, None));
        },
    }
}

/// What is read is whole words, whatever the run.
proof fn lemma_rd_wf(c: Cert, m: MirCrate, d: Pd, t: Ty)
    ensures
        rd(c, m, d, t) matches Some(l) ==> wf(l),
{
    if let Some((n, _)) = szal(m, t) {
        let k = cut(reg_of(c, d.reg as nat), d.lo as int, n);
        let mem = Mem { objs: seq![], log: seq![], maps: seq![] };
        lemma_raw_blank(c, seq![], mem, k);
        lemma_tc(c, seq![], mem, m, t, k, blank(n), tfuel(m));
    }
}

/// Values and their cells.
pub open spec fn vsok(c: Cert, rm: Rm, mem: Mem, ks: Seq<Cs>, vs: Seq<EV>) -> bool {
    ks.len() == vs.len() && forall|i: int| 0 <= i < ks.len() ==> vok(c, rm, mem, #[trigger] ks[i], vs[i].bs)
}

pub open spec fn clsss(ks: Seq<Cs>) -> Seq<Seq<Cb>> { Seq::new(ks.len(), |i: int| clss(ks[i])) }

pub proof fn lemma_aops(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, xs: Seq<Operand>)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        glob_w(m, rm),
        !e.strict,
        locs_ok(c, rm, fr.locs, ls),
        aops(c, m, b, ls, xs) is Some,
    ensures
        opers_to(m, e, labs(c, rm, mem), b, mem, fr, xs, clsss(aops(c, m, b, ls, xs)->Some_0)),
        opers(m, e, b, mem, fr, xs, xs.len()) matches Ok(vs) ==> vsok(c, rm, mem, aops(c, m, b, ls, xs)->Some_0, vs),
        forall|i: int| 0 <= i < xs.len() ==> wf(#[trigger] aops(c, m, b, ls, xs)->Some_0[i]) && pds_ok(c, aops(c, m, b, ls, xs)->Some_0[i]),
{
    hide(aop); hide(oper); hide(oper_to); hide(vok); hide(wf); hide(pds_ok); hide(mok); hide(regs_ok); hide(locs_ok); hide(glob_w);
    let ks = aops(c, m, b, ls, xs)->Some_0;
    assert forall|i: int| 0 <= i < xs.len() implies oper_to(m, e, labs(c, rm, mem), b, mem, fr, #[trigger] xs[i], clsss(ks)[i]) && wf(ks[i]) && pds_ok(c, ks[i]) by {
        lemma_aop(c, rm, m, e, b, mem, fr, ls, xs[i]);
    }
    assert forall|i: int| 0 <= i < xs.len() implies wf(#[trigger] ks[i]) && pds_ok(c, ks[i]) by { let _ = xs[i]; }
    lemma_opers_vs(c, rm, m, e, b, mem, fr, ls, xs, xs.len());
}

proof fn lemma_opers_vs(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, xs: Seq<Operand>, n: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        glob_w(m, rm),
        !e.strict,
        locs_ok(c, rm, fr.locs, ls),
        aops(c, m, b, ls, xs) is Some,
        n <= xs.len(),
    ensures
        opers(m, e, b, mem, fr, xs, n) matches Ok(vs) ==> vs.len() == n && forall|i: int| 0 <= i < n ==> vok(c, rm, mem, #[trigger] aops(c, m, b, ls, xs)->Some_0[i], vs[i].bs),
    decreases n,
{
    hide(aop); hide(oper); hide(vok); hide(mok); hide(regs_ok); hide(locs_ok); hide(glob_w);
    if n > 0 {
        lemma_opers_vs(c, rm, m, e, b, mem, fr, ls, xs, (n - 1) as nat);
        assert(aop(c, m, b, ls, xs[n - 1]) is Some);
        lemma_aop(c, rm, m, e, b, mem, fr, ls, xs[n - 1]);
    }
}

// ------------------------------------------------------------------ operators

/// Numbers, public or not.
pub proof fn lemma_num(c: Cert, rm: Rm, mem: Mem, n: nat, p: bool, bs: Seq<AB>)
    requires
        bs.len() == n,
        forall|i: int| 0 <= i < bs.len() ==> ((#[trigger] bs[i]) is By ==> bs[i]->By_1 is None),
    ensures
        vok(c, rm, mem, num(n, p), bs),
{
    lemma_raw_num(c, rm, mem, num(n, p), bs);
}

pub proof fn lemma_num_cls(n: nat, p: bool)
    ensures
        p ==> pb(clss(num(n, p))),
        !p ==> alls(clss(num(n, p))),
        wf(num(n, p)),
        num(n, p).len() == n,
{
}

/// The cells of a pointer that goes where `d` says.
pub proof fn lemma_pw(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV)
    requires
        ptok(c, rm, mem, d, p),
    ensures
        vok(c, rm, mem, pw(d), enc_pv(p)),
        nos(pw(d)),
{
    let (l, bs) = (pw(d), enc_pv(p));
    lemma_enc(p.addr, 8, p.prov);
    if d.reg == 0 { lemma_w_ptr(c, rm, mem, p); } else {
        assert(full(l, 0, d)) by { assert forall|j: int| 0 <= j < 8 implies #[trigger] l[0 + j] == Cell::P(d, j as u8) by { } }
        assert forall|i: int| 0 <= i < 8 implies #[trigger] whole(l, i) by { assert(i - (i as u8) == 0); }
        assert forall|w: int| #[trigger] wok(c, rm, mem, l, bs, w) by { if 0 <= w < 8 && full(l, w, d) { assert(w == 0); assert(bs.subrange(0, 8) =~= bs); lemma_dec_enc(p); } }
    }
}

/// A pointer read back.
pub proof fn lemma_dec_enc(p: PV)
    ensures
        dec_pv(enc_pv(p)) matches Some(q) ==> q.prov == p.prov && q.addr <= p.addr && (p.addr < AW ==> q == p),
{
    crate::sem_eff_agree_c::lemma_enc_mod(p.addr, 8, p.prov);
    lemma_cap();
    assert(enc_pv(p)[0] is By);
    lemma_enc(p.addr, 8, p.prov);
}

} // verus!
