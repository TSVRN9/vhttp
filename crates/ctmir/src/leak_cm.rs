//! Labels of one run: memory. Reads, writes and moved pointers under a certificate (`leak_ct`), each with the classes the half on two runs asks for.
#[allow(unused_imports)]
use crate::leak_ct::*;
#[allow(unused_imports)]
use crate::leak_cv::*;
#[allow(unused_imports)]
use crate::leak_ev::*;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ objects

/// The same places: what pointers mean does not change.
pub open spec fn placed(a: Mem, b: Mem) -> bool {
    a.objs.len() <= b.objs.len() && forall|k: int| 0 <= k < a.objs.len() ==> (#[trigger] b.objs[k]).addr == a.objs[k].addr && b.objs[k].size == a.objs[k].size
}

pub proof fn lemma_ptok_later(c: Cert, rm: Rm, rm2: Rm, a: Mem, b: Mem, d: Pd, p: PV)
    requires
        ptok(c, rm, a, d, p),
        placed(a, b),
        rm.len() == a.objs.len(),
        rm.is_prefix_of(rm2),
    ensures
        ptok(c, rm2, b, d, p),
{
}

pub proof fn lemma_raw_later(c: Cert, rm: Rm, rm2: Rm, a: Mem, b: Mem, l: Cs, bs: Seq<AB>)
    requires
        raw(c, rm, a, l, bs),
        placed(a, b),
        rm.len() == a.objs.len(),
        rm.is_prefix_of(rm2),
    ensures
        raw(c, rm2, b, l, bs),
{
    assert forall|i: int| 0 <= i < l.len() implies bok(rm2, #[trigger] l[i], bs[i]) by { assert(bok(rm, l[i], bs[i])); }
    assert forall|w: int| #[trigger] wok(c, rm2, b, l, bs, w) by { assert(wok(c, rm, a, l, bs, w)); }
}

/// The offsets of a region are those of its objects.
pub proof fn lemma_cut(r: Reg, z: nat, o: nat, n: nat)
    requires
        o + n <= z,
        r.rep ==> r.cells@.len() > 0,
    ensures
        csub(cut(r, 0, z), o, n) == cut(r, pos(r, o as int), n),
{
    let (a, b) = (csub(cut(r, 0, z), o, n), cut(r, pos(r, o as int), n));
    assert forall|i: int| 0 <= i < n implies a[i] == b[i] by {
        assert(a[i] == cat(r, o + i));
        if r.rep {
            let l = r.cells@.len() as int;
            assert((o as int % l + i) % l == (o + i) % l) by { vstd::arithmetic::div_mod::lemma_add_mod_noop(o as int, i, l); vstd::arithmetic::div_mod::lemma_add_mod_noop(o as int % l, i, l); vstd::arithmetic::div_mod::lemma_mod_twice(o as int, l); }
        }
    }
    assert(a =~= b);
}

/// **A target**: where `n` bytes at `p` are, in cells and in classes.
pub proof fn lemma_at(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV, n: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, d, p),
        target(mem, p, n) is Some,
    ensures
        ({
            let (id, off) = target(mem, p, n)->Some_0;
            let r = reg_of(c, d.reg as nat);
            let s = pos(r, off as int);
            &&& id < rm.len() && rm[id as int] == d.reg && d.reg < c.regs@.len()
            &&& off + n <= mem.objs[id as int].size
            &&& pin(d, s) && roomy(r, s, n)
            &&& csub(cut(r, 0, mem.objs[id as int].size), off, n) == cut(r, s, n)
            &&& raw(c, rm, mem, cut(r, s, n), mem.objs[id as int].bytes.subrange(off as int, (off + n) as int))
            &&& cl_at(labs(c, rm, mem), mem, p, n) == clss(cut(r, s, n))
        }),
{
    let (id, off) = target(mem, p, n)->Some_0;
    let o = mem.objs[id as int];
    let r = reg_of(c, d.reg as nat);
    assert(rm[id as int] == d.reg);
    assert(reg_ok(c, c.regs@[d.reg as int]));
    lemma_cut(r, o.size, off, n);
    lemma_raw_part(c, rm, mem, cut(r, 0, o.size), o.bytes, off, n);
    lemma_part_cls(cut(r, 0, o.size), off, n);
}

/// The world's cells.
pub proof fn lemma_world(c: Cert, x: int, n: nat)
    requires
        regs_ok(c),
    ensures
        cut(reg_of(c, 0), x, n) == fill(Cell::W, n),
{
    assert(cut(reg_of(c, 0), x, n) =~= fill(Cell::W, n));
}

// ------------------------------------------------------------------ reads

pub proof fn lemma_peek(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV, n: nat, al: nat, s0: int) -> (s: int)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, d, p),
        load(false, mem, p, n, al) is Ok,
    ensures
        n > 0 ==> pin(d, s) && roomy(reg_of(c, d.reg as nat), s, n) && cl_at(labs(c, rm, mem), mem, p, n) == clss(cut(reg_of(c, d.reg as nat), s, n)),
        raw(c, rm, mem, cut(reg_of(c, d.reg as nat), s, n), load(false, mem, p, n, al)->Ok_0),
        n == 0 ==> s == s0,
{
    if n == 0 { s0 } else {
        lemma_at(c, rm, mem, d, p, n);
        pos(reg_of(c, d.reg as nat), target(mem, p, n)->Some_0.1 as int)
    }
}

/// **A typed read.**
pub proof fn lemma_read(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, d: Pd, pl: Pl)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, d, pl.p),
        !e.strict,
        rd(c, m, d, pl.ty) is Some,
    ensures
        get(m, e, mem, pl) matches Ok(v) ==> v.ty == pl.ty && vok(c, rm, mem, rd(c, m, d, pl.ty)->Some_0, v.bs),
        get_to(m, labs(c, rm, mem), mem, pl, clss(rd(c, m, d, pl.ty)->Some_0)),
        wf(rd(c, m, d, pl.ty)->Some_0),
        szal(m, pl.ty) matches Some((n, _)) && rd(c, m, d, pl.ty)->Some_0.len() == n,
{
    let (n, al) = szal(m, pl.ty)->Some_0;
    let r = reg_of(c, d.reg as nat);
    let k = rd(c, m, d, pl.ty)->Some_0;
    let l0 = cut(r, d.lo as int, n);
    lemma_raw_blank(c, rm, mem, l0);
    lemma_tc(c, rm, mem, m, pl.ty, l0, blank(n), tfuel(m));
    if load(false, mem, pl.p, n, al) is Ok {
        let s = lemma_peek(c, rm, mem, d, pl.p, n, al, d.lo as int);
        lemma_tc(c, rm, mem, m, pl.ty, cut(r, s, n), load(false, mem, pl.p, n, al)->Ok_0, tfuel(m));
    }
    if n > 0 && target(mem, pl.p, n) is Some {
        lemma_at(c, rm, mem, d, pl.p, n);
        let (id, off) = target(mem, pl.p, n)->Some_0;
        let s = pos(r, off as int);
        lemma_tc(c, rm, mem, m, pl.ty, cut(r, s, n), mem.objs[id as int].bytes.subrange(off as int, (off + n) as int), tfuel(m));
    }
}

// ------------------------------------------------------------------ writes

/// Bytes laid over others of cells `k`, where they may go.
pub proof fn lemma_over(c: Cert, rm: Rm, mem: Mem, k: Cs, x: Seq<AB>, o: nat, v: Cs, xv: Seq<AB>)
    requires
        mok(c, rm, mem),
        raw(c, rm, mem, k, x),
        raw(c, rm, mem, v, xv),
        o + v.len() <= k.len(),
        ctow(c, v, csub(k, o, v.len())),
    ensures
        raw(c, rm, mem, k, over(x, o, xv)),
{
    let (y, q) = (over(x, o, xv), csub(k, o, v.len()));
    assert forall|i: int| 0 <= i < k.len() implies bok(rm, #[trigger] k[i], y[i]) by {
        if o <= i < o + v.len() { let j = i - o; assert(cto1(v[j], q[j]) && bok(rm, v[j], xv[j])); } else { assert(bok(rm, k[i], x[i])); }
    }
    assert forall|w: int| #[trigger] wok(c, rm, mem, k, y, w) by {
        if 0 <= w < k.len() && k[w] is P && full(k, w, k[w]->P_0) {
            let d = k[w]->P_0;
            let z = y.subrange(w, w + 8);
            if dec_pv(z) is Some && dec_pv(z)->Some_0.prov is Some {
                assert(k[w + 0] == Cell::P(d, 0));
                if anyp(c, k[w]) { assert(bok(rm, k[w], y[w])); lemma_shared(z, 0); assert(z[0] == y[w]); lemma_anyp(c, rm, mem, d, z); } else { lemma_over_word(c, rm, mem, k, x, o, v, xv, w, d); }
            }
        }
    }
}

/// A pointer made of parts goes where any may.
proof fn lemma_anyp(c: Cert, rm: Rm, mem: Mem, d: Pd, z: Seq<AB>)
    requires
        mok(c, rm, mem),
        anyp(c, Cell::P(d, 0)),
        dec_pv(z) matches Some(p) && (p.prov matches Some(Prov::Obj { id, .. }) ==> id < rm.len() && rm[id as int] == d.reg),
    ensures
        ptok(c, rm, mem, d, dec_pv(z)->Some_0),
{
    let p = dec_pv(z)->Some_0;
    crate::sem_eff_xb::lemma_dec_bound(z);
    vstd::arithmetic::power2::lemma2_to64();
    if let Some(Prov::Obj { id, .. }) = p.prov {
        let o = mem.objs[id as int];
        let r = reg_of(c, rm[id as int]);
        assert(ook(c, rm, mem, r, o));
        if r.rep { vstd::arithmetic::div_mod::lemma_mod_bound(p.addr - o.addr, r.cells@.len() as int); }
        vstd::arithmetic::div_mod::lemma_mod_self_0(1);
    }
}

proof fn lemma_over_word(c: Cert, rm: Rm, mem: Mem, k: Cs, x: Seq<AB>, o: nat, v: Cs, xv: Seq<AB>, w: int, d: Pd)
    requires
        mok(c, rm, mem),
        raw(c, rm, mem, k, x),
        raw(c, rm, mem, v, xv),
        o + v.len() <= k.len(),
        ctow(c, v, csub(k, o, v.len())),
        full(k, w, d),
        !anyp(c, k[w]),
        dec_pv(over(x, o, xv).subrange(w, w + 8)) matches Some(p) && p.prov is Some,
    ensures
        ptok(c, rm, mem, d, dec_pv(over(x, o, xv).subrange(w, w + 8))->Some_0),
{
    let (y, q) = (over(x, o, xv), csub(k, o, v.len()));
    let z = y.subrange(w, w + 8);
    if exists|j: int| 0 <= j < 8 && o <= #[trigger] (w + j) < o + v.len() {
        let j = choose|j: int| 0 <= j < 8 && o <= #[trigger] (w + j) < o + v.len();
        let i = w + j - o;
        lemma_shared(z, j);
        assert(z[j] == y[w + j] && y[w + j] == xv[i]);
        assert(k[w + j] == Cell::P(d, j as u8));
        assert(q[i] == k[w + j]);
        assert(bok(rm, v[i], xv[i]) && cto1(v[i], q[i]));
        assert(!anyp(c, q[i])) by { assert(k[w + 0] == Cell::P(d, 0)); }
        assert(i - (j as u8) == w - o);
        assert(full(q, w - o, d));
        assert(whole(v, i));
        let e = v[i]->P_0;
        assert(full(v, w - o, e));
        assert(v[w - o + 0] == Cell::P(e, 0));
        assert(wok(c, rm, mem, v, xv, w - o));
        assert(xv.subrange(w - o, w - o + 8) =~= z);
        if e != d { lemma_ple(c, rm, mem, e, d, dec_pv(z)->Some_0); }
    } else {
        assert forall|j: int| 0 <= j < 8 implies x.subrange(w, w + 8)[j] == z[j] by { let i = w + j; assert(!(o <= i < o + v.len())); }
        assert(x.subrange(w, w + 8) =~= z);
        assert(k[w + 0] == Cell::P(d, 0));
        assert(wok(c, rm, mem, k, x, w));
    }
}

/// One object's bytes changed.
pub proof fn lemma_mok_bytes(c: Cert, rm: Rm, mem: Mem, m2: Mem, id: nat)
    requires
        mok(c, rm, mem),
        placed(mem, m2),
        m2.objs.len() == mem.objs.len(),
        id < rm.len(),
        forall|k: int| 0 <= k < rm.len() && k != id ==> (#[trigger] m2.objs[k]).bytes == mem.objs[k].bytes,
        raw(c, rm, mem, cut(reg_of(c, rm[id as int]), 0, mem.objs[id as int].size), m2.objs[id as int].bytes),
    ensures
        mok(c, rm, m2),
        labs(c, rm, m2) == labs(c, rm, mem),
{
    assert forall|k: int| 0 <= k < rm.len() implies (#[trigger] rm[k]) < c.regs@.len() && ook(c, rm, m2, reg_of(c, rm[k]), m2.objs[k]) by {
        assert(ook(c, rm, mem, reg_of(c, rm[k]), mem.objs[k]));
        lemma_raw_later(c, rm, rm, mem, m2, cut(reg_of(c, rm[k]), 0, mem.objs[k].size), m2.objs[k].bytes);
    }
    assert(labs(c, rm, m2) =~= labs(c, rm, mem));
}

/// Memory after a write: as the certificate says, at the same places.
pub open spec fn kpt(c: Cert, rm: Rm, mem: Mem, m2: Mem) -> bool { mok(c, rm, m2) && labs(c, rm, m2) == labs(c, rm, mem) && placed(mem, m2) && m2.objs.len() == mem.objs.len() }

/// A write of a value that may go to where it goes.
pub proof fn lemma_write1(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV, v: Cs, bs: Seq<AB>, al: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, d, p),
        raw(c, rm, mem, v, bs),
        bs.len() > 0 && target(mem, p, bs.len()) is Some ==> ctow(c, v, cut(reg_of(c, d.reg as nat), pos(reg_of(c, d.reg as nat), target(mem, p, bs.len())->Some_0.1 as int), bs.len())),
    ensures
        store(false, mem, p, bs, al) matches Ok(m2) ==> kpt(c, rm, mem, m2),
        bs.len() > 0 && target(mem, p, bs.len()) is Some ==> lle(clss(v), cl_at(labs(c, rm, mem), mem, p, bs.len())),
{
    let n = bs.len();
    if n > 0 && target(mem, p, n) is Some {
        lemma_at(c, rm, mem, d, p, n);
        let (id, off) = target(mem, p, n)->Some_0;
        let r = reg_of(c, d.reg as nat);
        let k = cut(r, pos(r, off as int), n);
        lemma_ctow_cls(c, v, k);
        if store(false, mem, p, bs, al) is Ok {
            let o = mem.objs[id as int];
            assert(ook(c, rm, mem, reg_of(c, rm[id as int]), o));
            lemma_over(c, rm, mem, cut(r, 0, o.size), o.bytes, off, v, bs);
            lemma_mok_bytes(c, rm, mem, store(false, mem, p, bs, al)->Ok_0, id);
        }
    }
}

proof fn lemma_ctow_cls(c: Cert, v: Cs, k: Cs)
    requires
        ctow(c, v, k),
    ensures
        lle(clss(v), clss(k)),
{
    assert forall|i: int| 0 <= i < v.len() implies cle(#[trigger] clss(v)[i], clss(k)[i]) by { assert(cto1(v[i], k[i])); }
}

/// A value of whole words may go where its cells do.
pub proof fn lemma_cto_w(c: Cert, v: Cs, k: Cs)
    requires
        wf(v),
        cto(v, k),
    ensures
        ctow(c, v, k),
{
    assert forall|i: int| 0 <= i < v.len() implies cto1(#[trigger] v[i], k[i]) && (isn(v[i]) || k[i] is S || anyp(c, k[i]) || whole(k, i) && whole(v, i)) by { assert(whole(v, i)); }
}

pub proof fn lemma_cto_cls(v: Cs, k: Cs)
    requires
        cto(v, k),
    ensures
        lle(clss(v), clss(k)),
{
    assert forall|i: int| 0 <= i < v.len() implies cle(#[trigger] clss(v)[i], clss(k)[i]) by { assert(cto1(v[i], k[i])); }
}

/// **A write.**
pub proof fn lemma_write(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV, v: Cs, bs: Seq<AB>, al: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, d, p),
        vok(c, rm, mem, v, bs),
        wr(c, d, v),
    ensures
        store(false, mem, p, bs, al) matches Ok(m2) ==> kpt(c, rm, mem, m2),
        bs.len() > 0 && target(mem, p, bs.len()) is Some ==> lle(clss(v), cl_at(labs(c, rm, mem), mem, p, bs.len())),
{
    let n = bs.len();
    if n > 0 && target(mem, p, n) is Some {
        lemma_at(c, rm, mem, d, p, n);
        let r = reg_of(c, d.reg as nat);
        let k = cut(r, pos(r, target(mem, p, n)->Some_0.1 as int), n);
        assert(cto(v, k));
    }
    lemma_write1(c, rm, mem, d, p, v, bs, al);
}

/// Where a store of any classes goes, for the half on two runs.
pub proof fn lemma_write_to(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV, v: Cs)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, d, p),
        wr(c, d, v),
    ensures
        crate::leak_leaves::store_to(labs(c, rm, mem), mem, p, clss(v)),
{
    let n = v.len();
    if n > 0 && target(mem, p, n) is Some {
        lemma_at(c, rm, mem, d, p, n);
        let r = reg_of(c, d.reg as nat);
        let k = cut(r, pos(r, target(mem, p, n)->Some_0.1 as int), n);
        assert(cto(v, k));
        lemma_cto_cls(v, k);
    }
}

// ------------------------------------------------------------------ numbers over anything

pub proof fn lemma_nok_cut(r: Reg, x: int, n: nat)
    requires
        nok(r.cells@),
    ensures
        nok(cut(r, x, n)),
{
    assert forall|i: int| 0 <= i < n implies !((#[trigger] cut(r, x, n)[i]) is K) by { let j = pos(r, x + i); if 0 <= j < r.cells@.len() { assert(!(r.cells@[j] is K)); } }
}

/// Numbers written in the middle of what is there.
pub proof fn lemma_poke(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV, n: nat, al: nat, o: nat, v: nat, z: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, d, p),
        o + z <= n,
        nok(reg_of(c, d.reg as nat).cells@),
        load(false, mem, p, n, al) is Ok,
    ensures
        store(false, mem, p, over(load(false, mem, p, n, al)->Ok_0, o, enc(v, z, None)), al) matches Ok(m2) ==> kpt(c, rm, mem, m2),
{
    let x = over(load(false, mem, p, n, al)->Ok_0, o, enc(v, z, None));
    if store(false, mem, p, x, al) is Ok && n > 0 {
        lemma_at(c, rm, mem, d, p, n);
        let (id, off) = target(mem, p, n)->Some_0;
        let ob = mem.objs[id as int];
        let k = cut(reg_of(c, d.reg as nat), 0, ob.size);
        assert(ook(c, rm, mem, reg_of(c, rm[id as int]), ob));
        lemma_enc(v, z, None);
        lemma_nok_cut(reg_of(c, d.reg as nat), 0, ob.size);
        lemma_num_over(c, rm, mem, k, ob.bytes, off + o, v, z);
        assert(over(ob.bytes, off, x) =~= over(ob.bytes, off + o, enc(v, z, None)));
        lemma_mok_bytes(c, rm, mem, store(false, mem, p, x, al)->Ok_0, id);
    }
}

} // verus!
