//! Labels of one run, the first proofs: values keep their cells under typed copies, joins and overlays (`leak_ct`), and the classes of the cells
//! meet the rule for typed copies in two runs (`leak_val::nl`).
#[allow(unused_imports)]
use crate::leak_ct::*;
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
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ cells

/// Every cell of `a` may go to the one of `b`.
pub open spec fn cup(a: Cs, b: Cs) -> bool { a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> cto1(#[trigger] a[i], b[i]) }

pub proof fn lemma_mend(l: Cs)
    ensures
        wf(mend(l)),
        jup(l, mend(l)),
{
    let k = mend(l);
    assert forall|i: int| 0 <= i < k.len() implies #[trigger] whole(k, i) by {
        if whole(l, i) {
            if let Cell::P(d, j) = l[i] {
                assert forall|q: int| 0 <= q < 8 implies #[trigger] k[i - j + q] == Cell::P(d, q as u8) by {
                    let x = i - j + q;
                    assert(l[i - j + q] == Cell::P(d, q as u8));
                    assert(x - (q as u8) == i - j);
                    assert(whole(l, x));
                }
            }
        }
    }
}

/// A word all of whose bytes have one provenance, and what it decodes to.
pub proof fn lemma_shared(bs: Seq<AB>, i: int)
    requires
        0 <= i < 8,
        dec_pv(bs) matches Some(p) && p.prov is Some,
    ensures
        bs.len() == 8 && bs[i] is By && bs[i]->By_1 == dec_pv(bs)->Some_0.prov,
{
}

/// No provenance: any place.
pub proof fn lemma_ptok_none(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV)
    requires
        p.prov is None,
    ensures
        ptok(c, rm, mem, d, p),
{
}

pub proof fn lemma_ple(c: Cert, rm: Rm, mem: Mem, a: Pd, d: Pd, p: PV)
    requires
        ptok(c, rm, mem, a, p),
        ple(a, d),
    ensures
        ptok(c, rm, mem, d, p),
{
    if let Some(Prov::Obj { id, .. }) = p.prov {
        let x = pos(reg_of(c, d.reg as nat), p.addr - mem.objs[id as int].addr);
        if pin(a, x) { lemma_pin(a, d, x); }
    }
}

pub proof fn lemma_pin(a: Pd, d: Pd, x: int)
    requires
        pin(a, x),
        ple(a, d),
    ensures
        pin(d, x),
{
    if a.hi != a.lo + 1 {
        let (s, t) = (a.st as int, d.st as int);
        let (q, r, u) = ((x - a.lo) / s, s / t, (a.lo - d.lo) / t);
        assert(x - a.lo == s * q) by { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x - a.lo, s); }
        assert(s == t * r) by { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(s, t); }
        assert(a.lo - d.lo == t * u) by { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a.lo - d.lo, t); }
        assert(x - d.lo == t * (r * q + u)) by (nonlinear_arith) requires x - a.lo == s * q, s == t * r, a.lo - d.lo == t * u;
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(r * q + u, t);
        assert((x - d.lo) % t == 0) by (nonlinear_arith) requires x - d.lo == t * (r * q + u), ((r * q + u) * t) % t == 0;
    }
}

/// **Bytes have every greater string of cells.**
pub proof fn lemma_up(c: Cert, rm: Rm, mem: Mem, a: Cs, b: Cs, bs: Seq<AB>)
    requires
        vok(c, rm, mem, a, bs),
        cup(a, b),
    ensures
        raw(c, rm, mem, b, bs),
{
    assert forall|i: int| 0 <= i < b.len() implies bok(rm, #[trigger] b[i], bs[i]) by { assert(cto1(a[i], b[i]) && bok(rm, a[i], bs[i])); }
    assert forall|w: int| #[trigger] wok(c, rm, mem, b, bs, w) by {
        if 0 <= w < b.len() && b[w] is P {
            let d = b[w]->P_0;
            let x = bs.subrange(w, w + 8);
            if full(b, w, d) && dec_pv(x) is Some && dec_pv(x)->Some_0.prov is Some {
                lemma_shared(x, 0);
                assert(b[w + 0] == Cell::P(d, 0));
                assert(cto1(a[w], b[w]) && bok(rm, a[w], bs[w]));
                assert(whole(a, w) && wok(c, rm, mem, a, bs, w));
                let e = a[w]->P_0;
                assert(full(a, w - 0, e));
                if e != d { lemma_ple(c, rm, mem, e, d, dec_pv(x)->Some_0); }
            }
        }
    }
}

/// The classes go up too.
pub proof fn lemma_cup_cls(a: Cs, b: Cs)
    requires
        cup(a, b),
    ensures
        lle(clss(a), clss(b)),
{
    assert forall|i: int| 0 <= i < a.len() implies cle(#[trigger] clss(a)[i], clss(b)[i]) by { assert(cto1(a[i], b[i])); }
}

pub proof fn lemma_raw_part(c: Cert, rm: Rm, mem: Mem, l: Cs, bs: Seq<AB>, o: nat, n: nat)
    requires
        raw(c, rm, mem, l, bs),
        o + n <= l.len(),
    ensures
        raw(c, rm, mem, csub(l, o, n), part(bs, o, n)),
{
    let (k, x) = (csub(l, o, n), part(bs, o, n));
    assert forall|i: int| 0 <= i < n implies bok(rm, #[trigger] k[i], x[i]) by { assert(bok(rm, l[o + i], bs[o + i])); }
    assert forall|w: int| #[trigger] wok(c, rm, mem, k, x, w) by {
        if 0 <= w < n && k[w] is P && full(k, w, k[w]->P_0) {
            let d = k[w]->P_0;
            assert(wok(c, rm, mem, l, bs, o + w));
            assert forall|j: int| 0 <= j < 8 implies #[trigger] l[o + w + j] == Cell::P(d, j as u8) by { assert(k[w + j] == l[o + w + j]); }
            assert(x.subrange(w, w + 8) =~= bs.subrange(o + w, o + w + 8));
        }
    }
}

/// Uninitialised bytes have any cells.
pub proof fn lemma_raw_blank(c: Cert, rm: Rm, mem: Mem, l: Cs)
    ensures
        raw(c, rm, mem, l, blank(l.len())),
{
    assert forall|w: int| #[trigger] wok(c, rm, mem, l, blank(l.len()), w) by {
        if 0 <= w && w + 8 <= l.len() { lemma_dec(blank(l.len()).subrange(w, w + 8)); assert(blank(l.len()).subrange(w, w + 8)[0] is Un); }
    }
}

/// So have numbers.
pub proof fn lemma_raw_num(c: Cert, rm: Rm, mem: Mem, l: Cs, bs: Seq<AB>)
    requires
        bs.len() == l.len(),
        nok(l),
        forall|i: int| 0 <= i < bs.len() ==> ((#[trigger] bs[i]) is By ==> bs[i]->By_1 is None),
    ensures
        raw(c, rm, mem, l, bs),
{
    assert forall|w: int| #[trigger] wok(c, rm, mem, l, bs, w) by {
        if 0 <= w && w + 8 <= l.len() { let x = bs.subrange(w, w + 8); if dec_pv(x) is Some && dec_pv(x)->Some_0.prov is Some { lemma_shared(x, 0); } }
    }
}

/// Byte `j` of the word from `w` of `xv` laid over `xa`: its cell.
spec fn put_at(a: Cs, o: nat, v: Cs, w: int, j: int, d: Pd) -> bool { let (i, x) = (w + j, Cell::P(d, j as u8)); if o <= i < o + v.len() { v[i - o] == x } else { a[i] == x } }

proof fn lemma_put_word(c: Cert, rm: Rm, mem: Mem, a: Cs, xa: Seq<AB>, o: nat, v: Cs, xv: Seq<AB>, w: int, d: Pd)
    requires
        raw(c, rm, mem, a, xa),
        vok(c, rm, mem, v, xv),
        o + v.len() <= a.len(),
        0 <= w && w + 8 <= a.len(),
        forall|j: int| 0 <= j < 8 ==> #[trigger] put_at(a, o, v, w, j, d),
    ensures
        dec_pv(over(xa, o, xv).subrange(w, w + 8)) matches Some(p) ==> ptok(c, rm, mem, d, p),
{
    let y = over(xa, o, xv).subrange(w, w + 8);
    assert(put_at(a, o, v, w, 0, d));
    if exists|j: int| 0 <= j < 8 && o <= #[trigger] (w + j) < o + v.len() {
        let j = choose|j: int| 0 <= j < 8 && o <= #[trigger] (w + j) < o + v.len();
        assert(put_at(a, o, v, w, j, d));
        assert(whole(v, w + j - o));
        assert(full(v, w - o, d));
        assert(v[w - o + 0] == Cell::P(d, 0));
        assert(wok(c, rm, mem, v, xv, w - o));
        assert(xv.subrange(w - o, w - o + 8) =~= y);
    } else {
        assert forall|j: int| 0 <= j < 8 implies #[trigger] a[w + j] == Cell::P(d, j as u8) && xa.subrange(w, w + 8)[j] == y[j] by {
            let i = w + j;
            assert(!(o <= i < o + v.len()));
            assert(put_at(a, o, v, w, j, d));
        }
        assert(full(a, w, d));
        assert(wok(c, rm, mem, a, xa, w));
        assert forall|j: int| 0 <= j < 8 implies xa.subrange(w, w + 8)[j] == y[j] by { assert(a[w + j] == Cell::P(d, j as u8)); }
        assert(xa.subrange(w, w + 8) =~= y);
    }
}

/// `xv` laid over `xa`: the cells of both, joined.
pub proof fn lemma_put(c: Cert, rm: Rm, mem: Mem, a: Cs, xa: Seq<AB>, o: nat, v: Cs, xv: Seq<AB>)
    requires
        raw(c, rm, mem, a, xa),
        vok(c, rm, mem, v, xv),
        o + v.len() <= a.len(),
    ensures
        raw(c, rm, mem, cput(a, o, v), over(xa, o, xv)),
{
    let (k, x) = (cput(a, o, v), over(xa, o, xv));
    assert forall|i: int| 0 <= i < k.len() implies bok(rm, #[trigger] k[i], x[i]) by {
        if o <= i < o + v.len() { assert(bok(rm, v[i - o], xv[i - o])); } else { assert(bok(rm, a[i], xa[i])); }
    }
    assert forall|w: int| #[trigger] wok(c, rm, mem, k, x, w) by {
        if 0 <= w < k.len() && k[w] is P && full(k, w, k[w]->P_0) {
            let d = k[w]->P_0;
            let y = x.subrange(w, w + 8);
            if dec_pv(y) is Some && dec_pv(y)->Some_0.prov is Some {
                assert forall|j: int| 0 <= j < 8 implies #[trigger] put_at(a, o, v, w, j, d) by {
                    let i = w + j;
                    lemma_shared(y, j);
                    assert(y[j] == x[i]);
                    assert(k[w + j] == Cell::P(d, j as u8));
                    if o <= i < o + v.len() { assert(bok(rm, v[i - o], xv[i - o])); } else { assert(bok(rm, a[i], xa[i])); }
                }
                lemma_put_word(c, rm, mem, a, xa, o, v, xv, w, d);
            }
        }
    }
}

// ------------------------------------------------------------------ typed copies

pub proof fn lemma_enc_pv_word(c: Cert, rm: Rm, mem: Mem, l: Cs, bs: Seq<AB>)
    requires
        raw(c, rm, mem, l, bs),
        l.len() == 8,
        dec_pv(bs) is Some,
    ensures
        vok(c, rm, mem, tword(l), enc_pv(dec_pv(bs)->Some_0)),
{
    let (p, k) = (dec_pv(bs)->Some_0, tword(l));
    let x = enc_pv(p);
    lemma_dec(bs);
    lemma_enc(p.addr, 8, p.prov);
    assert(bs.subrange(0, 8) =~= bs && x.subrange(0, 8) =~= x);
    if p.prov is Some { assert forall|i: int| 0 <= i < 8 implies (#[trigger] bs[i]) is By && bs[i]->By_1 == p.prov by { lemma_shared(bs, i); } }
    if alnn(l) || pubw(l) || !(l[0] is P && l == pw(l[0]->P_0)) {
        if p.prov is Some { assert(bok(rm, l[0], bs[0]) && bok(rm, l[1], bs[1])); }
        assert(wf(k));
        assert forall|w: int| #[trigger] wok(c, rm, mem, k, x, w) by { }
        assert forall|i: int| 0 <= i < 8 implies bok(rm, #[trigger] k[i], x[i]) by { }
    } else {
        let d = l[0]->P_0;
        assert(d.reg != 0) by { if d.reg == 0 { assert(pw(d)[0] is W); } }
        assert(forall|j: int| 0 <= j < 8 ==> #[trigger] l[j] == Cell::P(d, j as u8));
        assert(full(l, 0, d));
        assert(wok(c, rm, mem, l, bs, 0));
        assert forall|i: int| 0 <= i < 8 implies #[trigger] whole(k, i) by { assert(i - (i as u8) == 0); }
        assert forall|w: int| #[trigger] wok(c, rm, mem, k, x, w) by { if 0 <= w < 8 && full(k, w, d) { assert(w == 0); } }
    }
}

/// The rule for a word in two runs.
pub proof fn lemma_tword_cls(l: Cs)
    requires
        l.len() == 8,
    ensures
        word_le(clss(l), clss(tword(l))),
        tword(l).len() == 8,
{
    let k = tword(l);
    if alnn(l) { assert(alln(clss(l))); }
    else if pubw(l) { assert(pb(clss(l)) && non(clss(k))); }
    else if l[0] is P && l == pw(l[0]->P_0) {
        assert forall|i: int| 0 <= i < 8 implies clss(l)[i] is D by { }
        assert(pb(clss(l)) && non(clss(k)));
    } else { assert(alls(clss(k))); }
}

pub proof fn lemma_vok_cat(c: Cert, rm: Rm, mem: Mem, a: Cs, b: Cs, x: Seq<AB>, y: Seq<AB>)
    requires
        vok(c, rm, mem, a, x),
        vok(c, rm, mem, b, y),
    ensures
        vok(c, rm, mem, a + b, x + y),
{
    let (l, z, n) = (a + b, x + y, a.len());
    assert forall|i: int| 0 <= i < l.len() implies #[trigger] whole(l, i) && bok(rm, l[i], z[i]) by {
        if i < n {
            assert(whole(a, i) && bok(rm, a[i], x[i]));
            if let Cell::P(d, k) = a[i] { assert forall|j: int| 0 <= j < 8 implies #[trigger] l[i - k + j] == Cell::P(d, j as u8) by { assert(a[i - k + j] == Cell::P(d, j as u8)); } }
        } else {
            assert(whole(b, i - n) && bok(rm, b[i - n], y[i - n]));
            if let Cell::P(d, k) = b[i - n] { assert forall|j: int| 0 <= j < 8 implies #[trigger] l[i - k + j] == Cell::P(d, j as u8) by { assert(b[i - n - k + j] == Cell::P(d, j as u8)); } }
        }
    }
    assert forall|w: int| #[trigger] wok(c, rm, mem, l, z, w) by {
        if 0 <= w < l.len() && l[w] is P && full(l, w, l[w]->P_0) {
            let d = l[w]->P_0;
            assert(l[w + 0] == Cell::P(d, 0));
            if w < n {
                assert(whole(a, w));
                assert(full(a, w - 0, d));
                assert(wok(c, rm, mem, a, x, w));
                assert(x.subrange(w, w + 8) =~= z.subrange(w, w + 8));
            } else {
                assert(whole(b, w - n));
                assert(full(b, w - n - 0, d));
                assert(wok(c, rm, mem, b, y, w - n));
                assert(y.subrange(w - n, w - n + 8) =~= z.subrange(w, w + 8));
            }
        }
    }
}

/// `b` is `a` joined with more.
pub open spec fn jup(a: Cs, b: Cs) -> bool { a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> up1(#[trigger] a[i], b[i]) }

/// `b` is above `a`.
pub open spec fn up1(a: Cell, b: Cell) -> bool { isn(a) && !(b is K) || b is S || a == b }

pub proof fn lemma_jup(c: Cert, rm: Rm, mem: Mem, a: Cs, b: Cs, bs: Seq<AB>)
    requires
        raw(c, rm, mem, a, bs),
        jup(a, b),
    ensures
        raw(c, rm, mem, b, bs),
{
    assert forall|i: int| 0 <= i < b.len() implies bok(rm, #[trigger] b[i], bs[i]) by { assert(bok(rm, a[i], bs[i])); }
    assert forall|w: int| #[trigger] wok(c, rm, mem, b, bs, w) by {
        if 0 <= w < b.len() && b[w] is P && full(b, w, b[w]->P_0) {
            let d = b[w]->P_0;
            let x = bs.subrange(w, w + 8);
            if dec_pv(x) is Some && dec_pv(x)->Some_0.prov is Some {
                assert forall|j: int| 0 <= j < 8 implies #[trigger] a[w + j] == Cell::P(d, j as u8) by {
                    lemma_shared(x, j);
                    assert(b[w + j] == Cell::P(d, j as u8));
                    assert(bok(rm, a[w + j], bs[w + j]));
                }
                assert(a[w + 0] == Cell::P(d, 0));
                assert(wok(c, rm, mem, a, bs, w));
            }
        }
    }
}

pub proof fn lemma_jup_cls(a: Cs, b: Cs)
    requires
        jup(a, b),
    ensures
        lle(clss(a), clss(b)),
{
    assert forall|i: int| 0 <= i < a.len() implies cle(#[trigger] clss(a)[i], clss(b)[i]) by { assert(up1(a[i], b[i])); }
}

pub proof fn lemma_mended(c: Cert, rm: Rm, mem: Mem, l: Cs, bs: Seq<AB>)
    requires
        raw(c, rm, mem, l, bs),
    ensures
        vok(c, rm, mem, mend(l), bs),
{
    lemma_mend(l);
    lemma_jup(c, rm, mem, l, mend(l), bs);
}

/// Numbers written over any cells.
pub proof fn lemma_num_over(c: Cert, rm: Rm, mem: Mem, l: Cs, bs: Seq<AB>, o: nat, v: nat, n: nat)
    requires
        raw(c, rm, mem, l, bs),
        nok(l),
    ensures
        raw(c, rm, mem, l, over(bs, o, enc(v, n, None))),
{
    let e = enc(v, n, None);
    let x = over(bs, o, e);
    lemma_enc(v, n, None);
    assert forall|i: int| 0 <= i < l.len() implies bok(rm, #[trigger] l[i], x[i]) by { assert(bok(rm, l[i], bs[i])); }
    assert forall|w: int| #[trigger] wok(c, rm, mem, l, x, w) by {
        if 0 <= w && w + 8 <= l.len() {
            let y = x.subrange(w, w + 8);
            if dec_pv(y) is Some && dec_pv(y)->Some_0.prov is Some {
                assert forall|j: int| 0 <= j < 8 implies #[trigger] bs.subrange(w, w + 8)[j] == y[j] by { lemma_shared(y, j); assert(y[j] == x[w + j]); }
                assert(bs.subrange(w, w + 8) =~= y);
                assert(wok(c, rm, mem, l, bs, w));
            }
        }
    }
}

// ------------------------------------------------------------------ the rule of two runs, upwards

pub proof fn lemma_nl_up(m: MirCrate, t: Ty, l: Seq<Cb>, k: Seq<Cb>, k2: Seq<Cb>, fuel: nat)
    requires
        nl(m, t, l, k, fuel),
        lle(k, k2),
    ensures
        nl(m, t, l, k2, fuel),
    decreases fuel, 0nat, 0nat,
{
    if fuel > 0 && szal(m, t) is Some && szal(m, t)->Some_0.0 == l.len() && rigid(m, t) is Some {
        let f = (fuel - 1) as nat;
        if prim(m, t) is Some { if !pb(l) { assert(alls(k2)) by { assert forall|i: int| 0 <= i < k2.len() implies (#[trigger] k2[i]) is S by { assert(k[i] is S && cle(k[i], k2[i])); } } } } else {
            match rigid(m, t)->Some_0 {
                RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) | RigidTy::FnPtr(_) => { lemma_word_up(l, k, k2, 0); if l.len() == 16 { lemma_word_up(l, k, k2, 8); } },
                RigidTy::Pat(base, _) => lemma_nl_up(m, base, l, k, k2, f),
                RigidTy::Array(_, _) => if let (Some((e, z)), Some(c)) = (elem(m, t), arr_len(m, t)) { lemma_nl_elems_up(m, e, z, l, k, k2, f, c); },
                RigidTy::Tuple(_) | RigidTy::Closure(_, _) => if let (Some(ts), Some(os)) = (fld_tys(m, t, 0), offs_of(layout(m, t)->Some_0.fields)) {
                    if ts.len() == os.len() { lemma_nl_flds_up(m, ts, os, l, k, k2, f, ts.len()); }
                },
                RigidTy::Adt(_, _) => if let Some(row) = adt_row(m, t) {
                    if row.kind is Union {
                        assert forall|i: int| 0 <= i < l.len() implies cle(#[trigger] l[i], k2[i]) by { assert(cle(l[i], k[i]) && cle(k[i], k2[i])); }
                    } else {
                        assert forall|v: nat| v < row.variants@.len() implies match (#[trigger] fld_tys(m, t, v), var_offs(layout(m, t)->Some_0, v)) {
                            (Some(ts), Some(os)) => ts.len() == os.len() ==> nl_flds(m, ts, os, l, k2, f, ts.len()),
                            _ => true,
                        } by {
                            if let (Some(ts), Some(os)) = (fld_tys(m, t, v), var_offs(layout(m, t)->Some_0, v)) { if ts.len() == os.len() { lemma_nl_flds_up(m, ts, os, l, k, k2, f, ts.len()); } }
                        }
                    }
                },
                _ => {},
            }
        }
    }
}

proof fn lemma_word_up(l: Seq<Cb>, k: Seq<Cb>, k2: Seq<Cb>, w: nat)
    requires
        word_to(l, k, w),
        lle(k, k2),
    ensures
        word_to(l, k2, w),
{
    if w + 8 <= k.len() && w + 8 <= l.len() {
        let (a, b) = (cpart(k, w, 8), cpart(k2, w, 8));
        assert forall|i: int| 0 <= i < 8 implies cle(#[trigger] a[i], b[i]) by { assert(cle(k[w + i], k2[w + i])); }
        if alls(a) { assert forall|i: int| 0 <= i < 8 implies (#[trigger] b[i]) is S by { assert(a[i] is S && cle(a[i], b[i])); } }
        if non(a) { assert forall|i: int| 0 <= i < 8 implies !((#[trigger] b[i]) is N) by { assert(!(a[i] is N) && cle(a[i], b[i])); } }
    }
}

pub proof fn lemma_lle_part(k: Seq<Cb>, k2: Seq<Cb>, o: nat, z: nat)
    requires
        lle(k, k2),
        o + z <= k.len(),
    ensures
        lle(cpart(k, o, z), cpart(k2, o, z)),
{
    assert forall|i: int| 0 <= i < z implies cle(#[trigger] cpart(k, o, z)[i], cpart(k2, o, z)[i]) by { assert(cle(k[o + i], k2[o + i])); }
}

pub proof fn lemma_nl_flds_up(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, l: Seq<Cb>, k: Seq<Cb>, k2: Seq<Cb>, fuel: nat, n: nat)
    requires
        nl_flds(m, ts, os, l, k, fuel, n),
        l.len() == k.len(),
        lle(k, k2),
    ensures
        nl_flds(m, ts, os, l, k2, fuel, n),
    decreases fuel, 1nat, n,
{
    if 0 < n <= ts.len() {
        lemma_nl_flds_up(m, ts, os, l, k, k2, fuel, (n - 1) as nat);
        if let (Some(o), Some((z, _))) = (off_at(os, (n - 1) as nat), szal(m, ts[n - 1])) {
            if o + z <= l.len() { lemma_lle_part(k, k2, o, z); lemma_nl_up(m, ts[n - 1], cpart(l, o, z), cpart(k, o, z), cpart(k2, o, z), fuel); }
        }
    }
}

proof fn lemma_nl_elems_up(m: MirCrate, e: Ty, z: nat, l: Seq<Cb>, k: Seq<Cb>, k2: Seq<Cb>, fuel: nat, n: nat)
    requires
        nl_elems(m, e, z, l, k, fuel, n),
        l.len() == k.len(),
        lle(k, k2),
    ensures
        nl_elems(m, e, z, l, k2, fuel, n),
    decreases fuel, 1nat, n,
{
    if n > 0 {
        lemma_nl_elems_up(m, e, z, l, k, k2, fuel, (n - 1) as nat);
        if n * z <= l.len() {
            let o = ((n - 1) * z) as nat;
            assert(o + z == n * z) by (nonlinear_arith) requires n > 0, o == ((n - 1) * z) as nat;
            lemma_lle_part(k, k2, o, z);
            lemma_nl_up(m, e, cpart(l, o, z), cpart(k, o, z), cpart(k2, o, z), fuel);
        }
    }
}

// ------------------------------------------------------------------ typed copies

/// What a typed copy owes: `v` are the cells of what it gives.
pub open spec fn tok(c: Cert, rm: Rm, mem: Mem, m: MirCrate, t: Ty, l: Cs, v: Cs, r: Result<Seq<AB>, Er>, fuel: nat) -> bool {
    v.len() == l.len() && wf(v) && nl(m, t, clss(l), clss(v), fuel) && (r matches Ok(x) ==> vok(c, rm, mem, v, x))
}

proof fn lemma_any(c: Cert, rm: Rm, mem: Mem, l: Cs)
    ensures
        wf(fill(Cell::S, l.len())),
        alls(clss(fill(Cell::S, l.len()))),
        forall|x: Seq<AB>| x.len() == l.len() ==> #[trigger] vok(c, rm, mem, fill(Cell::S, l.len()), x),
{
    let k = fill(Cell::S, l.len());
    assert forall|x: Seq<AB>| x.len() == l.len() implies #[trigger] vok(c, rm, mem, k, x) by { assert forall|w: int| #[trigger] wok(c, rm, mem, k, x, w) by { } }
}

pub proof fn lemma_part_cls(l: Cs, o: nat, z: nat)
    requires
        o + z <= l.len(),
    ensures
        clss(csub(l, o, z)) == cpart(clss(l), o, z),
{
    assert(clss(csub(l, o, z)) =~= cpart(clss(l), o, z));
}

/// A number decoded and encoded again: its bytes.
pub proof fn lemma_same_num(s: Seq<AB>)
    ensures
        dec(s) matches Some(v) ==> enc(v, s.len(), None).len() == s.len() && forall|i: int| 0 <= i < s.len() ==> s[i] is By && #[trigger] enc(v, s.len(), None)[i] == AB::By(s[i]->By_0, None),
    decreases s.len(),
{
    if s.len() > 0 && dec(s) is Some {
        let t = s.drop_first();
        lemma_same_num(t);
        let (x, r, v) = (s[0]->By_0, dec(t)->Some_0, dec(s)->Some_0);
        assert(v % 256 == x && v / 256 == r) by (nonlinear_arith) requires v == x as nat + 256 * r, x < 256;
        assert forall|i: int| 0 <= i < s.len() implies s[i] is By && #[trigger] enc(v, s.len(), None)[i] == AB::By(s[i]->By_0, None) by {
            if i > 0 { assert(enc(r, t.len(), None)[i - 1] == AB::By(t[i - 1]->By_0, None) && t[i - 1] == s[i]); }
        }
    }
}

proof fn lemma_tc_int(c: Cert, rm: Rm, mem: Mem, m: MirCrate, t: Ty, l: Cs, bs: Seq<AB>, fuel: nat)
    requires
        raw(c, rm, mem, l, bs),
        fuel > 0,
        prim(m, t) is Some,
        szal(m, t) matches Some((n, _)) && n == l.len(),
        rigid(m, t) is Some,
    ensures
        tok(c, rm, mem, m, t, l, tint(l), norm(m, t, bs, fuel), fuel),
{
    let k = tint(l);
    if nos(l) { assert(pb(clss(l))); } else { assert(alls(clss(k))); }
    if let Ok(x) = norm(m, t, bs, fuel) {
        if allk(l) {
            lemma_same_num(bs);
            assert forall|i: int| 0 <= i < l.len() implies bok(rm, #[trigger] k[i], x[i]) by { assert(bok(rm, l[i], bs[i])); }
            assert(forall|w: int| #[trigger] wok(c, rm, mem, k, x, w));
        } else {
            lemma_enc(dec(bs)->Some_0, l.len(), None);
            lemma_raw_num(c, rm, mem, k, x);
        }
    }
}

proof fn lemma_tc_ptr(c: Cert, rm: Rm, mem: Mem, m: MirCrate, t: Ty, l: Cs, bs: Seq<AB>, fuel: nat)
    requires
        raw(c, rm, mem, l, bs),
        fuel > 0,
        prim(m, t) is None,
        szal(m, t) matches Some((n, _)) && n == l.len(),
        rigid(m, t) matches Some(r) && is_ptr(r),
    ensures
        tc(m, t, l, fuel) matches Some(v) && tok(c, rm, mem, m, t, l, v, norm(m, t, bs, fuel), fuel),
{
    let n = l.len();
    let v = tc(m, t, l, fuel)->Some_0;
    if n == 8 {
        lemma_tword_cls(l);
        assert(cpart(clss(l), 0, 8) =~= clss(l) && cpart(clss(v), 0, 8) =~= clss(v));
        assert(part(bs, 0, 8) =~= bs);
        if dec_pv(bs) is Some { lemma_enc_pv_word(c, rm, mem, l, bs); }
        lemma_tword_wf(l);
    } else if n == 16 {
        let (a, b) = (csub(l, 0, 8), csub(l, 8, 8));
        lemma_tword_cls(a);
        lemma_tword_cls(b);
        lemma_part_cls(l, 0, 8);
        lemma_part_cls(l, 8, 8);
        assert(cpart(clss(v), 0, 8) =~= clss(tword(a)));
        assert(cpart(clss(v), 8, 8) =~= clss(tword(b)));
        lemma_raw_part(c, rm, mem, l, bs, 0, 8);
        lemma_raw_part(c, rm, mem, l, bs, 8, 8);
        lemma_tword_wf(a);
        lemma_tword_wf(b);
        lemma_wf_cat(tword(a), tword(b));
        if dec_pv(part(bs, 0, 8)) is Some && dec_pv(part(bs, 8, 8)) is Some {
            lemma_enc_pv_word(c, rm, mem, a, part(bs, 0, 8));
            lemma_enc_pv_word(c, rm, mem, b, part(bs, 8, 8));
            lemma_vok_cat(c, rm, mem, tword(a), tword(b), enc_pv(dec_pv(part(bs, 0, 8))->Some_0), enc_pv(dec_pv(part(bs, 8, 8))->Some_0));
        }
        if rigid(m, t)->Some_0 is FnPtr { assert(dec_pv(bs) is None); }
    } else {
        lemma_any(c, rm, mem, l);
        assert(norm(m, t, bs, fuel) is Err);
        assert(forall|w: nat| w + 8 <= n ==> alls(#[trigger] cpart(clss(v), w, 8)));
    }
}

proof fn lemma_tword_wf(l: Cs)
    requires
        l.len() == 8,
    ensures
        wf(tword(l)),
{
    let k = tword(l);
    if !alnn(l) && !pubw(l) && l[0] is P && l == pw(l[0]->P_0) {
        let d = l[0]->P_0;
        assert(d.reg != 0) by { if d.reg == 0 { assert(pw(d)[0] is W); } }
        assert(full(k, 0, d)) by { assert forall|j: int| 0 <= j < 8 implies #[trigger] k[0 + j] == Cell::P(d, j as u8) by { } }
        assert forall|i: int| 0 <= i < 8 implies #[trigger] whole(k, i) by { assert(i - (i as u8) == 0); }
    }
}

proof fn lemma_wf_cat(a: Cs, b: Cs)
    requires
        wf(a),
        wf(b),
    ensures
        wf(a + b),
{
    let (l, n) = (a + b, a.len());
    assert forall|i: int| 0 <= i < l.len() implies #[trigger] whole(l, i) by {
        if i < n {
            assert(whole(a, i));
            if let Cell::P(d, k) = a[i] { assert forall|j: int| 0 <= j < 8 implies #[trigger] l[i - k + j] == Cell::P(d, j as u8) by { assert(a[i - k + j] == Cell::P(d, j as u8)); } }
        } else {
            assert(whole(b, i - n));
            if let Cell::P(d, k) = b[i - n] { assert forall|j: int| 0 <= j < 8 implies #[trigger] l[i - k + j] == Cell::P(d, j as u8) by { assert(b[i - n - k + j] == Cell::P(d, j as u8)); } }
        }
    }
}

/// **A typed copy**: the result has the cells `tc` says, and they meet the rule for two runs.
pub proof fn lemma_tc(c: Cert, rm: Rm, mem: Mem, m: MirCrate, t: Ty, l: Cs, bs: Seq<AB>, fuel: nat)
    requires
        raw(c, rm, mem, l, bs),
    ensures
        tc(m, t, l, fuel) matches Some(v) ==> tok(c, rm, mem, m, t, l, v, norm(m, t, bs, fuel), fuel),
    decreases fuel, 0nat, 0nat,
{
    lemma_any(c, rm, mem, l);
    if fuel > 0 && szal(m, t) is Some && szal(m, t)->Some_0.0 == l.len() && rigid(m, t) is Some && tc(m, t, l, fuel) is Some {
        let f = (fuel - 1) as nat;
        let r = rigid(m, t)->Some_0;
        let v = tc(m, t, l, fuel)->Some_0;
        if prim(m, t) is Some { lemma_tc_int(c, rm, mem, m, t, l, bs, fuel); } else {
            match r {
                RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) | RigidTy::FnPtr(_) => lemma_tc_ptr(c, rm, mem, m, t, l, bs, fuel),
                RigidTy::Pat(base, _) => lemma_tc(c, rm, mem, m, base, l, bs, f),
                RigidTy::Array(_, _) => if let (Some((e, z)), Some(k)) = (elem(m, t), arr_len(m, t)) {
                    lemma_tc_elems(c, rm, mem, m, e, z, l, bs, f, k);
                    let a = tc_elems(m, e, z, l, f, k)->Some_0;
                    lemma_mend(a);
                    lemma_jup_cls(a, mend(a));
                    lemma_nl_elems_up(m, e, z, clss(l), clss(a), clss(v), f, k);
                    if let Ok(x) = norm(m, t, bs, fuel) { lemma_mended(c, rm, mem, a, x); }
                },
                RigidTy::Tuple(_) | RigidTy::Closure(_, _) => if let (Some(ts), Some(os)) = (fld_tys(m, t, 0), offs_of(layout(m, t)->Some_0.fields)) {
                    if ts.len() == os.len() {
                        lemma_tc_flds(c, rm, mem, m, ts, os, l, bs, f, ts.len());
                        let a = tc_flds(m, ts, os, l, f, ts.len())->Some_0;
                        lemma_mend(a);
                        lemma_jup_cls(a, mend(a));
                        lemma_nl_flds_up(m, ts, os, clss(l), clss(a), clss(v), f, ts.len());
                        if let Ok(x) = norm(m, t, bs, fuel) { lemma_mended(c, rm, mem, a, x); }
                    }
                },
                RigidTy::Adt(_, _) => if adt_row(m, t) is Some { lemma_tc_adt(c, rm, mem, m, t, l, bs, fuel); },
                _ => {},
            }
        }
    }
}

proof fn lemma_tc_adt(c: Cert, rm: Rm, mem: Mem, m: MirCrate, t: Ty, l: Cs, bs: Seq<AB>, fuel: nat)
    requires
        raw(c, rm, mem, l, bs),
        fuel > 0,
        prim(m, t) is None,
        szal(m, t) matches Some((n, _)) && n == l.len(),
        rigid(m, t) matches Some(r) && r is Adt,
        adt_row(m, t) is Some,
        tc(m, t, l, fuel) is Some,
    ensures
        tok(c, rm, mem, m, t, l, tc(m, t, l, fuel)->Some_0, norm(m, t, bs, fuel), fuel),
    decreases (fuel - 1) as nat, 3nat, 0nat,
{
    let f = (fuel - 1) as nat;
    let row = adt_row(m, t)->Some_0;
    let v = tc(m, t, l, fuel)->Some_0;
    if row.kind is Union {
        lemma_mended(c, rm, mem, l, bs);
        lemma_mend(l);
        lemma_jup_cls(l, v);
    } else {
        let n = row.variants@.len();
        lemma_tc_vars(c, rm, mem, m, t, l, bs, f, n);
        let a = tc_vars(m, t, l, f, n)->Some_0;
        lemma_mend(a);
        lemma_jup_cls(a, v);
        assert(tag_pub(m, t, clss(l))) by {
            if let Some(y) = layout(m, t) { if let Some((off, z, _)) = tag_at(y) { if off + z <= l.len() { lemma_part_cls(l, off, z); assert(pb(clss(csub(l, off, z)))); } } }
        }
        assert forall|j: nat| j < n implies match (#[trigger] fld_tys(m, t, j), var_offs(layout(m, t)->Some_0, j)) {
            (Some(ts), Some(os)) => ts.len() == os.len() ==> nl_flds(m, ts, os, clss(l), clss(v), f, ts.len()),
            _ => true,
        } by {
            if let (Some(ts), Some(os)) = (fld_tys(m, t, j), var_offs(layout(m, t)->Some_0, j)) { if ts.len() == os.len() {
                assert(vars_at(c, rm, mem, m, t, l, bs, f, a, j));
                lemma_nl_flds_up(m, ts, os, clss(l), clss(a), clss(v), f, ts.len());
            } }
        }
        if let Ok(x) = norm(m, t, bs, fuel) {
            let j = active(m, t, bs)->Ok_0;
            assert(j < n) by { lemma_active_in(m, t, bs); }
            assert(vars_at(c, rm, mem, m, t, l, bs, f, a, j));
            let (ts, os) = (fld_tys(m, t, j)->Some_0, var_offs(layout(m, t)->Some_0, j)->Some_0);
            let y = norm_flds(m, ts, os, bs, f, ts.len())->Ok_0;
            lemma_nok_vars(m, t, l, (fuel - 1) as nat, adt_row(m, t)->Some_0.variants@.len());
            if let Ok(Some((off, z, w))) = tag_of(m, t, j) { lemma_num_over(c, rm, mem, a, y, off, w, z); }
            assert(raw(c, rm, mem, a, x));
            lemma_mended(c, rm, mem, a, x);
        }
    }
}

/// A join with cells that take any number takes any number.
pub proof fn lemma_nok_join(a: Cs, b: Cs)
    requires
        nok(a),
    ensures
        nok(cjoins(a, b)),
{
    assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] cjoins(a, b)[i]) is K) by { assert(!(a[i] is K)); }
}

proof fn lemma_nok_vars(m: MirCrate, t: Ty, l: Cs, f: nat, n: nat)
    ensures
        tc_vars(m, t, l, f, n) matches Some(a) ==> nok(a),
    decreases n,
{
    if n > 0 {
        let v = (n - 1) as nat;
        lemma_nok_vars(m, t, l, f, v);
        if let (Some(a), Some(ts), Some(os)) = (tc_vars(m, t, l, f, v), fld_tys(m, t, v), var_offs(layout(m, t)->Some_0, v)) {
            if ts.len() == os.len() { if let Some(b) = tc_flds(m, ts, os, l, f, ts.len()) { lemma_nok_join(a, b); } }
        }
    }
}

proof fn lemma_active_in(m: MirCrate, t: Ty, bs: Seq<AB>)
    ensures
        active(m, t, bs) matches Ok(j) ==> (adt_row(m, t) matches Some(row) && j < row.variants@.len()),
{
}

/// Variant `j`, in the join `a`.
spec fn vars_at(c: Cert, rm: Rm, mem: Mem, m: MirCrate, t: Ty, l: Cs, bs: Seq<AB>, f: nat, a: Cs, j: nat) -> bool {
    match (fld_tys(m, t, j), var_offs(layout(m, t)->Some_0, j)) {
        (Some(ts), Some(os)) => ts.len() == os.len() ==> nl_flds(m, ts, os, clss(l), clss(a), f, ts.len()) && (norm_flds(m, ts, os, bs, f, ts.len()) matches Ok(x) ==> raw(c, rm, mem, a, x)),
        _ => true,
    }
}

proof fn lemma_vars_up(c: Cert, rm: Rm, mem: Mem, m: MirCrate, t: Ty, l: Cs, bs: Seq<AB>, f: nat, a: Cs, b: Cs, j: nat)
    requires
        vars_at(c, rm, mem, m, t, l, bs, f, a, j),
        jup(a, b),
        a.len() == l.len(),
    ensures
        vars_at(c, rm, mem, m, t, l, bs, f, b, j),
{
    if let (Some(ts), Some(os)) = (fld_tys(m, t, j), var_offs(layout(m, t)->Some_0, j)) { if ts.len() == os.len() {
        lemma_jup_cls(a, b);
        lemma_nl_flds_up(m, ts, os, clss(l), clss(a), clss(b), f, ts.len());
        if let Ok(x) = norm_flds(m, ts, os, bs, f, ts.len()) { lemma_jup(c, rm, mem, a, b, x); }
    } }
}

proof fn lemma_tc_vars(c: Cert, rm: Rm, mem: Mem, m: MirCrate, t: Ty, l: Cs, bs: Seq<AB>, fuel: nat, n: nat)
    requires
        raw(c, rm, mem, l, bs),
    ensures
        tc_vars(m, t, l, fuel, n) matches Some(a) ==> a.len() == l.len() && forall|j: nat| j < n ==> #[trigger] vars_at(c, rm, mem, m, t, l, bs, fuel, a, j),
    decreases fuel, 2nat, n,
{
    if n > 0 && tc_vars(m, t, l, fuel, n) is Some {
        let v = (n - 1) as nat;
        lemma_tc_vars(c, rm, mem, m, t, l, bs, fuel, v);
        let a = tc_vars(m, t, l, fuel, v)->Some_0;
        let z = tc_vars(m, t, l, fuel, n)->Some_0;
        if let (Some(ts), Some(os)) = (fld_tys(m, t, v), var_offs(layout(m, t)->Some_0, v)) { if ts.len() == os.len() {
            lemma_tc_flds(c, rm, mem, m, ts, os, l, bs, fuel, ts.len());
            let b = tc_flds(m, ts, os, l, fuel, ts.len())->Some_0;
            assert(jup(a, z) && jup(b, z));
            assert(vars_at(c, rm, mem, m, t, l, bs, fuel, b, v));
            lemma_vars_up(c, rm, mem, m, t, l, bs, fuel, b, z, v);
            assert forall|j: nat| j < n implies #[trigger] vars_at(c, rm, mem, m, t, l, bs, fuel, z, j) by { if j < v { assert(vars_at(c, rm, mem, m, t, l, bs, fuel, a, j)); lemma_vars_up(c, rm, mem, m, t, l, bs, fuel, a, z, j); } }
        } }
    }
}

proof fn lemma_tc_flds(c: Cert, rm: Rm, mem: Mem, m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, l: Cs, bs: Seq<AB>, fuel: nat, n: nat)
    requires
        raw(c, rm, mem, l, bs),
    ensures
        tc_flds(m, ts, os, l, fuel, n) matches Some(a) ==> a.len() == l.len() && nl_flds(m, ts, os, clss(l), clss(a), fuel, n)
            && (norm_flds(m, ts, os, bs, fuel, n) matches Ok(x) ==> raw(c, rm, mem, a, x)),
    decreases fuel, 1nat, n,
{
    lemma_raw_blank(c, rm, mem, fill(Cell::N, l.len()));
    if 0 < n <= ts.len() && tc_flds(m, ts, os, l, fuel, n) is Some {
        let i = (n - 1) as nat;
        lemma_tc_flds(c, rm, mem, m, ts, os, l, bs, fuel, i);
        let (a, z) = (tc_flds(m, ts, os, l, fuel, i)->Some_0, tc_flds(m, ts, os, l, fuel, n)->Some_0);
        if let (Some(o), Some((k, _))) = (off_at(os, i), szal(m, ts[i as int])) { if o + k <= l.len() {
            lemma_raw_part(c, rm, mem, l, bs, o, k);
            lemma_tc(c, rm, mem, m, ts[i as int], csub(l, o, k), part(bs, o, k), fuel);
            let v = tc(m, ts[i as int], csub(l, o, k), fuel)->Some_0;
            lemma_put_nl(c, rm, mem, m, ts[i as int], l, a, o, v, k, fuel);
            lemma_nl_flds_up(m, ts, os, clss(l), clss(a), clss(z), fuel, i);
            if let (Ok(xa), Ok(xv)) = (norm_flds(m, ts, os, bs, fuel, i), norm(m, ts[i as int], part(bs, o, k), fuel)) { lemma_put(c, rm, mem, a, xa, o, v, xv); }
        } }
    }
}

/// The rule for the part that was put, and for the rest.
proof fn lemma_put_nl(c: Cert, rm: Rm, mem: Mem, m: MirCrate, t: Ty, l: Cs, a: Cs, o: nat, v: Cs, k: nat, fuel: nat)
    requires
        a.len() == l.len() && v.len() == k && o + k <= l.len(),
        nl(m, t, clss(csub(l, o, k)), clss(v), fuel),
    ensures
        nl(m, t, cpart(clss(l), o, k), cpart(clss(cput(a, o, v)), o, k), fuel),
        lle(clss(a), clss(cput(a, o, v))),
{
    let z = cput(a, o, v);
    assert forall|i: int| 0 <= i < k implies up1(#[trigger] v[i], csub(z, o, k)[i]) by { assert(z[o + i] == cjoin(a[o + i], v[i])); }
    lemma_jup_cls(v, csub(z, o, k));
    lemma_part_cls(l, o, k);
    lemma_part_cls(z, o, k);
    lemma_nl_up(m, t, clss(csub(l, o, k)), clss(v), clss(csub(z, o, k)), fuel);
    assert(jup(a, z));
    lemma_jup_cls(a, z);
}

proof fn lemma_tc_elems(c: Cert, rm: Rm, mem: Mem, m: MirCrate, e: Ty, z: nat, l: Cs, bs: Seq<AB>, fuel: nat, n: nat)
    requires
        raw(c, rm, mem, l, bs),
    ensures
        tc_elems(m, e, z, l, fuel, n) matches Some(a) ==> a.len() == l.len() && nl_elems(m, e, z, clss(l), clss(a), fuel, n)
            && (norm_elems(m, e, z, bs, fuel, n) matches Ok(x) ==> raw(c, rm, mem, a, x)),
    decreases fuel, 1nat, n,
{
    lemma_raw_blank(c, rm, mem, fill(Cell::N, l.len()));
    if n > 0 && tc_elems(m, e, z, l, fuel, n) is Some {
        let i = (n - 1) as nat;
        lemma_tc_elems(c, rm, mem, m, e, z, l, bs, fuel, i);
        let (a, y) = (tc_elems(m, e, z, l, fuel, i)->Some_0, tc_elems(m, e, z, l, fuel, n)->Some_0);
        if n * z <= l.len() {
            let o = i * z;
            assert(o + z == n * z) by (nonlinear_arith) requires o == i * z, n == i + 1;
            lemma_raw_part(c, rm, mem, l, bs, o, z);
            lemma_tc(c, rm, mem, m, e, csub(l, o, z), part(bs, o, z), fuel);
            let v = tc(m, e, csub(l, o, z), fuel)->Some_0;
            lemma_put_nl(c, rm, mem, m, e, l, a, o, v, z, fuel);
            lemma_nl_elems_up(m, e, z, clss(l), clss(a), clss(y), fuel, i);
            if let (Ok(xa), Ok(xv)) = (norm_elems(m, e, z, bs, fuel, i), norm(m, e, part(bs, o, z), fuel)) { lemma_put(c, rm, mem, a, xa, o, v, xv); }
        } else {
            lemma_nl_elems_up(m, e, z, clss(l), clss(a), clss(a), fuel, i);
        }
    }
}

} // verus!
