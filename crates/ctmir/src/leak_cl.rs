//! Labels of one run: the calls without a body, but for the system calls.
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
use crate::leak_cw::*;
#[allow(unused_imports)]
use crate::leak_ev::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaves::store_to;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rval::*;
#[cfg(verus_keep_ghost)]
use crate::leak_stm::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{layout, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use crate::leak_cc::*;
#[allow(unused_imports)]
use crate::leak_cs::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaves::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::lemma_enc;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{ival, trunc};
#[cfg(verus_keep_ghost)]
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

/// Arguments of cells `ks`, whose pointers go to regions that are there.
pub open spec fn avs(c: Cert, rm: Rm, mem: Mem, ks: Seq<Cs>, vs: Seq<EV>) -> bool { vsok(c, rm, mem, ks, vs) && forall|i: int| 0 <= i < ks.len() ==> pds_ok(c, #[trigger] ks[i]) }

/// The regions after a leaf: a new object is in region `g`.
pub open spec fn lrm(rm: Rm, mem: Mem, g: usize, r: LRes) -> Rm { match r { LRes::Val(m2, _, _) => if m2.objs.len() == mem.objs.len() { rm } else { rm.push(g as nat) }, _ => rm } }

/// The classes of the block a leaf makes, in region `g`.
pub open spec fn lnw(c: Cert, l: Leaf, vs: Seq<EV>, g: usize) -> Seq<Cb> {
    let z = match l { Leaf::Realloc => if vs.len() == 4 { num_arg(vs[3]) } else { Ok(0nat) }, Leaf::Alloc | Leaf::AllocZ => if vs.len() == 2 { num_arg(vs[0]) } else { Ok(0nat) }, _ => Ok(0nat) };
    clss(cut(reg_of(c, g as nat), 0, match z { Ok(n) => n, Err(_) => 0 }))
}

/// Memory after a leaf, and the result's cells `k`.
pub open spec fn lfok(c: Cert, rm: Rm, mem: Mem, g: usize, nw: Seq<Cb>, k: Cs, r: LRes) -> bool {
    r matches LRes::Val(m2, _, x) ==> {
        let rn = lrm(rm, mem, g, r);
        &&& mok(c, rn, m2) && placed(mem, m2) && vok(c, rn, m2, k, x)
        &&& labs(c, rn, m2) == lnext(labs(c, rm, mem), nw, r)
    }
}

/// The result has the size of its type.
pub open spec fn lenr(r: LRes, n: nat) -> bool { r matches LRes::Val(_, _, x) ==> x.len() == n }

// ------------------------------------------------------------------ helpers

pub proof fn lemma_labs_len(c: Cert, rm: Rm, mem: Mem)
    ensures
        labs(c, rm, mem).len() == rm.len(),
{
}

/// A leaf that keeps memory's places, and gives a number.
pub proof fn lemma_lkept(c: Cert, rm: Rm, mem: Mem, g: usize, nw: Seq<Cb>, r: LRes, n: nat, p: bool)
    requires
        mok(c, rm, mem),
        lenr(r, n),
        r matches LRes::Val(m2, _, x) ==> kpt(c, rm, mem, m2) && plain(x),
    ensures
        lfok(c, rm, mem, g, nw, num(n, p), r),
        lout(clss(num(n, p)), r),
{
    hide(raw); hide(ook);
    if let LRes::Val(m2, _, x) = r {
        lemma_num(c, rm, m2, n, p, x);
        lemma_vok_lo(c, rm, m2, num(n, p), x);
    }
}

pub proof fn lemma_kpt_refl(c: Cert, rm: Rm, mem: Mem)
    requires
        mok(c, rm, mem),
    ensures
        kpt(c, rm, mem, mem),
{
}

pub proof fn lemma_enc_plain(v: nat, n: nat)
    ensures
        plain(enc(v, n, None)),
        enc(v, n, None).len() == n,
{
    lemma_enc(v, n, None);
}

/// Where a pointer goes that is public all along.
pub proof fn lemma_rpub(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV, n: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, d, p),
        rpub(c, d),
    ensures
        at_pub(labs(c, rm, mem), mem, p, n),
{
    if n > 0 && target(mem, p, n) is Some {
        lemma_at(c, rm, mem, d, p, n);
        let (id, off) = target(mem, p, n)->Some_0;
        let r = reg_of(c, d.reg as nat);
        let s = pos(r, off as int);
        let k = cut(r, s, n);
        assert forall|i: int| 0 <= i < n implies !((#[trigger] clss(k)[i]) is S) by {
            let j = pos(r, s + i);
            assert(k[i] == cat(r, s + i));
            assert(reg_ok(c, r));
            if r.rep { assert(0 <= j < r.cells@.len()) by (nonlinear_arith) requires j == (s + i) % (r.cells@.len() as int), r.cells@.len() > 0; }
            assert(reach(r, d, j));
        }
    }
}

pub proof fn lemma_ptok_kpt(c: Cert, rm: Rm, a: Mem, b: Mem, d: Pd, p: PV)
    requires
        mok(c, rm, a),
        kpt(c, rm, a, b),
        ptok(c, rm, a, d, p),
    ensures
        ptok(c, rm, b, d, p),
{
    assert(rm.is_prefix_of(rm));
    lemma_ptok_later(c, rm, rm, a, b, d, p);
}

pub proof fn lemma_vok_kpt(c: Cert, rm: Rm, a: Mem, b: Mem, l: Cs, x: Seq<AB>)
    requires
        mok(c, rm, a),
        kpt(c, rm, a, b),
        vok(c, rm, a, l, x),
    ensures
        vok(c, rm, b, l, x),
{
    assert(rm.is_prefix_of(rm));
    lemma_raw_later(c, rm, rm, a, b, l, x);
}

/// A pointer argument.
pub proof fn lemma_parg(c: Cert, rm: Rm, mem: Mem, ks: Seq<Cs>, vs: Seq<EV>, i: int)
    requires
        regs_ok(c),
        avs(c, rm, mem, ks, vs),
        0 <= i < ks.len(),
        aptrs(ks[i]) is Some,
    ensures
        ptr_arg(vs[i]) matches Ok(p) ==> ptok(c, rm, mem, aptrs(ks[i])->Some_0.0, p),
        split_ptr(vs[i].bs) matches Ok((_, Some(q))) ==> wptr(rm, q),
        pd_ok(c, aptrs(ks[i])->Some_0.0),
        nos(ks[i]),
{
    hide(raw); hide(aptrs); hide(ptok); hide(wf); hide(pds_ok); hide(regs_ok);
    assert(vok(c, rm, mem, ks[i], vs[i].bs));
    assert(pds_ok(c, ks[i]));
    lemma_aptrs(c, rm, mem, ks[i], vs[i].bs);
}

pub proof fn lemma_nosn_pbs(ks: Seq<Cs>)
    ensures
        nosn(ks) <==> pbs(clsss(ks)),
{
    let q = clsss(ks);
    assert forall|i: int| 0 <= i < ks.len() implies (nos(ks[i]) <==> pb(q[i])) by { lemma_nos_pb(ks[i]); }
    if nosn(ks) { assert forall|i: int| 0 <= i < q.len() implies pb(#[trigger] q[i]) by { assert(nos(ks[i])); } }
    if pbs(q) { assert forall|i: int| 0 <= i < ks.len() implies nos(#[trigger] ks[i]) by { assert(pb(q[i])); } }
}

/// A new block, or none.
pub proof fn lemma_block(c: Cert, rm: Rm, mem: Mem, e: EEnv, n: nat, al: nat, fl: Seq<AB>, g: usize)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        heapr(c, g),
        raw(c, rm, mem, cut(reg_of(c, g as nat), 0, n), fl),
    ensures
        heap_alloc(e, mem, n, al, fl) matches Ok((m1, q)) ==> {
            let rn = rm.push(g as nat);
            &&& mok(c, rn, m1) && placed(mem, m1) && m1.objs.len() == mem.objs.len() + 1 && ptok(c, rn, m1, mk(g, 0, 1, 1), q)
            &&& labs(c, rn, m1) == labs(c, rm, mem).push(born(clss(cut(reg_of(c, g as nat), 0, n)), m1)) && (q.addr == 0 ==> q.prov is None)
        },
{
    hide(raw); hide(new_obj); hide(mok); hide(labs);
    if heap_alloc(e, mem, n, al, fl) is Ok {
        let (m1, q) = heap_alloc(e, mem, n, al, fl)->Ok_0;
        let rn = rm.push(g as nat);
        assert(rm.len() == mem.objs.len()) by { reveal(mok); }
        if let Some(a) = (e.heap)(mshape(mem), n, al) {
            lemma_made(c, rm, mem, Some(a), n, al, OKind::Heap, fl, g as nat);
            assert(rn.len() == m1.objs.len() && m1.objs.last().addr == a && a + n < AW && m1.objs.last().bytes.len() == n && m1.objs.last().size == n) by { reveal(mok); reveal(new_obj); reveal(raw); assert(ook(c, rn, m1, reg_of(c, rn[rm.len() as int]), m1.objs[rm.len() as int])); }
            assert(reg_ok(c, c.regs@[g as int]) && a > 0) by { reveal(new_obj); }
            assert(0int % (reg_of(c, g as nat).cells@.len() as int) == 0) by (nonlinear_arith) requires reg_of(c, g as nat).cells@.len() > 0;
        } else { lemma_refuse(c, rm, mem, n, g); }
    }
}

/// A request refused.
pub proof fn lemma_refuse(c: Cert, rm: Rm, mem: Mem, n: nat, g: usize)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        heapr(c, g),
    ensures
        ({
            let (m1, rn) = (refused(mem), rm.push(g as nat));
            &&& mok(c, rn, m1) && placed(mem, m1) && m1.objs.len() == mem.objs.len() + 1
            &&& labs(c, rn, m1) == labs(c, rm, mem).push(born(clss(cut(reg_of(c, g as nat), 0, n)), m1))
        }),
{
    hide(raw);
    let (m1, rn) = (refused(mem), rm.push(g as nat));
    let r = reg_of(c, g as nat);
    assert(rm.is_prefix_of(rn));
    assert(cut(r, 0, 0) =~= seq![] && blank(0) =~= seq![]);
    lemma_raw_blank(c, rn, m1, cut(r, 0, 0));
    assert forall|k: int| 0 <= k < rn.len() implies (#[trigger] rn[k]) < c.regs@.len() && ook(c, rn, m1, reg_of(c, rn[k]), m1.objs[k]) by {
        if k < rm.len() {
            assert(rm[k] < c.regs@.len() && ook(c, rm, mem, reg_of(c, rm[k]), mem.objs[k]));
            lemma_raw_later(c, rm, rn, mem, m1, cut(reg_of(c, rm[k]), 0, mem.objs[k].size), mem.objs[k].bytes);
        }
    }
    assert(labs(c, rn, m1) =~= labs(c, rm, mem).push(clss(cut(r, 0, 0))));
    assert(clss(cut(r, 0, 0)) =~= seq![]);
}

/// The bytes of a grown block.
proof fn lemma_regrow(c: Cert, rm: Rm, mem: Mem, r: Reg, old: Seq<AB>, n: nat, n2: nat)
    requires
        raw(c, rm, mem, cut(r, 0, n), old),
        nok(r.cells@),
    ensures
        raw(c, rm, mem, cut(r, 0, n2), Seq::new(n2, |i: int| if i < n { old[i] } else { AB::Un })),
{
    let (k, l) = (cut(r, 0, n), cut(r, 0, n2));
    let x = Seq::new(n2, |i: int| if i < n { old[i] } else { AB::Un });
    assert forall|i: int| 0 <= i < l.len() implies bok(rm, #[trigger] l[i], x[i]) by { if i < n { assert(k[i] == l[i]); assert(bok(rm, k[i], old[i])); } }
    assert forall|w: int| #[trigger] wok(c, rm, mem, l, x, w) by {
        if 0 <= w < l.len() && l[w] is P && full(l, w, l[w]->P_0) {
            let y = x.subrange(w, w + 8);
            if dec_pv(y) is Some && dec_pv(y)->Some_0.prov is Some {
                lemma_shared(y, 7);
                assert(y[7] == x[w + 7]);
                assert(old.subrange(w, w + 8) =~= y);
                let d = l[w]->P_0;
                assert(full(k, w, d)) by { assert forall|j: int| 0 <= j < 8 implies #[trigger] k[w + j] == Cell::P(d, j as u8) by { assert(l[w + j] == Cell::P(d, j as u8)); } }
                assert(k[w + 0] == Cell::P(d, 0));
                assert(wok(c, rm, mem, k, old, w));
            }
        }
    }
}

// ------------------------------------------------------------------ the allocator

/// `ptr_res` of a new block.
proof fn lemma_new_res(c: Cert, rm: Rm, mem: Mem, io: Io, g: usize, nw: Seq<Cb>, r: Result<(Mem, PV), Er>)
    requires
        mok(c, rm, mem),
        r matches Ok((m1, q)) ==> {
            let rn = rm.push(g as nat);
            &&& mok(c, rn, m1) && placed(mem, m1) && m1.objs.len() == mem.objs.len() + 1 && ptok(c, rn, m1, mk(g, 0, 1, 1), q)
            &&& labs(c, rn, m1) == labs(c, rm, mem).push(born(nw, m1))
        },
    ensures
        lfok(c, rm, mem, g, nw, newp(g), ptr_res(r, io)),
        lout(clss(newp(g)), ptr_res(r, io)),
{
    hide(raw); hide(ook); hide(ptok); hide(wf); hide(placed); hide(born);
    if let Ok((m1, q)) = r {
        lemma_labs_len(c, rm, mem);
        lemma_pw(c, rm.push(g as nat), m1, mk(g, 0, 1, 1), q);
        lemma_vok_lo(c, rm.push(g as nat), m1, newp(g), enc_pv(q));
    }
}

pub proof fn lemma_lheap(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, io: Io, hot: bool, l: Leaf, ks: Seq<Cs>, vs: Seq<EV>, n: nat, g: usize)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        avs(c, rm, mem, ks, vs),
        is_heap(l),
        ks.len() == nargs_of(l),
        aleaf0(c, hot, l, ks, n, g) is Some,
        lenr(heap_leaf(e, mem, io, l, vs), n),
    ensures
        heap_to(e, labs(c, rm, mem), mem, l, vs, lnw(c, l, vs, g)),
        lout(clss(aleaf0(c, hot, l, ks, n, g)->Some_0), heap_leaf(e, mem, io, l, vs)),
        lfok(c, rm, mem, g, lnw(c, l, vs, g), aleaf0(c, hot, l, ks, n, g)->Some_0, heap_leaf(e, mem, io, l, vs)),
{
    hide(raw); hide(ook); hide(mok); hide(ptok); hide(heap_alloc); hide(regs_ok); hide(avs); hide(nosn); hide(num_arg); hide(ptr_arg); hide(labs); hide(aptrs); hide(cut); hide(clss); hide(lfok); hide(lout);
    let rg = reg_of(c, g as nat);
    let nw = lnw(c, l, vs, g);
    assert(vs.len() == ks.len()) by { reveal(avs); }
    assert(forall|z: nat| (#[trigger] cut(rg, 0, z)).len() == z) by { reveal(cut); }
    assert(forall|k: Cs| (#[trigger] clss(k)).len() == k.len()) by { reveal(clss); }
    assert(heap_leaf(e, mem, io, l, vs) is Err ==> lfok(c, rm, mem, g, nw, aleaf0(c, hot, l, ks, n, g)->Some_0, heap_leaf(e, mem, io, l, vs)) && lout(clss(aleaf0(c, hot, l, ks, n, g)->Some_0), heap_leaf(e, mem, io, l, vs))) by { reveal(lfok); reveal(lout); }
    if l is Alloc || l is AllocZ {
        if let (Ok(z), Ok(al)) = (num_arg(vs[0]), num_arg(vs[1])) {
            let fl = if l is Alloc { blank(z) } else { Seq::new(z, |_i: int| AB::By(0, None)) };
            lemma_nok_cut(rg, 0, z);
            lemma_raw_num(c, rm, mem, cut(rg, 0, z), fl);
            lemma_block(c, rm, mem, e, z, al, fl, g);
            lemma_new_res(c, rm, mem, io, g, nw, heap_alloc(e, mem, z, al, fl));
        }
    } else if l is Dealloc {
        if let (Ok(p), Ok(z), Ok(al)) = (ptr_arg(vs[0]), num_arg(vs[1]), num_arg(vs[2])) {
            if let Ok(id) = block_of(e, mem, p, z, al) { lemma_dead(c, rm, mem, id); }
        }
        assert(heap_leaf(e, mem, io, l, vs) matches LRes::Val(_, _, x) ==> plain(x));
        lemma_lkept(c, rm, mem, g, nw, heap_leaf(e, mem, io, l, vs), n, true);
    } else {
        if let (Ok(p), Ok(z), Ok(al), Ok(n2)) = (ptr_arg(vs[0]), num_arg(vs[1]), num_arg(vs[2]), num_arg(vs[3])) {
            lemma_parg(c, rm, mem, ks, vs, 0);
            if let Ok(id) = block_of(e, mem, p, z, al) { lemma_lrealloc(c, rm, mem, e, aptrs(ks[0])->Some_0.0, p, z, al, n2, g, id); }
            lemma_new_res(c, rm, mem, io, g, nw, realloc(e, mem, p, z, al, n2));
        }
    }
}

proof fn lemma_lrealloc(c: Cert, rm: Rm, mem: Mem, e: EEnv, d: Pd, p: PV, z: nat, al: nat, n2: nat, g: usize, id: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        ptok(c, rm, mem, d, p),
        d.reg == g,
        heapr(c, g),
        block_of(e, mem, p, z, al) == Ok::<nat, Er>(id),
    ensures
        id < rm.len() && grown(labs(c, rm, mem)[id as int], clss(cut(reg_of(c, g as nat), 0, n2))),
        realloc(e, mem, p, z, al, n2) matches Ok((m1, q)) ==> {
            let rn = rm.push(g as nat);
            &&& mok(c, rn, m1) && placed(mem, m1) && m1.objs.len() == mem.objs.len() + 1 && ptok(c, rn, m1, mk(g, 0, 1, 1), q)
            &&& labs(c, rn, m1) == labs(c, rm, mem).push(born(clss(cut(reg_of(c, g as nat), 0, n2)), m1))
        },
{
    hide(raw); hide(heap_alloc);
    let r = reg_of(c, g as nat);
    let m0 = kill(mem, id);
    let old = mem.objs[id as int].bytes;
    let fl = Seq::new(n2, |i: int| if i < z { old[i] } else { AB::Un });
    assert(id < rm.len() && rm[id as int] == g && mem.objs[id as int].size == z);
    assert(ook(c, rm, mem, reg_of(c, rm[id as int]), mem.objs[id as int]));
    lemma_dead(c, rm, mem, id);
    assert(rm.is_prefix_of(rm));
    lemma_raw_later(c, rm, rm, mem, m0, cut(r, 0, z), old);
    lemma_regrow(c, rm, m0, r, old, z, n2);
    lemma_block(c, rm, m0, e, n2, al, fl, g);
    lemma_refuse(c, rm, mem, n2, g);
    lemma_ptok_none(c, rm.push(g as nat), refused(mem), mk(g, 0, 1, 1), word(0));
    let (a, b) = (labs(c, rm, mem)[id as int], clss(cut(r, 0, n2)));
    assert forall|i: int| 0 <= i < a.len() && i < b.len() implies cle(#[trigger] a[i], b[i]) by { assert(a[i] == cls(cut(r, 0, z)[i]) && b[i] == cls(cut(r, 0, n2)[i])); }
}

// ------------------------------------------------------------------ the leaves on a pointer

/// `d` to anywhere in its region.
proof fn lemma_anywhere(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV, a: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, d, p),
        pd_ok(c, d),
        a < AW,
    ensures
        ptok(c, rm, mem, smear(reg_of(c, d.reg as nat), d, 1), PV { addr: a, prov: p.prov }),
{
    hide(raw);
    let r = reg_of(c, d.reg as nat);
    let e = smear(r, d, 1);
    lemma_pd(c, d);
    lemma_smear_ok(r, d, 1);
    if let Some(Prov::Obj { id, .. }) = p.prov {
        let o = mem.objs[id as int];
        assert(ook(c, rm, mem, reg_of(c, rm[id as int]), o));
        if o.addr <= a <= o.addr + o.size {
            let x = a - o.addr;
            assert(reg_ok(c, r));
            lemma_pos(r, x, o.size);
            assert(r.rep ==> r.cells@.len() % 1 == 0);
            assert(e == mk(d.reg, 0, top(r), 1));
            assert(pin(e, pos(r, x)));
        }
    }
}

/// What the two values of a swap need.
proof fn lemma_lswap(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, t: Ty, d: Pd, h: Pd, p: PV, q: PV)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        ptok(c, rm, mem, d, p),
        ptok(c, rm, mem, h, q),
        rd(c, m, d, t) matches Some(x) && rd(c, m, h, t) matches Some(y) && wr(c, d, y) && wr(c, h, x),
    ensures
        swap_to(m, labs(c, rm, mem), mem, t, p, q),
        swap(m, e, mem, t, p, q) matches Ok(m2) ==> kpt(c, rm, mem, m2),
{
    hide(rd); hide(wr); hide(mok); hide(regs_ok); hide(ptok); hide(labs); hide(kpt); hide(vok); hide(tnorm); hide(store); hide(target); hide(load);
    let (x, y) = (rd(c, m, d, t)->Some_0, rd(c, m, h, t)->Some_0);
    lemma_read(c, rm, m, e, mem, d, at_ty(p, t));
    lemma_read(c, rm, m, e, mem, h, at_ty(q, t));
    lemma_val_to(c, rm, m, mem, t, p, q, h, x);
    lemma_val_to(c, rm, m, mem, t, q, p, d, y);
    if let (Ok(u), Ok(v), Some((n, al))) = (get(m, e, mem, at_ty(p, t)), get(m, e, mem, at_ty(q, t)), szal(m, t)) {
        lemma_write(c, rm, mem, d, p, y, v.bs, al);
        if let Ok(m1) = set(m, e, mem, at_ty(p, t), v.bs) {
            lemma_ptok_kpt(c, rm, mem, m1, h, q);
            lemma_vok_kpt(c, rm, mem, m1, x, u.bs);
            assert(mok(c, rm, m1)) by { reveal(kpt); }
            lemma_write(c, rm, m1, h, q, x, u.bs, al);
            if let Ok(m2) = set(m, e, m1, at_ty(q, t), u.bs) { assert(kpt(c, rm, mem, m2)) by { reveal(kpt); } }
        }
    }
}

/// The value at `p`, of cells `x`, may go to where `q` points.
proof fn lemma_val_to(c: Cert, rm: Rm, m: MirCrate, mem: Mem, t: Ty, p: PV, q: PV, h: Pd, x: Cs)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, h, q),
        get_to(m, labs(c, rm, mem), mem, at_ty(p, t), clss(x)),
        szal(m, t) matches Some((n, _)) && x.len() == n,
        wr(c, h, x),
    ensures
        exists|k: Seq<Cb>| #[trigger] val_to(m, labs(c, rm, mem), mem, t, p, q, k),
{
    hide(mok); hide(regs_ok); hide(ptok); hide(labs); hide(wr); hide(nl);
    let lm = labs(c, rm, mem);
    let n = szal(m, t)->Some_0.0;
    lemma_write_to(c, rm, mem, h, q, x);
    if n > 0 && target(mem, q, n) is Some {
        let k = cl_at(lm, mem, q, n);
        if target(mem, p, n) is Some { lemma_nl_up(m, t, cl_at(lm, mem, p, n), clss(x), k, tfuel(m)); }
        assert(val_to(m, lm, mem, t, p, q, k));
    } else { assert(val_to(m, lm, mem, t, p, q, clss(x))); }
}

/// Numbers written where `d` points.
proof fn lemma_lfill(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV, b: u128, n: nat, al: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, d, p),
        rnum(c, d),
    ensures
        store(false, mem, p, filled(b, n), al) matches Ok(m2) ==> kpt(c, rm, mem, m2),
{
    hide(mok); hide(regs_ok); hide(ptok); hide(store); hide(raw); hide(kpt);
    let (v, x) = (fill(Cell::N, n), filled(b, n));
    lemma_num(c, rm, mem, n, true, x);
    if n > 0 && target(mem, p, n) is Some {
        let r = reg_of(c, d.reg as nat);
        let s = pos(r, target(mem, p, n)->Some_0.1 as int);
        lemma_nok_cut(r, s, n);
        assert(cto(v, cut(r, s, n)));
    }
    lemma_write1(c, rm, mem, d, p, v, x, al);
}

pub open spec fn on_ptr(l: Leaf) -> bool { l is Swap || l is WriteBytes || l is Copy || l is PtrDist || l is ArithOffset || l is RawEq }

/// What `aleaf1` asks of a swap.
proof fn lemma_open_swap(c: Cert, m: MirCrate, t: Ty, ks: Seq<Cs>, n: nat)
    requires
        aleaf1(c, m, Leaf::Swap, t, ks, n) is Some,
        ks.len() == 2,
    ensures
        aleaf1(c, m, Leaf::Swap, t, ks, n) == Some(num(n, true)),
        aptrs(ks[0]) is Some && aptrs(ks[1]) is Some,
        ({
            let (d, h) = (aptrs(ks[0])->Some_0.0, aptrs(ks[1])->Some_0.0);
            rd(c, m, d, t) matches Some(x) && rd(c, m, h, t) matches Some(y) && wr(c, d, y) && wr(c, h, x)
        }),
{
    hide(rd); hide(wr); hide(szal); hide(nok); hide(rpub);
}

/// `typed_swap_nonoverlapping`: the rule, and memory.
proof fn lemma_lswp0(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, io: Io, t: Ty, ks: Seq<Cs>, vs: Seq<EV>, rt: Ty, n: nat, p: PV, d: Pd)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        avs(c, rm, mem, ks, vs),
        ks.len() == 2,
        aleaf1(c, m, Leaf::Swap, t, ks, n) is Some,
        aptrs(ks[0]) matches Some((d0, _)) && d0 == d,
        ptok(c, rm, mem, d, p),
    ensures
        pbs(clsss(ks)),
        ptr_arg(vs[1]) matches Ok(q) ==> swap_to(m, labs(c, rm, mem), mem, t, p, q),
        ptr_leaf(m, e, mem, io, Leaf::Swap, t, p, vs, rt) matches LRes::Val(m2, _, x) ==> kpt(c, rm, mem, m2) && plain(x),
{
    hide(aleaf1); hide(wf); hide(pds_ok); hide(szal); hide(clsss); hide(pbs); hide(mok); hide(regs_ok); hide(ptok); hide(labs); hide(avs); hide(aptrs); hide(ptr_arg); hide(swap); hide(rd); hide(wr); hide(kpt);
    hide(swap_to); hide(nosn); hide(nos); hide(raw);
    lemma_open_swap(c, m, t, ks, n);
    let h = aptrs(ks[1])->Some_0.0;
    lemma_nosn_pbs(ks);
    lemma_parg(c, rm, mem, ks, vs, 0);
    lemma_parg(c, rm, mem, ks, vs, 1);
    assert(nosn(ks)) by { reveal(nosn); }
    if let Ok(q) = ptr_arg(vs[1]) { lemma_lswap(c, rm, m, e, mem, t, d, h, p, q); }
}

/// `copy`.
proof fn lemma_lcopy(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, ks: Seq<Cs>, vs: Seq<EV>, rt: Ty, n: nat, g: usize, nw: Seq<Cb>, p: PV, d: Pd)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        avs(c, rm, mem, ks, vs),
        l is Copy,
        ks.len() == nargs_of(l),
        aleaf1(c, m, l, t, ks, n) is Some,
        aptrs(ks[0]) matches Some((d0, _)) && d0 == d,
        ptok(c, rm, mem, d, p),
        lenr(ptr_leaf(m, e, mem, io, l, t, p, vs, rt), n),
    ensures
        ({
            let (k, r) = (aleaf1(c, m, l, t, ks, n)->Some_0, ptr_leaf(m, e, mem, io, l, t, p, vs, rt));
            ptr_to(m, labs(c, rm, mem), mem, l, t, p, clsss(ks), vs, clss(k)) && lout(clss(k), r) && lfok(c, rm, mem, g, nw, k, r)
        }),
{
    hide(szal); hide(clsss); hide(pbs); hide(smear); hide(mok); hide(regs_ok); hide(ptok); hide(labs); hide(avs); hide(aptrs); hide(ptr_arg); hide(num_arg); hide(swap); hide(copy_mem); hide(load); hide(mv_ok); hide(rd); hide(wr); hide(kpt); hide(at_pub);
    hide(swap_to); hide(move_to); hide(rpub); hide(nosn); hide(raw_eq); hide(lfok); hide(lout); hide(clss); hide(enc);
    let h = aptrs(ks[1])->Some_0.0;
    let r = ptr_leaf(m, e, mem, io, l, t, p, vs, rt);
    assert(vs.len() == ks.len()) by { reveal(avs); }
    lemma_nosn_pbs(ks);
    lemma_parg(c, rm, mem, ks, vs, 0);
    lemma_parg(c, rm, mem, ks, vs, 1);
    lemma_kpt_refl(c, rm, mem);
    if let Ok(q) = ptr_arg(vs[1]) { if let Ok(z) = num_arg(vs[2]) { lemma_mv(c, rm, m, e, mem, d, h, p, q, t, z, false, None); } }
    assert(r matches LRes::Val(_, _, x) ==> plain(x)) by { reveal(raw_eq); }
    lemma_lkept(c, rm, mem, g, nw, r, n, true);
}

/// `raw_eq`.
proof fn lemma_lraweq(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, ks: Seq<Cs>, vs: Seq<EV>, rt: Ty, n: nat, g: usize, nw: Seq<Cb>, p: PV, d: Pd)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        avs(c, rm, mem, ks, vs),
        l is RawEq,
        ks.len() == nargs_of(l),
        aleaf1(c, m, l, t, ks, n) is Some,
        aptrs(ks[0]) matches Some((d0, _)) && d0 == d,
        ptok(c, rm, mem, d, p),
        lenr(ptr_leaf(m, e, mem, io, l, t, p, vs, rt), n),
    ensures
        ({
            let (k, r) = (aleaf1(c, m, l, t, ks, n)->Some_0, ptr_leaf(m, e, mem, io, l, t, p, vs, rt));
            ptr_to(m, labs(c, rm, mem), mem, l, t, p, clsss(ks), vs, clss(k)) && lout(clss(k), r) && lfok(c, rm, mem, g, nw, k, r)
        }),
{
    hide(szal); hide(clsss); hide(pbs); hide(smear); hide(mok); hide(regs_ok); hide(ptok); hide(labs); hide(avs); hide(aptrs); hide(ptr_arg); hide(num_arg); hide(swap); hide(copy_mem); hide(load); hide(mv_ok); hide(rd); hide(wr); hide(kpt); hide(at_pub);
    hide(swap_to); hide(move_to); hide(rpub); hide(nosn); hide(raw_eq); hide(lfok); hide(lout); hide(clss); hide(enc);
    let h = aptrs(ks[1])->Some_0.0;
    let r = ptr_leaf(m, e, mem, io, l, t, p, vs, rt);
    assert(vs.len() == ks.len()) by { reveal(avs); }
    lemma_nosn_pbs(ks);
    lemma_parg(c, rm, mem, ks, vs, 0);
    lemma_parg(c, rm, mem, ks, vs, 1);
    lemma_kpt_refl(c, rm, mem);
    assert(nosn(ks)) by { reveal(nosn); }
    let z = szal(m, t)->Some_0.0;
    lemma_rpub(c, rm, mem, d, p, z);
    if let Ok(q) = ptr_arg(vs[1]) { lemma_rpub(c, rm, mem, h, q, z); }
    lemma_enc_plain(1, 1);
    lemma_enc_plain(0, 1);
    assert(r matches LRes::Val(_, _, x) ==> plain(x)) by { reveal(raw_eq); }
    lemma_lkept(c, rm, mem, g, nw, r, n, true);
}

pub proof fn lemma_lptr(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, ks: Seq<Cs>, vs: Seq<EV>, rt: Ty, n: nat, g: usize, nw: Seq<Cb>, p: PV)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        avs(c, rm, mem, ks, vs),
        on_ptr(l),
        ks.len() == nargs_of(l),
        aleaf1(c, m, l, t, ks, n) is Some,
        ptr_arg(vs[0]) == Ok::<PV, Er>(p),
        lenr(ptr_leaf(m, e, mem, io, l, t, p, vs, rt), n),
    ensures
        ({
            let (k, r) = (aleaf1(c, m, l, t, ks, n)->Some_0, ptr_leaf(m, e, mem, io, l, t, p, vs, rt));
            ptr_to(m, labs(c, rm, mem), mem, l, t, p, clsss(ks), vs, clss(k)) && lout(clss(k), r) && lfok(c, rm, mem, g, nw, k, r)
        }),
{
    hide(swap); hide(swap_to); hide(mok); hide(regs_ok); hide(ptok); hide(labs); hide(avs); hide(aptrs); hide(ptr_arg); hide(num_arg); hide(kpt); hide(store); hide(ptr_dist); hide(mv_ok); hide(rd); hide(wr); hide(rpub);
    hide(nosn); hide(lfok); hide(lout); hide(clss); hide(enc); hide(int_val); hide(vok); hide(ival);
    let d = aptrs(ks[0])->Some_0.0;
    let r = ptr_leaf(m, e, mem, io, l, t, p, vs, rt);
    assert(vs.len() == ks.len()) by { reveal(avs); }
    lemma_nosn_pbs(ks);
    lemma_parg(c, rm, mem, ks, vs, 0);
    lemma_kpt_refl(c, rm, mem);
    if l is Swap {
        lemma_lswp0(c, rm, m, e, mem, io, t, ks, vs, rt, n, p, d);
        lemma_open_swap(c, m, t, ks, n);
        lemma_lkept(c, rm, mem, g, nw, r, n, true);
    }
    else if l is Copy { lemma_lcopy(c, rm, m, e, mem, io, l, t, ks, vs, rt, n, g, nw, p, d); }
    else if l is RawEq { lemma_lraweq(c, rm, m, e, mem, io, l, t, ks, vs, rt, n, g, nw, p, d); }
    else if l is PtrDist {
        assert(r matches LRes::Val(_, _, x) ==> plain(x)) by { reveal(ptr_dist); assert forall|v: nat| plain(#[trigger] enc(v, 8, None)) by { lemma_enc_plain(v, 8); } }
        lemma_lkept(c, rm, mem, g, nw, r, n, true);
    } else if l is WriteBytes {
        let (z, al) = szal(m, t)->Some_0;
        assert(pb(clsss(ks)[1])) by { reveal(nosn); lemma_nos_pb(ks[1]); }
        if let (Ok(b), Ok(i)) = (int_val(vs[1].bs), num_arg(vs[2])) {
            assert(Seq::new(i * z, |_i: int| AB::By(b as u8, None)) =~= filled(b, i * z));
            lemma_lfill(c, rm, mem, d, p, b, i * z, al);
        }
        lemma_lkept(c, rm, mem, g, nw, r, n, true);
    } else {
        let f = smear(reg_of(c, d.reg as nat), d, 1);
        if let Ok(i) = int_val(vs[1].bs) {
            let a = ((p.addr + ival(CTy::Isize, i) * szal(m, t)->Some_0.0) % 0x1_0000_0000_0000_0000) as nat;
            lemma_anywhere(c, rm, mem, d, p, a);
            lemma_pw(c, rm, mem, f, PV { addr: a, prov: p.prov });
            assert(raw(c, rm, mem, pw(f), enc_pv(PV { addr: a, prov: p.prov }))) by { reveal(vok); }
            lemma_vok_lo(c, rm, mem, pw(f), enc_pv(PV { addr: a, prov: p.prov }));
        }
        assert(lfok(c, rm, mem, g, nw, pw(f), r) && lout(clss(pw(f)), r)) by { reveal(lfok); reveal(lout); reveal(kpt); lemma_labs_len(c, rm, mem); assert(rm.len() == mem.objs.len()) by { reveal(mok); } }
    }
}

// ------------------------------------------------------------------ the leaves on numbers

proof fn lemma_int_out(m: MirCrate, l: Leaf, vs: Seq<EV>)
    requires
        int_op(l) || l is ExactDiv,
        !(l is Bswap),
    ensures
        int_leaf(m, l, vs) matches Ok(x) ==> plain(x),
{
    hide(clamp); hide(ones); hide(zeros); hide(leads); hide(ival); hide(trunc);
    assert forall|v: nat, n: nat| plain(#[trigger] enc(v, n, None)) by { lemma_enc_plain(v, n); }
}

/// `compare_bytes`.
proof fn lemma_lcmp(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, io: Io, ks: Seq<Cs>, vs: Seq<EV>)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        avs(c, rm, mem, ks, vs),
        ks.len() == 3,
        aptrs(ks[0]) matches Some((d, _)) && aptrs(ks[1]) matches Some((h, _)) && rpub(c, d) && rpub(c, h),
    ensures
        num_arg(vs[2]) matches Ok(n) ==> (ptr_arg(vs[0]) matches Ok(p) ==> at_pub(labs(c, rm, mem), mem, p, n)) && (ptr_arg(vs[1]) matches Ok(q) ==> at_pub(labs(c, rm, mem), mem, q, n)),
        cmp_mem(e, mem, vs[0], vs[1], vs[2]) matches Ok(x) ==> plain(x),
{
    hide(mok); hide(regs_ok); hide(ptok); hide(labs); hide(avs); hide(aptrs); hide(ptr_arg); hide(num_arg); hide(rpub); hide(at_pub); hide(load); hide(enc);
    lemma_parg(c, rm, mem, ks, vs, 0);
    lemma_parg(c, rm, mem, ks, vs, 1);
    if let Ok(n) = num_arg(vs[2]) {
        if let Ok(p) = ptr_arg(vs[0]) { lemma_rpub(c, rm, mem, aptrs(ks[0])->Some_0.0, p, n); }
        if let Ok(q) = ptr_arg(vs[1]) { lemma_rpub(c, rm, mem, aptrs(ks[1])->Some_0.0, q, n); }
    }
    assert forall|v: nat| plain(#[trigger] enc(v, 4, None)) by { lemma_enc_plain(v, 4); }
}

/// The size of what a pointer goes to.
proof fn lemma_lsize(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, ks: Seq<Cs>, vs: Seq<EV>, rt: Ty, ga: Option<GenericArgs>)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        avs(c, rm, mem, ks, vs),
        l is SizeOf || l is AlignOf,
        ks.len() == 1,
        aptrs(ks[0]) is Some,
        ty_arg(ga) == Some(t),
    ensures
        pbs(clsss(ks)),
        split_ptr(vs[0].bs) matches Ok((_, d)) ==> meta_pub(labs(c, rm, mem), mem, d),
        leaf(m, e, mem, io, l, ga, vs, rt) matches LRes::Val(m2, _, x) ==> m2 == mem && plain(x),
{
    hide(mok); hide(regs_ok); hide(labs); hide(avs); hide(aptrs); hide(split_ptr); hide(enc); hide(dsz);
    lemma_parg(c, rm, mem, ks, vs, 0);
    assert(nosn(ks));
    lemma_nosn_pbs(ks);
    if let Ok((_, Some(d))) = split_ptr(vs[0].bs) {
        lemma_wpub(c, rm, mem, PV { addr: d.addr + 8 * 1, prov: d.prov }, 8);
        lemma_wpub(c, rm, mem, PV { addr: d.addr + 8 * 2, prov: d.prov }, 8);
    }
    assert forall|v: nat| plain(#[trigger] enc(v, 8, None)) by { lemma_enc_plain(v, 8); }
}

/// The leaves without a type argument, but for the allocator's and the system call.
proof fn lemma_lnum(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, io: Io, se: Set<nat>, hot: bool, l: Leaf, ga: Option<GenericArgs>, ks: Seq<Cs>, vs: Seq<EV>, rt: Ty, n: nat, g: usize, nw: Seq<Cb>)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        avs(c, rm, mem, ks, vs),
        ks.len() == nargs_of(l),
        int_op(l) || l is Known || l is ExactDiv || l is Exit || l is Cmp,
        aleaf0(c, hot, l, ks, n, g) is Some,
        lenr(leaf(m, e, mem, io, l, ga, vs, rt), n),
    ensures
        ({
            let (k, r) = (aleaf0(c, hot, l, ks, n, g)->Some_0, leaf(m, e, mem, io, l, ga, vs, rt));
            plain_to(se, m, e, labs(c, rm, mem), mem, io, l, clsss(ks), vs, clss(k), nw) && lout(clss(k), r) && lfok(c, rm, mem, g, nw, k, r)
        }),
{
    hide(mok); hide(regs_ok); hide(labs); hide(avs); hide(aptrs); hide(rpub); hide(at_pub); hide(cmp_mem); hide(int_leaf); hide(crate::sem_eff_sys::exit_leaf); hide(ptr_arg); hide(num_arg); hide(nosn);
    hide(kpt); hide(enc); hide(lfok); hide(lout);
    let r = leaf(m, e, mem, io, l, ga, vs, rt);
    assert(vs.len() == ks.len()) by { reveal(avs); }
    lemma_nosn_pbs(ks);
    lemma_num_cls(n, nosn(ks));
    lemma_kpt_refl(c, rm, mem);
    if int_op(l) || l is ExactDiv { lemma_int_out(m, l, vs); }
    if l is Cmp { lemma_lcmp(c, rm, m, e, mem, io, ks, vs); }
    lemma_enc_plain(0, 1);
    assert(r is Val ==> r->Val_0 == mem && plain(r->Val_2)) by { reveal(crate::sem_eff_sys::exit_leaf); }
    lemma_lkept(c, rm, mem, g, nw, r, n, true);
    lemma_lkept(c, rm, mem, g, nw, r, n, nosn(ks));
}

/// **A leaf that is no system call**, as the certificate says.
pub proof fn lemma_aleaf(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, io: Io, se: Set<nat>, hot: bool, l: Leaf, ga: Option<GenericArgs>, ks: Seq<Cs>, vs: Seq<EV>, rt: Ty, n: nat, g: usize)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        avs(c, rm, mem, ks, vs),
        aleaf(c, m, hot, l, ty_arg(ga), ks, n, g) is Some,
        !(l is Syscall),
        lenr(leaf(m, e, mem, io, l, ga, vs, rt), n),
    ensures
        ({
            let (k, r) = (aleaf(c, m, hot, l, ty_arg(ga), ks, n, g)->Some_0, leaf(m, e, mem, io, l, ga, vs, rt));
            leaf_to(se, m, e, labs(c, rm, mem), mem, io, l, ga, clsss(ks), vs, rt, clss(k), lnw(c, l, vs, g)) && lfok(c, rm, mem, g, lnw(c, l, vs, g), k, r)
        }),
{
    hide(mok); hide(regs_ok); hide(labs); hide(avs); hide(aptrs); hide(ptr_leaf); hide(heap_leaf); hide(int_leaf); hide(cmp_mem); hide(plain_to); hide(ptr_to); hide(aleaf0); hide(aleaf1); hide(ptr_arg); hide(num_arg);
    hide(kpt); hide(lfok); hide(lout); hide(enc); hide(clss); hide(meta_pub); hide(dsz); hide(split_ptr); hide(inhabited); hide(lnw); hide(pbs);
    let nw = lnw(c, l, vs, g);
    let r = leaf(m, e, mem, io, l, ga, vs, rt);
    let k = aleaf(c, m, hot, l, ty_arg(ga), ks, n, g)->Some_0;
    assert(vs.len() == ks.len()) by { reveal(avs); }
    lemma_kpt_refl(c, rm, mem);
    assert(r is Err ==> lfok(c, rm, mem, g, nw, k, r) && lout(clss(k), r)) by { reveal(lfok); reveal(lout); }
    if l is Nop || l is Inhabited { lemma_lkept(c, rm, mem, g, nw, r, n, true); }
    else if l is SizeOf || l is AlignOf {
        if let Some(t) = ty_arg(ga) { lemma_lsize(c, rm, m, e, mem, io, l, t, ks, vs, rt, ga); lemma_lkept(c, rm, mem, g, nw, r, n, true); }
    } else if on_ptr(l) {
        let t = ty_arg(ga)->Some_0;
        if let Ok(p) = ptr_arg(vs[0]) { lemma_lptr(c, rm, m, e, mem, io, l, t, ks, vs, rt, n, g, nw, p); }
        assert(pb(clsss(ks)[0])) by { reveal(aleaf1); lemma_parg(c, rm, mem, ks, vs, 0); lemma_nos_pb(ks[0]); }
    } else if is_heap(l) {
        lemma_lheap(c, rm, m, e, mem, io, hot, l, ks, vs, n, g);
        assert(plain_to(se, m, e, labs(c, rm, mem), mem, io, l, clsss(ks), vs, clss(k), nw)) by { reveal(plain_to); reveal(aleaf0); reveal(pbs); lemma_nosn_pbs(ks); }
    } else {
        assert(int_op(l) || l is Known || l is ExactDiv || l is Exit || l is Cmp) by { reveal(aleaf0); }
        lemma_lnum(c, rm, m, e, mem, io, se, hot, l, ga, ks, vs, rt, n, g, nw);
    }
}

} // verus!
