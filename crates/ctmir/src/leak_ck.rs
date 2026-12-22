//! Labels of one run: the system calls.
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
#[allow(unused_imports)]
use crate::leak_cl::*;
#[cfg(verus_keep_ghost)]
use crate::leak_sys::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_sys::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_keep::{all_apart, well};
#[cfg(verus_keep_ghost)]
use crate::sem_subset::lemma_find;
#[cfg(verus_keep_ghost)]
use crate::sem_heap::apart;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ one buffer

/// The object at an address is the one its pointer names.
proof fn lemma_same_obj(mem: Mem, v: EV, n0: nat, a: nat, n: nat, w: bool)
    requires
        well(mem),
        n0 > 0 && n > 0,
        names(mem, v, n0),
        num_arg(v) == Ok::<nat, Er>(a),
        obj_at(mem, a, n, w) is Some,
    ensures
        ptr_arg(v) matches Ok(p) && p.addr == a && target(mem, p, n) == Some((obj_at(mem, a, n, w)->Some_0, (a - mem.objs[obj_at(mem, a, n, w)->Some_0 as int].addr) as nat)),
        obj_at(mem, a, n, w)->Some_0 < mem.objs.len(),
{
    let h = |o: Obj| holds(o, a, n, w);
    let j = obj_at(mem, a, n, w)->Some_0;
    lemma_find(mem.objs, h, 0);
    let p = dec_pv(v.bs)->Some_0;
    let id = match p.prov { Some(Prov::Obj { id, .. }) => id, _ => 0 };
    let (x, y) = (mem.objs[id as int], mem.objs[j as int]);
    if id != j {
        let m0 = Mem { objs: mem.objs.update(id as int, Obj { live: false, ..x }), ..mem };
        assert(x.live && y.live);
        assert(m0.objs[j as int] == y);
        assert(apart(x.addr, x.size, y.addr, y.size));
    }
}

/// What the kernel reads there is public.
proof fn lemma_krp(c: Cert, rm: Rm, mem: Mem, ks: Seq<Cs>, vs: Seq<EV>, i: int, n0: nat, a: nat, n: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        well(mem),
        avs(c, rm, mem, ks, vs),
        0 <= i < ks.len(),
        aptr(ks[i]) matches Some(d) && rpub(c, d),
        n0 > 0 && names(mem, vs[i], n0),
        num_arg(vs[i]) == Ok::<nat, Er>(a),
    ensures
        kr_pub(labs(c, rm, mem), mem, a, n),
{
    hide(mok); hide(regs_ok); hide(well); hide(avs); hide(names); hide(num_arg); hide(ptr_arg); hide(rpub); hide(ptok); hide(obj_at); hide(aptr); hide(labs);
    if n > 0 && obj_at(mem, a, n, false) is Some {
        lemma_same_obj(mem, vs[i], n0, a, n, false);
        lemma_aptrs8(ks[i]);
        lemma_parg(c, rm, mem, ks, vs, i);
        lemma_rpub(c, rm, mem, aptr(ks[i])->Some_0, ptr_arg(vs[i])->Ok_0, n);
    }
}

proof fn lemma_aptrs8(l: Cs)
    requires
        aptr(l) is Some,
    ensures
        aptrs(l) == Some((aptr(l)->Some_0, false)),
{
}

/// Where a pointer goes that is secret all along.
proof fn lemma_rsec(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV, n: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        ptok(c, rm, mem, d, p),
        rsec(c, d),
        n > 0 && target(mem, p, n) is Some,
    ensures
        alls(cl_at(labs(c, rm, mem), mem, p, n)),
{
    lemma_at(c, rm, mem, d, p, n);
    let (id, off) = target(mem, p, n)->Some_0;
    let r = reg_of(c, d.reg as nat);
    let s = pos(r, off as int);
    let k = cut(r, s, n);
    assert forall|i: int| 0 <= i < n implies (#[trigger] clss(k)[i]) is S by {
        let j = pos(r, s + i);
        assert(k[i] == cat(r, s + i));
        assert(reg_ok(c, r));
        if r.rep { assert(0 <= j < r.cells@.len()) by (nonlinear_arith) requires j == (s + i) % (r.cells@.len() as int), r.cells@.len() > 0; }
        assert(reach(r, d, j));
    }
}

/// The kernel may write numbers at `a`: the region there takes them, and, if `sec`, is secret.
pub open spec fn wout(c: Cert, rm: Rm, mem: Mem, sec: bool, a: nat, n: nat) -> bool {
    &&& n > 0 && obj_at(mem, a, n, true) is Some ==> obj_at(mem, a, n, true)->Some_0 < rm.len() && nok(reg_of(c, rm[obj_at(mem, a, n, true)->Some_0 as int]).cells@)
    &&& sec ==> kw_sec(labs(c, rm, mem), mem, a, n)
}

proof fn lemma_wout(c: Cert, rm: Rm, mem: Mem, ks: Seq<Cs>, vs: Seq<EV>, i: int, sec: bool, a: nat, n: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        well(mem),
        avs(c, rm, mem, ks, vs),
        0 <= i < ks.len(),
        aptr(ks[i]) matches Some(d) && rnum(c, d) && (sec ==> rsec(c, d)),
        n > 0 ==> names(mem, vs[i], n),
        num_arg(vs[i]) == Ok::<nat, Er>(a),
    ensures
        wout(c, rm, mem, sec, a, n),
{
    hide(mok); hide(regs_ok); hide(well); hide(avs); hide(names); hide(num_arg); hide(ptr_arg); hide(rsec); hide(ptok); hide(obj_at); hide(aptr); hide(labs);
    if n > 0 && obj_at(mem, a, n, true) is Some {
        let (d, p) = (aptr(ks[i])->Some_0, ptr_arg(vs[i])->Ok_0);
        lemma_same_obj(mem, vs[i], n, a, n, true);
        lemma_aptrs8(ks[i]);
        lemma_parg(c, rm, mem, ks, vs, i);
        lemma_at(c, rm, mem, d, p, n);
        if sec { lemma_rsec(c, rm, mem, d, p, n); }
    }
}

// ------------------------------------------------------------------ what a call writes

proof fn lemma_ckwrite(c: Cert, rm: Rm, mem: Mem, a: nat, n: nat, x: Seq<u8>)
    requires
        mok(c, rm, mem),
        wout(c, rm, mem, false, a, n),
    ensures
        kpt(c, rm, mem, kwrite(mem, a, n, x)),
{
    hide(raw); hide(kr_pub); hide(labs);
    lemma_kpt_refl(c, rm, mem);
    if n > 0 {
        if let Some(k) = obj_at(mem, a, n, true) {
            let h = |o: Obj| holds(o, a, n, true);
            lemma_find(mem.objs, h, 0);
            let o = mem.objs[k as int];
            let off = (a - o.addr) as nat;
            let r = reg_of(c, rm[k as int]);
            let y = Seq::new(n, |i: int| if i < x.len() { AB::By(x[i], None) } else { AB::Un });
            assert(ook(c, rm, mem, r, o));
            let l = cut(r, 0, o.size);
            lemma_nok_cut(r, 0, o.size);
            lemma_num(c, rm, mem, n, true, y);
            assert(o.bytes.len() == l.len()) by { reveal(raw); }
            assert(cto(num(n, true), csub(l, off, n))) by {
                assert forall|i: int| 0 <= i < n implies cto1(#[trigger] num(n, true)[i], csub(l, off, n)[i]) by { assert(!(l[off + i] is K)); }
            }
            lemma_over(c, rm, mem, l, o.bytes, off, num(n, true), y);
            lemma_mok_bytes(c, rm, mem, put_bytes(mem, k, off, y), k);
        }
    }
}

proof fn lemma_cwrites(c: Cert, rm: Rm, mem: Mem, outs: Seq<(nat, nat)>, ns: Seq<nat>, got: Seq<u8>, k: nat)
    requires
        mok(c, rm, mem),
        forall|i: int| 0 <= i < outs.len() ==> wout(c, rm, mem, false, (#[trigger] outs[i]).0, outs[i].1),
    ensures
        kpt(c, rm, mem, write_outs(mem, outs, ns, got, k)),
        forall|p: nat, n: nat, w: bool| #[trigger] obj_at(write_outs(mem, outs, ns, got, k), p, n, w) == obj_at(mem, p, n, w),
    decreases k,
{
    hide(mok); hide(obj_at); hide(kwrite); hide(labs);
    lemma_kpt_refl(c, rm, mem);
    if k > 0 && k <= outs.len() && k <= ns.len() {
        let j = (k - 1) as nat;
        lemma_cwrites(c, rm, mem, outs, ns, got, j);
        let m1 = write_outs(mem, outs, ns, got, j);
        let at = total(ns, j);
        let u = got.subrange(at as int, (at + ns[j as int]) as int);
        let (p, n) = outs[j as int];
        assert(wout(c, rm, mem, false, p, n));
        lemma_ckwrite(c, rm, m1, p, n, u);
        assert forall|p2: nat, n2: nat, w: bool| #[trigger] obj_at(write_outs(mem, outs, ns, got, k), p2, n2, w) == obj_at(mem, p2, n2, w) by { lemma_kwrite_at(m1, p, n, u, p2, n2, w); }
    }
}

// ------------------------------------------------------------------ the number

/// The number of known bytes.
proof fn lemma_kval(rm: Rm, l: Cs, bs: Seq<AB>)
    requires
        bs.len() == l.len(),
        forall|i: int| 0 <= i < l.len() ==> bok(rm, #[trigger] l[i], bs[i]),
    ensures
        kval(l) is Some && dec(bs) is Some ==> kval(l) == dec(bs),
    decreases l.len(),
{
    if l.len() > 0 {
        let (k, t) = (l.drop_first(), bs.drop_first());
        assert forall|i: int| 0 <= i < k.len() implies bok(rm, #[trigger] k[i], t[i]) by { assert(bok(rm, l[i + 1], bs[i + 1])); }
        lemma_kval(rm, k, t);
        assert(bok(rm, l[0], bs[0]));
    }
}

// ------------------------------------------------------------------ the call

/// Where an exchange is a secret one: it is a `read` or `getrandom`, made while a fn runs whose reads are secret.
pub open spec fn se_ok(se: Set<nat>, io: Io, hot: bool, nr: nat, r: LRes) -> bool { se.contains(io.len()) ==> (r matches LRes::Val(_, io2, _) && (io2 == io || hot && fills(Some(nr)))) }

/// A byte that the kernel reads.
proof fn lemma_kread_at(mem: Mem, a: nat, n: nat, i: int)
    requires
        0 <= i < n,
        kread(mem, a, n) is Some,
    ensures
        obj_at(mem, a, n, false) is Some,
        kread(mem, a, n)->Some_0[i] == mem.objs[obj_at(mem, a, n, false)->Some_0 as int].bytes[a - mem.objs[obj_at(mem, a, n, false)->Some_0 as int].addr + i]->By_0,
{
    let h = |o: Obj| holds(o, a, n, false);
    lemma_find(mem.objs, h, 0);
}

/// A string that a pointer names has one end.
proof fn lemma_one_end(mem: Mem, v: EV, a: nat, i: nat, j: nat)
    requires
        well(mem),
        names(mem, v, 1),
        num_arg(v) == Ok::<nat, Er>(a),
        cstr(mem, a, i),
        cstr(mem, a, j),
    ensures
        i == j,
{
    hide(well); hide(names); hide(num_arg); hide(ptr_arg); hide(obj_at); hide(target); hide(kread);
    if i != j {
        let (x, y) = if i < j { (i, j) } else { (j, i) };
        let (s, t) = (kread(mem, a, x + 1)->Some_0, kread(mem, a, y + 1)->Some_0);
        lemma_kread_at(mem, a, x + 1, x as int);
        lemma_kread_at(mem, a, y + 1, x as int);
        lemma_same_obj(mem, v, 1, a, x + 1, false);
        lemma_same_obj(mem, v, 1, a, y + 1, false);
        assert(obj_at(mem, a, x + 1, false) == obj_at(mem, a, y + 1, false)) by { reveal(target); }
    }
}

/// The buffers that a call reads or writes, one by one.
proof fn lemma_buf(mem: Mem, nr: nat, a: Seq<nat>, vs: Seq<EV>, i: int)
    requires
        named(mem, nr, a, vs),
        0 <= i < bufs(mem, nr, a).len(),
    ensures
        bufs(mem, nr, a)[i].1 > 0 ==> names(mem, vs[bufs(mem, nr, a)[i].0 as int + 1], bufs(mem, nr, a)[i].1),
{
}

/// What an argument needs for its buffer.
pub open spec fn argp(c: Cert, k: Cs) -> bool { aptr(k) matches Some(d) && rpub(c, d) && rnum(c, d) }

/// Buffer `i` of a call that is no `read` or `getrandom`.
proof fn lemma_cbuf(c: Cert, rm: Rm, mem: Mem, ks: Seq<Cs>, vs: Seq<EV>, nr: nat, i: int)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        well(mem),
        avs(c, rm, mem, ks, vs),
        ks.len() == 7,
        sys_def(mem, vs),
        nr == num_arg(vs[0])->Ok_0,
        forall|h: int| 1 <= h < 7 ==> argp(c, #[trigger] ks[h]),
        0 <= i < bufs(mem, nr, args_of(vs)).len(),
    ensures
        ({
            let (h, n) = bufs(mem, nr, args_of(vs))[i];
            let a = args_of(vs)[h as int];
            &&& 0 <= h < 6 && kr_pub(labs(c, rm, mem), mem, a, n) && wout(c, rm, mem, false, a, n)
            &&& n > 0 ==> forall|z: nat| #[trigger] kr_pub(labs(c, rm, mem), mem, a, z)
        }),
{
    hide(mok); hide(regs_ok); hide(well); hide(avs); hide(names); hide(num_arg); hide(rsec); hide(rpub); hide(rnum); hide(aptr); hide(labs); hide(kr_pub); hide(wout); hide(kread);
    let a = args_of(vs);
    let (h0, n) = bufs(mem, nr, a)[i];
    let h = h0 as int;
    assert(0 <= h < 6);
    lemma_buf(mem, nr, a, vs, i);
    assert(argp(c, ks[h + 1]));
    assert(num_arg(vs[h + 1]) == Ok::<nat, Er>(a[h])) by { assert(num_arg(vs[h + 1]) is Ok); }
    if n > 0 { assert forall|z: nat| #[trigger] kr_pub(labs(c, rm, mem), mem, a[h], z) by { lemma_krp(c, rm, mem, ks, vs, h + 1, n, a[h], z); } }
    assert(kr_pub(labs(c, rm, mem), mem, a[h], n)) by { if n == 0 { reveal(kr_pub); } }
    lemma_wout(c, rm, mem, ks, vs, h + 1, false, a[h], n);
}

/// The buffers a call writes are public numbers' too.
pub open spec fn outs_ok(c: Cert, rm: Rm, mem: Mem, sec: bool, outs: Seq<(nat, nat)>) -> bool { forall|i: int| 0 <= i < outs.len() ==> wout(c, rm, mem, sec, (#[trigger] outs[i]).0, outs[i].1) }

proof fn lemma_cplain(c: Cert, rm: Rm, mem: Mem, ks: Seq<Cs>, vs: Seq<EV>, nr: nat)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        well(mem),
        avs(c, rm, mem, ks, vs),
        ks.len() == 7,
        sys_def(mem, vs),
        nr == num_arg(vs[0])->Ok_0,
        forall|h: int| 1 <= h < 7 ==> argp(c, #[trigger] ks[h]),
    ensures
        call_pub(labs(c, rm, mem), mem, nr, args_of(vs)),
        scall(mem, nr, args_of(vs)) matches Some(q) ==> outs_ok(c, rm, mem, false, q.outs),
{
    hide(mok); hide(regs_ok); hide(well); hide(avs); hide(names); hide(num_arg); hide(argp); hide(labs); hide(kr_pub); hide(wout); hide(kread); hide(can_w); hide(outs_apart); hide(le4); hide(cstr); hide(named);
    let a = args_of(vs);
    let bs = bufs(mem, nr, a);
    let lm = labs(c, rm, mem);
    if bs.len() > 0 { lemma_cbuf(c, rm, mem, ks, vs, nr, 0); }
    if bs.len() > 1 { lemma_cbuf(c, rm, mem, ks, vs, nr, 1); }
    if bs.len() > 2 { lemma_cbuf(c, rm, mem, ks, vs, nr, 2); }
    if nr == nr_openat() {
        assert(str_pub(lm, mem, a[1])) by {
            assert(bs[0] == (1nat, 1nat));
            lemma_buf(mem, nr, a, vs, 0);
            assert forall|i: nat, j: nat| #[trigger] cstr(mem, a[1], i) && #[trigger] cstr(mem, a[1], j) implies i == j by { assert(num_arg(vs[2]) is Ok); lemma_one_end(mem, vs[2], a[1], i, j); }
        }
    }
}

/// `read` and `getrandom`.
proof fn lemma_cfill(c: Cert, rm: Rm, mem: Mem, ks: Seq<Cs>, vs: Seq<EV>, nr: nat, sec: bool)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        well(mem),
        avs(c, rm, mem, ks, vs),
        ks.len() == 7,
        sys_def(mem, vs),
        nr == num_arg(vs[0])->Ok_0,
        fills(Some(nr)),
        aptr(ks[if nr == 0 { 2 } else { 1 }]) matches Some(d) && rnum(c, d) && (sec ==> rsec(c, d)),
    ensures
        call_pub(labs(c, rm, mem), mem, nr, args_of(vs)),
        scall(mem, nr, args_of(vs)) matches Some(q) ==> outs_ok(c, rm, mem, sec, q.outs),
{
    hide(mok); hide(regs_ok); hide(well); hide(avs); hide(names); hide(num_arg); hide(rsec); hide(rnum); hide(aptr); hide(labs); hide(wout); hide(can_w); hide(named);
    let a = args_of(vs);
    let h: int = if nr == 0 { 1 } else { 0 };
    let n = if nr == 0 { a[2] } else { a[1] };
    assert(bufs(mem, nr, a)[0] == (h as nat, n));
    lemma_buf(mem, nr, a, vs, 0);
    assert(num_arg(vs[h + 1]) is Ok);
    lemma_wout(c, rm, mem, ks, vs, h + 1, sec, a[h], n);
}

/// What the certificate asks, at the number the run has.
proof fn lemma_asys0(c: Cert, rm: Rm, mem: Mem, hot: bool, ks: Seq<Cs>, vs: Seq<EV>, sec: bool)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        well(mem),
        avs(c, rm, mem, ks, vs),
        asys(c, hot, ks),
        sys_def(mem, vs),
        sec ==> hot && fills(Some(num_arg(vs[0])->Ok_0)),
    ensures
        ({
            let (nr, a) = (num_arg(vs[0])->Ok_0, args_of(vs));
            call_pub(labs(c, rm, mem), mem, nr, a) && (scall(mem, nr, a) matches Some(q) ==> outs_ok(c, rm, mem, sec, q.outs))
        }),
{
    hide(mok); hide(regs_ok); hide(well); hide(named); hide(rsec); hide(rpub); hide(rnum); hide(aptr); hide(labs); hide(scall); hide(call_pub); hide(kval); hide(raw); hide(wf); hide(pds_ok); hide(outs_ok); hide(nos);
    let nr = num_arg(vs[0])->Ok_0;
    assert(vok(c, rm, mem, ks[0], vs[0].bs) && num_arg(vs[0]) is Ok);
    assert(kval(ks[0]) is Some ==> kval(ks[0]) == Some(nr)) by { reveal(raw); lemma_kval(rm, ks[0], vs[0].bs); }
    let h: int = if nr == 0 { 2 } else { 1 };
    if fills(kval(ks[0])) { assert(aptr(ks[h]) is Some); lemma_cfill(c, rm, mem, ks, vs, nr, sec); } else {
        assert(!sec);
        assert forall|i: int| 1 <= i < 7 implies argp(c, #[trigger] ks[i]) by { assert(aptr(ks[i]) is Some); }
        lemma_cplain(c, rm, mem, ks, vs, nr);
    }
}

/// Memory after a call.
proof fn lemma_asys1(c: Cert, rm: Rm, e: EEnv, mem: Mem, io: Io, vs: Seq<EV>)
    requires
        mok(c, rm, mem),
        scall(mem, num_arg(vs[0])->Ok_0, args_of(vs)) matches Some(q) ==> outs_ok(c, rm, mem, false, q.outs),
    ensures
        sys_leaf(e, mem, io, vs) matches LRes::Val(m2, _, x) ==> kpt(c, rm, mem, m2) && plain(x),
{
    hide(mok); hide(scall); hide(named); hide(num_arg); hide(write_outs); hide(delivered); hide(ret_ok); hide(map_ok); hide(wout); hide(enc); hide(kpt); hide(total);
    assert forall|v: nat| plain(#[trigger] enc(v, 8, None)) by { lemma_enc_plain(v, 8); }
    let (nr, a) = (num_arg(vs[0])->Ok_0, args_of(vs));
    if let LRes::Val(m2, _, _) = sys_leaf(e, mem, io, vs) {
        if nr == nr_mmap() { lemma_maps(c, rm, mem, m2); } else {
            let q = scall(mem, nr, a)->Some_0;
            let r = (e.io)(io, IoCall { nr: nr as u64, args: q.args, sent: q.sent });
            let ns = delivered(nr, q.outs, r)->Some_0;
            lemma_cwrites(c, rm, mem, q.outs, ns, r.got, ns.len());
        }
    }
}

/// More maps leave the objects as they are.
proof fn lemma_maps(c: Cert, rm: Rm, mem: Mem, m2: Mem)
    requires
        mok(c, rm, mem),
        m2.objs == mem.objs,
    ensures
        kpt(c, rm, mem, m2),
{
    hide(raw);
    assert(rm.is_prefix_of(rm));
    assert forall|k: int| 0 <= k < rm.len() implies (#[trigger] rm[k]) < c.regs@.len() && ook(c, rm, m2, reg_of(c, rm[k]), m2.objs[k]) by {
        assert(ook(c, rm, mem, reg_of(c, rm[k]), mem.objs[k]));
        lemma_raw_later(c, rm, rm, mem, m2, cut(reg_of(c, rm[k]), 0, mem.objs[k].size), mem.objs[k].bytes);
    }
    assert(labs(c, rm, m2) =~= labs(c, rm, mem));
}

/// **A system call**, as the certificate says.
pub proof fn lemma_asys(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, io: Io, se: Set<nat>, hot: bool, ga: Option<GenericArgs>, ks: Seq<Cs>, vs: Seq<EV>, rt: Ty, g: usize)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        well(mem),
        avs(c, rm, mem, ks, vs),
        asys(c, hot, ks),
        se_ok(se, io, hot, num_arg(vs[0])->Ok_0, sys_leaf(e, mem, io, vs)),
        lenr(sys_leaf(e, mem, io, vs), 8),
    ensures
        ({
            let (k, r, nw) = (num(8, true), sys_leaf(e, mem, io, vs), lnw(c, Leaf::Syscall, vs, g));
            leaf_to(se, m, e, labs(c, rm, mem), mem, io, Leaf::Syscall, ga, clsss(ks), vs, rt, clss(k), nw) && lfok(c, rm, mem, g, nw, k, r)
        }),
{
    hide(mok); hide(regs_ok); hide(well); hide(avs); hide(sys_def); hide(scall); hide(call_pub); hide(num_arg); hide(labs); hide(sys_leaf); hide(lfok); hide(lout); hide(kval); hide(rsec); hide(rpub); hide(rnum); hide(aptr);
    hide(wout); hide(kw_sec); hide(kpt); hide(clss);
    let (nr, a) = (num_arg(vs[0])->Ok_0, args_of(vs));
    let r = sys_leaf(e, mem, io, vs);
    let sec = se.contains(io.len()) && nr != nr_mmap();
    assert(vs.len() == 7) by { reveal(avs); }
    lemma_nosn_pbs(ks);
    lemma_num_cls(8, true);
    if sys_def(mem, vs) {
        assert(sec ==> hot && fills(Some(nr))) by { reveal(sys_leaf); reveal(sys_def); if sec { if let LRes::Val(_, io2, _) = r { assert(io2.len() == io.len() + 1); } } }
        lemma_asys0(c, rm, mem, hot, ks, vs, sec);
        if let Some(q) = scall(mem, nr, a) { assert(outs_ok(c, rm, mem, false, q.outs)) by { reveal(wout); assert forall|i: int| 0 <= i < q.outs.len() implies wout(c, rm, mem, false, (#[trigger] q.outs[i]).0, q.outs[i].1) by { assert(wout(c, rm, mem, sec, q.outs[i].0, q.outs[i].1)); } } }
        lemma_asys1(c, rm, e, mem, io, vs);
        if sec { if let Some(q) = scall(mem, nr, a) { assert(outs_sec(labs(c, rm, mem), mem, q.outs)) by { reveal(wout); assert forall|i: int| 0 <= i < q.outs.len() implies kw_sec(labs(c, rm, mem), mem, (#[trigger] q.outs[i]).0, q.outs[i].1) by { assert(wout(c, rm, mem, sec, q.outs[i].0, q.outs[i].1)); } } } }
    } else { assert(!(r is Val)) by { reveal(sys_leaf); reveal(sys_def); } }
    lemma_lkept(c, rm, mem, g, lnw(c, Leaf::Syscall, vs, g), r, 8, true);
    assert(clss(num(8, true)).len() == 8) by { reveal(clss); }
}

} // verus!
