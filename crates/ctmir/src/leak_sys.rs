//! **Two runs' system calls.** The environments answer alike, but for the bytes delivered at the positions `se` of the
//! exchange: there they may differ in value, not in number. What the program hands over is public, so the two histories stay
//! alike; what a secret call delivers goes to secret bytes.
#[allow(unused_imports)]
use crate::leak_ev::*;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{find, find_from};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::lemma_enc;
#[allow(unused_imports)]
use crate::sem_eff_leaf::*;
#[allow(unused_imports)]
use crate::sem_eff_sys::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ histories and environments

/// Two answers: one result, and as many bytes; the same ones unless the call is secret.
pub open spec fn rq(s: bool, a: IoRet, b: IoRet) -> bool { a.ret == b.ret && a.got.len() == b.got.len() && (!s ==> a.got == b.got) }

/// **Two histories that differ only in what the calls at `se` delivered.**
pub open spec fn ioq(se: Set<nat>, i: Io, j: Io) -> bool {
    i.len() == j.len() && forall|k: int| 0 <= k < i.len() ==> (#[trigger] i[k]).0 == j[k].0 && rq(se.contains(k as nat), i[k].1, j[k].1)
}

/// **Two environments that differ only in what the calls at `se` deliver.**
pub open spec fn ef(se: Set<nat>, e: EEnv, f: EEnv) -> bool {
    ee(e, f) && forall|i: Io, j: Io, q: IoCall| ioq(se, i, j) ==> rq(se.contains(i.len()), #[trigger] (e.io)(i, q), #[trigger] (f.io)(j, q))
}

pub proof fn lemma_ioq_push(se: Set<nat>, i: Io, j: Io, q: IoCall, r: IoRet, s: IoRet)
    requires
        ioq(se, i, j),
        rq(se.contains(i.len()), r, s),
    ensures
        ioq(se, i.push((q, r)), j.push((q, s))),
{
    let (a, b) = (i.push((q, r)), j.push((q, s)));
    assert forall|k: int| 0 <= k < a.len() implies (#[trigger] a[k]).0 == b[k].0 && rq(se.contains(k as nat), a[k].1, b[k].1) by { if k < i.len() { assert(i[k].0 == j[k].0); } }
}

// ------------------------------------------------------------------ memory by address

proof fn lemma_find_same(a: Seq<Obj>, c: Seq<Obj>, p: spec_fn(Obj) -> bool, i: nat)
    requires
        a.len() == c.len(),
        forall|k: int| 0 <= k < a.len() ==> p(#[trigger] a[k]) == p(c[k]),
    ensures
        find_from(a, p, i) == find_from(c, p, i),
        find_from(a, p, i) matches Some(k) ==> k < a.len() && p(a[k as int]),
    decreases a.len() - i,
{
    if i < a.len() { assert(p(a[i as int]) == p(c[i as int])); lemma_find_same(a, c, p, i + 1); }
}

/// The kernel finds the same object in both runs.
pub proof fn lemma_obj_at(lm: Lm, a: Mem, c: Mem, p: nat, n: nat, w: bool)
    requires
        ml(lm, a, c),
    ensures
        obj_at(a, p, n, w) == obj_at(c, p, n, w),
        obj_at(a, p, n, w) matches Some(k) ==> k < lm.len() && holds(a.objs[k as int], p, n, w) && ob(lm[k as int], a.objs[k as int], c.objs[k as int]),
{
    let h = |o: Obj| holds(o, p, n, w);
    assert forall|k: int| 0 <= k < lm.len() implies h(#[trigger] a.objs[k]) == h(c.objs[k]) by { assert(ob(lm[k], a.objs[k], c.objs[k])); }
    lemma_find_same(a.objs, c.objs, h, 0);
    if let Some(k) = obj_at(a, p, n, w) { assert(ob(lm[k as int], a.objs[k as int], c.objs[k as int])); }
}

/// What the kernel reads at `p` is public.
pub open spec fn kr_pub(lm: Lm, mem: Mem, p: nat, n: nat) -> bool {
    n > 0 ==> (obj_at(mem, p, n, false) matches Some(k) ==> pb(cpart(lm[k as int], (p - mem.objs[k as int].addr) as nat, n)))
}

/// What a secret call writes at `p` goes to secret bytes.
pub open spec fn kw_sec(lm: Lm, mem: Mem, p: nat, n: nat) -> bool {
    n > 0 ==> (obj_at(mem, p, n, true) matches Some(k) ==> alls(cpart(lm[k as int], (p - mem.objs[k as int].addr) as nat, n)))
}

pub proof fn lemma_kread(lm: Lm, a: Mem, c: Mem, p: nat, n: nat)
    requires
        ml(lm, a, c),
        kr_pub(lm, a, p, n),
    ensures
        kread(a, p, n) == kread(c, p, n),
{
    lemma_obj_at(lm, a, c, p, n, false);
    if n > 0 {
        if let Some(k) = obj_at(a, p, n, false) {
            let (o, q) = (a.objs[k as int], c.objs[k as int]);
            let off = (p - o.addr) as nat;
            lemma_lo_part(lm[k as int], o.bytes, q.bytes, off, n);
            lemma_lo_pub(cpart(lm[k as int], off, n), part(o.bytes, off, n), part(q.bytes, off, n));
        }
    }
}

/// A delivery keeps every object where it is.
pub proof fn lemma_kwrite_at(mem: Mem, p: nat, n: nat, x: Seq<u8>, p2: nat, n2: nat, w: bool)
    ensures
        obj_at(kwrite(mem, p, n, x), p2, n2, w) == obj_at(mem, p2, n2, w),
        kwrite(mem, p, n, x).objs.len() == mem.objs.len(),
        forall|k: int| 0 <= k < mem.objs.len() ==> (#[trigger] kwrite(mem, p, n, x).objs[k]).addr == mem.objs[k].addr,
{
    let m1 = kwrite(mem, p, n, x);
    let h = |o: Obj| holds(o, p2, n2, w);
    assert(m1.objs.len() == mem.objs.len());
    assert forall|k: int| 0 <= k < mem.objs.len() implies h(#[trigger] m1.objs[k]) == h(mem.objs[k]) by { }
    lemma_find_same(m1.objs, mem.objs, h, 0);
}

pub proof fn lemma_kwrite(lm: Lm, a: Mem, c: Mem, p: nat, n: nat, x: Seq<u8>, y: Seq<u8>)
    requires
        ml(lm, a, c),
        x.len() == y.len(),
        x == y || kw_sec(lm, a, p, n),
    ensures
        ml(lm, kwrite(a, p, n, x), kwrite(c, p, n, y)),
{
    lemma_obj_at(lm, a, c, p, n, true);
    if n > 0 {
        if let Some(k) = obj_at(a, p, n, true) {
            let (o, q) = (a.objs[k as int], c.objs[k as int]);
            let l = lm[k as int];
            let off = (p - o.addr) as nat;
            let (u, v) = (Seq::new(n, |i: int| if i < x.len() { AB::By(x[i], None) } else { AB::Un }), Seq::new(n, |i: int| if i < y.len() { AB::By(y[i], None) } else { AB::Un }));
            assert forall|i: int| 0 <= i < n implies bg(#[trigger] cpart(l, off, n)[i], u[i], v[i]) by { }
            lemma_lo_over(l, o.bytes, q.bytes, off, n, u, v);
            let (a1, c1) = (put_bytes(a, k, off, u), put_bytes(c, k, off, v));
            assert forall|j: int| 0 <= j < lm.len() implies ob(#[trigger] lm[j], a1.objs[j], c1.objs[j]) by { assert(ob(lm[j], a.objs[j], c.objs[j])); }
        }
    }
}

/// The deliveries of one call.
pub open spec fn outs_sec(lm: Lm, mem: Mem, outs: Seq<(nat, nat)>) -> bool { forall|i: int| 0 <= i < outs.len() ==> kw_sec(lm, mem, (#[trigger] outs[i]).0, outs[i].1) }

proof fn lemma_total(ns: Seq<nat>, k: nat, j: nat)
    requires
        k <= j <= ns.len(),
    ensures
        total(ns, k) <= total(ns, j),
    decreases j,
{
    if k < j { lemma_total(ns, k, (j - 1) as nat); }
}

pub proof fn lemma_write_outs(lm: Lm, a: Mem, c: Mem, outs: Seq<(nat, nat)>, ns: Seq<nat>, x: Seq<u8>, y: Seq<u8>, k: nat)
    requires
        ml(lm, a, c),
        x.len() == y.len(),
        x.len() == total(ns, ns.len()),
        x == y || outs_sec(lm, a, outs),
    ensures
        ml(lm, write_outs(a, outs, ns, x, k), write_outs(c, outs, ns, y, k)),
        write_outs(a, outs, ns, x, k).objs.len() == a.objs.len(),
        forall|j: int| 0 <= j < a.objs.len() ==> (#[trigger] write_outs(a, outs, ns, x, k).objs[j]).addr == a.objs[j].addr,
        forall|p: nat, n: nat, w: bool| #[trigger] obj_at(write_outs(a, outs, ns, x, k), p, n, w) == obj_at(a, p, n, w),
    decreases k,
{
    if k > 0 && k <= outs.len() && k <= ns.len() {
        let j = (k - 1) as nat;
        lemma_write_outs(lm, a, c, outs, ns, x, y, j);
        lemma_total(ns, k, ns.len());
        let at = total(ns, j);
        let (a1, c1) = (write_outs(a, outs, ns, x, j), write_outs(c, outs, ns, y, j));
        let (u, v) = (x.subrange(at as int, (at + ns[j as int]) as int), y.subrange(at as int, (at + ns[j as int]) as int));
        let (p, n) = outs[j as int];
        if x != y {
            assert(kw_sec(lm, a, outs[j as int].0, outs[j as int].1));
            assert(obj_at(a1, p, n, true) == obj_at(a, p, n, true));
            if n > 0 { if let Some(i) = obj_at(a, p, n, true) { lemma_obj_at(lm, a, c, p, n, true); assert(a1.objs[i as int].addr == a.objs[i as int].addr); } }
        }
        lemma_kwrite(lm, a1, c1, p, n, u, v);
        assert forall|p2: nat, n2: nat, w: bool| #[trigger] obj_at(write_outs(a, outs, ns, x, k), p2, n2, w) == obj_at(a, p2, n2, w) by { lemma_kwrite_at(a1, p, n, u, p2, n2, w); }
        lemma_kwrite_at(a1, p, n, u, 0, 0, false);
        assert forall|i: int| 0 <= i < a.objs.len() implies (#[trigger] write_outs(a, outs, ns, x, k).objs[i]).addr == a.objs[i].addr by { assert(kwrite(a1, p, n, u).objs[i].addr == a1.objs[i].addr); }
    }
}

// ------------------------------------------------------------------ a call

/// The string at `p` is public, and has one end (objects that overlap could give it two).
pub open spec fn str_pub(lm: Lm, mem: Mem, p: nat) -> bool {
    (forall|n: nat| n <= 4096 ==> #[trigger] kr_pub(lm, mem, p, n)) && forall|i: nat, j: nat| #[trigger] cstr(mem, p, i) && #[trigger] cstr(mem, p, j) ==> i == j
}

/// What call `nr` on `a` hands over is public.
pub open spec fn call_pub(lm: Lm, mem: Mem, nr: nat, a: Seq<nat>) -> bool {
    if nr == nr_write() { kr_pub(lm, mem, a[1], a[2]) }
    else if nr == nr_bind() { kr_pub(lm, mem, a[1], low32(a[2])) }
    else if nr == nr_setsockopt() { kr_pub(lm, mem, a[3], low32(a[4])) }
    else if nr == nr_sendto() { kr_pub(lm, mem, a[1], a[2]) && kr_pub(lm, mem, a[4], low32(a[5])) }
    else if nr == nr_recvfrom() { kr_pub(lm, mem, a[5], 4) }
    else if nr == nr_openat() { str_pub(lm, mem, a[1]) }
    else if nr == nr_ppoll() { kr_pub(lm, mem, a[0], low32(a[1]) * 8) && kr_pub(lm, mem, a[2], if a[2] == 0 { 0nat } else { 16 }) }
    else { true }
}

pub proof fn lemma_scall(lm: Lm, a: Mem, c: Mem, nr: nat, v: Seq<nat>)
    requires
        ml(lm, a, c),
        v.len() == 6,
        call_pub(lm, a, nr, v),
    ensures
        scall(a, nr, v) == scall(c, nr, v),
{
    hide(kread);
    hide(obj_at);
    hide(kr_pub);
    assert forall|p: nat, n: nat| #[trigger] can_w(a, p, n) == can_w(c, p, n) by { lemma_obj_at(lm, a, c, p, n, true); }
    if nr == nr_write() { lemma_kread(lm, a, c, v[1], v[2]); }
    else if nr == nr_bind() { lemma_kread(lm, a, c, v[1], low32(v[2])); }
    else if nr == nr_setsockopt() { lemma_kread(lm, a, c, v[3], low32(v[4])); }
    else if nr == nr_sendto() { lemma_kread(lm, a, c, v[1], v[2]); lemma_kread(lm, a, c, v[4], low32(v[5])); }
    else if nr == nr_recvfrom() { lemma_kread(lm, a, c, v[5], 4); }
    else if nr == nr_ppoll() { lemma_kread(lm, a, c, v[0], low32(v[1]) * 8); lemma_kread(lm, a, c, v[2], if v[2] == 0 { 0nat } else { 16 }); }
    else if nr == nr_openat() { lemma_openat(lm, a, c, v[1]); }
}

proof fn lemma_openat(lm: Lm, a: Mem, c: Mem, p: nat)
    requires
        ml(lm, a, c),
        str_pub(lm, a, p),
    ensures
        (exists|n: nat| cstr(a, p, n)) == (exists|n: nat| cstr(c, p, n)),
        (exists|n: nat| cstr(a, p, n)) ==> (choose|n: nat| cstr(a, p, n)) == (choose|n: nat| cstr(c, p, n)) && kread(a, p, choose|n: nat| cstr(a, p, n)) == kread(c, p, choose|n: nat| cstr(c, p, n)),
{
    assert forall|n: nat| #[trigger] cstr(a, p, n) == cstr(c, p, n) by { if n < 4096 { assert(kr_pub(lm, a, p, n + 1)); lemma_kread(lm, a, c, p, n + 1); } }
    if exists|n: nat| cstr(a, p, n) {
        let n = choose|n: nat| cstr(a, p, n);
        assert(cstr(c, p, n));
        let n2 = choose|n: nat| cstr(c, p, n);
        assert(cstr(a, p, n2));
        assert(kr_pub(lm, a, p, n));
        lemma_kread(lm, a, c, p, n);
    }
    if exists|n: nat| cstr(c, p, n) {
        let n = choose|n: nat| cstr(c, p, n);
        assert(cstr(a, p, n));
    }
}

/// The numbers of a system call's arguments.
pub open spec fn args_of(vs: Seq<EV>) -> Seq<nat> { Seq::new(6, |i: int| num_arg(vs[i + 1])->Ok_0) }

/// The call's arguments are numbers, and its buffers lie in the objects its pointers name.
pub open spec fn sys_def(mem: Mem, vs: Seq<EV>) -> bool { (forall|i: int| 0 <= i < 7 ==> num_arg(#[trigger] vs[i]) is Ok) && named(mem, num_arg(vs[0])->Ok_0, args_of(vs), vs) }

/// **The rule of a system call** that is defined: its arguments are the same in both runs, what it hands over is public, and a call at a position
/// of `se` is a `read` or a `getrandom` into secret bytes. An `mmap` is no exchange.
pub open spec fn sys_to(se: Set<nat>, lm: Lm, mem: Mem, io: Io, vs: Seq<EV>) -> bool {
    let (nr, a) = (num_arg(vs[0])->Ok_0, args_of(vs));
    vs.len() == 7 && (sys_def(mem, vs) ==> call_pub(lm, mem, nr, a) && (se.contains(io.len()) && nr != nr_mmap() ==> (nr == nr_read() || nr == nr_random()) && (scall(mem, nr, a) matches Some(c) ==> outs_sec(lm, mem, c.outs))))
}

/// A leaf's results in the two runs: the value has classes `k`, the objects classes `lm`.
pub open spec fn rl(se: Set<nat>, lm: Lm, k: Seq<Cb>, r: LRes, s: LRes) -> bool {
    r matches LRes::Err(Er::Ub(_)) || s matches LRes::Err(Er::Ub(_)) || match (r, s) {
        (LRes::Val(a, i, x), LRes::Val(c, j, y)) => ml(lm, a, c) && ioq(se, i, j) && lo(k, x, y),
        (LRes::Exit(i), LRes::Exit(j)) => ioq(se, i, j),
        (LRes::Err(x), LRes::Err(y)) => x == y,
        _ => false,
    }
}

proof fn lemma_undef(e: EEnv, mem: Mem, io: Io, vs: Seq<EV>)
    requires
        !sys_def(mem, vs),
    ensures
        sys_leaf(e, mem, io, vs) matches LRes::Err(Er::Ub(_)),
{
    hide(scall);
    if forall|i: int| 0 <= i < 7 ==> num_arg(#[trigger] vs[i]) is Ok { assert(bufs(mem, nr_mmap(), args_of(vs)).len() == 0); }
}

pub proof fn lemma_sys(se: Set<nat>, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, io: Io, jo: Io, vs: Seq<EV>, k: Seq<Cb>)
    requires
        ef(se, e, f),
        ml(lm, a, c),
        ioq(se, io, jo),
        sys_to(se, lm, a, io, vs),
        k.len() == 8,
    ensures
        rl(se, lm, k, sys_leaf(e, a, io, vs), sys_leaf(f, c, jo, vs)),
{
    hide(scall);
    hide(call_pub);
    let (nr, v) = (num_arg(vs[0])->Ok_0, args_of(vs));
    if !sys_def(a, vs) { lemma_undef(e, a, io, vs); return; }
    if nr == nr_mmap() {
        lemma_lo_enc(k, (e.map)(a.maps, v[1]), (e.map)(a.maps, v[1]), 8);
        return;
    }
    lemma_scall(lm, a, c, nr, v);
    if let Some(q0) = scall(a, nr, v) {
        let q = IoCall { nr: nr as u64, args: q0.args, sent: q0.sent };
        let (r, s) = ((e.io)(io, q), (f.io)(jo, q));
        assert(rq(se.contains(io.len()), r, s));
        lemma_ioq_push(se, io, jo, q, r, s);
        assert(delivered(nr, q0.outs, r) == delivered(nr, q0.outs, s));
        if let Some(ns) = delivered(nr, q0.outs, r) {
            if r.got.len() == total(ns, ns.len()) { lemma_write_outs(lm, a, c, q0.outs, ns, r.got, s.got, ns.len()); }
            lemma_lo_enc(k, r.ret as nat, s.ret as nat, 8);
        }
    }
}

pub proof fn lemma_exit(se: Set<nat>, e: EEnv, f: EEnv, lm: Lm, io: Io, jo: Io, v: EV, k: Seq<Cb>)
    requires
        ef(se, e, f),
        ioq(se, io, jo),
    ensures
        rl(se, lm, k, exit_leaf(e, io, v), exit_leaf(f, jo, v)),
{
    if let Ok(n) = num_arg(v) {
        let q = IoCall { nr: nr_exit() as u64, args: seq![u(low32(n))], sent: seq![] };
        assert(rq(se.contains(io.len()), (e.io)(io, q), (f.io)(jo, q)));
        lemma_ioq_push(se, io, jo, q, (e.io)(io, q), (f.io)(jo, q));
    }
}

} // verus!
