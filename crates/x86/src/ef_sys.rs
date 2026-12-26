//! **A system call under the relation on memory** (docs/x86/calls.md §2.1, stage E7). MIR's `sys_leaf` is a function of MIR's memory and addresses, `sys::sys_pre` and
//! `sys_post` speak of the machine's. Where the arguments stand for the same numbers and buffers (`args_ok`), a call that MIR may make the machine may
//! make (`thm_sys_pre`), both hand over the same, and what the kernel answered the machine is an answer for MIR after which the memories are
//! related (`thm_sys`, `thm_mmap`).
//!
//! Asked of the caller, for MIR says nothing of it: bytes that are sent are no part of a pointer (`plain`), for they would be another number in MIR.
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::ef_out::*;
#[cfg(verus_keep_ghost)]
use crate::ef_wrote::lemma_own_same;
#[cfg(verus_keep_ghost)]
use crate::eff::call_in;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::eff_abi::{Known, Lie};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, mapped, state_ok, wrap, writable};
#[cfg(verus_keep_ghost)]
use crate::sys::*;
#[cfg(verus_keep_ghost)]
use crate::ef_one::lone;
use ctmir::sem_eff::{Mem, EV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::enc;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{num_arg, LRes};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_sys as es;
use ctmir::sem_eff_sys::SCall;
#[cfg(verus_keep_ghost)]
use crate::ef_stir::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::later;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::in_maps;
use vstd::prelude::*;

verus! {

// ---- which argument is what ----

/// The length of the buffer whose address argument `k` of call `nr` is; `None`: the argument is a number.
pub open spec fn ptr_len(mem: Mem, nr: nat, a: Seq<nat>, k: int) -> Option<nat> {
    if nr == es::nr_read() || nr == es::nr_write() { if k == 1 { Some(a[2]) } else { None } }
    else if nr == es::nr_fstat() { if k == 1 { Some(144nat) } else { None } }
    else if nr == es::nr_clock() { if k == 1 { Some(16nat) } else { None } }
    else if nr == es::nr_bind() { if k == 1 { Some(es::low32(a[2])) } else { None } }
    else if nr == es::nr_setsockopt() { if k == 3 { Some(es::low32(a[4])) } else { None } }
    else if nr == es::nr_sendto() { if k == 1 { Some(a[2]) } else if k == 4 { Some(es::low32(a[5])) } else { None } }
    else if nr == es::nr_recvfrom() { if k == 1 { Some(a[2]) } else if k == 5 { Some(4nat) } else if k == 4 { Some(es::le4(es::kread(mem, a[5], 4)->Some_0)) } else { None } }
    else if nr == es::nr_openat() { if k == 1 { Some((choose|n: nat| es::cstr(mem, a[1], n)) + 1) } else { None } }
    else if nr == es::nr_ppoll() { if k == 0 { Some(es::low32(a[1]) * 8) } else if k == 2 { Some(if a[2] == 0 { 0nat } else { 16 }) } else { None } }
    else if nr == es::nr_random() { if k == 0 { Some(a[1]) } else { None } }
    else { None }
}

/// The kernel reads that buffer.
pub open spec fn takes(nr: nat, k: int) -> bool {
    nr == es::nr_write() || nr == es::nr_bind() || nr == es::nr_setsockopt() || nr == es::nr_sendto() || nr == es::nr_openat() || nr == es::nr_ppoll() || (nr == es::nr_recvfrom() && k == 5)
}

pub open spec fn arg_ok(kn: Known, mem: Mem, l: Lie, nr: nat, a: Seq<nat>, c: MState, k: int) -> bool {
    match ptr_len(mem, nr, a, k) {
        None => arg(c, k) == a[k],
        Some(n) => buf(kn, mem, l, a[k], arg(c, k), n) && (takes(nr, k) ==> plain(mem, a[k], n)),
    }
}

/// The machine, in `c` at its SYSCALL, asks for what MIR asks for by the number `nr` and the arguments `a`.
pub open spec fn args_ok(kn: Known, mem: Mem, l: Lie, nr: nat, a: Seq<nat>, c: MState) -> bool {
    state_ok(c) && c.gpr[0] == nr && a.len() == 6 && forall|k: int| 0 <= k < 6 ==> #[trigger] arg_ok(kn, mem, l, nr, a, c, k)
}

/// Where the machine has the buffers of `es::scall`, in its order.
pub open spec fn outs_at(nr: nat, c: MState) -> Seq<u64> {
    if nr == es::nr_read() || nr == es::nr_fstat() || nr == es::nr_clock() { seq![arg(c, 1)] }
    else if nr == es::nr_recvfrom() { seq![arg(c, 1), arg(c, 5), arg(c, 4)] }
    else if nr == es::nr_ppoll() { seq![arg(c, 0), arg(c, 2)] }
    else if nr == es::nr_random() { seq![arg(c, 0)] }
    else { seq![] }
}

/// recvfrom's room for the address, and where it says so.
pub open spec fn addr_ok(mem: Mem, a: Seq<nat>, c: MState) -> bool { addr_cap(c) == es::le4(es::kread(mem, a[5], 4)->Some_0) && arg(c, 5) + 4 <= u64::MAX }

/// The two sides of a call before it is made.
pub open spec fn sent_ok(kn: Known, mem: Mem, l: Lie, nr: nat, c: MState, sc: SCall) -> bool {
    &&& sys_pre(c) && io_args(c) == sc.args && io_sent(c) == sc.sent
    &&& outs_ok(kn, mem, l, sc.outs, outs_at(nr, c))
    &&& forall|x: u64| #[trigger] in_outputs(c, x) ==> exists|k: int| 0 <= k < sc.outs.len() && outs_at(nr, c)[k] <= x < outs_at(nr, c)[k] + (#[trigger] sc.outs[k]).1
}

// ---- words of four bytes ----

proof fn lemma_le4(s: MState, p: u64)
    requires p + 4 <= u64::MAX,
    ensures le_bytes(s.mem, p, 4) == es::le4(bytes(s, p, 4)),
{
    reveal_with_fuel(le_bytes, 5);
    assert(wrap(p + 0) == p);
    assert(wrap(p + 1) == p + 1);
    assert(wrap(p + 2) == p + 2);
    assert(wrap(p + 3) == p + 3);
    assert(wrap(p + 4) == p + 4);
}

// ---- strings ----

proof fn lemma_less(kn: Known, mem: Mem, l: Lie, a: nat, m: u64, n: nat)
    requires lone(mem), buf(kn, mem, l, a, m, n + 1), plain(mem, a, n + 1), es::kread(mem, a, n + 1) is Some, es::kread(mem, a, n) is Some,
    ensures buf(kn, mem, l, a, m, n), plain(mem, a, n),
{
    let id = choose|id: nat| #[trigger] lies(kn, mem, l, a, m, n + 1, id);
    assert(lies(kn, mem, l, a, m, n, id));
    if n > 0 {
        lemma_found(kn, mem, l, a, m, n + 1, id, false);
        lemma_found(kn, mem, l, a, m, n, id, false);
        let o = mem.objs[id as int];
        assert forall|i: int| 0 <= i < n implies (#[trigger] o.bytes[a - o.addr + i] matches ctmir::sem_eff::AB::By(_, p) ==> p is None) by {}
    }
}

/// The path has the same length on both sides.
proof fn lemma_path(kn: Known, mem: Mem, l: Lie, s: MState, a: nat, m: u64)
    requires
        mem_rep(kn, mem, l, s), lone(mem), exists|n: nat| es::cstr(mem, a, n),
        buf(kn, mem, l, a, m, (choose|n: nat| es::cstr(mem, a, n)) + 1), plain(mem, a, (choose|n: nat| es::cstr(mem, a, n)) + 1),
    ensures
        cstr_at(s, m, cstr_len(s, m)), es::kread(mem, a, choose|n: nat| es::cstr(mem, a, n)) matches Some(q) ==> bytes(s, m, cstr_len(s, m)) == q,
{
    hide(mem_rep);
    let n = choose|n: nat| es::cstr(mem, a, n);
    let q = es::kread(mem, a, n + 1)->Some_0;
    lemma_kread(kn, mem, l, s, a, m, n + 1);
    assert(bytes(s, m, n + 1) == q);
    assert forall|k: int| 0 <= k <= n implies #[trigger] s.mem[wrap(m + k)] == q[k] by { assert(bytes(s, m, n + 1)[k] == q[k]); }
    assert(cstr_at(s, m, n));
    let r = cstr_len(s, m);
    assert(cstr_at(s, m, r));
    if r < n { assert(s.mem[wrap(m + r)] != 0); }
    if n < r { assert(s.mem[wrap(m + n)] != 0); }
    if es::kread(mem, a, n) is Some {
        lemma_less(kn, mem, l, a, m, n);
        lemma_kread(kn, mem, l, s, a, m, n);
    }
}

// ---- before the call ----

/// The calls with one buffer to write.
proof fn lemma_pre_out(kn: Known, mem: Mem, l: Lie, nr: nat, a: Seq<nat>, c: MState)
    requires
        mem_rep(kn, mem, l, c), lone(mem), args_ok(kn, mem, l, nr, a, c), es::scall(mem, nr, a) is Some,
        nr == es::nr_read() || nr == es::nr_fstat() || nr == es::nr_clock() || nr == es::nr_random(),
    ensures sent_ok(kn, mem, l, nr, c, es::scall(mem, nr, a)->Some_0),
{
    hide(mem_rep);
    hide(can_write);
    hide(buf);
    hide(es::can_w);
    let sc = es::scall(mem, nr, a)->Some_0;
    let k = if nr == es::nr_random() { 0int } else { 1int };
    assert(arg_ok(kn, mem, l, nr, a, c, 0) && arg_ok(kn, mem, l, nr, a, c, 1) && arg_ok(kn, mem, l, nr, a, c, 2));
    let n = ptr_len(mem, nr, a, k)->Some_0;
    lemma_can_w(kn, mem, l, c, a[k], arg(c, k), n);
    assert(io_args(c) =~= sc.args);
    assert(outputs(c) =~= seq![(arg(c, k), n)]);
    assert(sc.outs == seq![(a[k], n)]);
    assert forall|x: u64| #[trigger] in_outputs(c, x) implies exists|k: int| 0 <= k < sc.outs.len() && outs_at(nr, c)[k] <= x < outs_at(nr, c)[k] + (#[trigger] sc.outs[k]).1 by { assert(sc.outs[0].1 == n); }
}

/// The calls that read at most, and those without a buffer.
proof fn lemma_pre_in(kn: Known, mem: Mem, l: Lie, nr: nat, a: Seq<nat>, c: MState)
    requires
        mem_rep(kn, mem, l, c), lone(mem), args_ok(kn, mem, l, nr, a, c), es::scall(mem, nr, a) is Some,
        nr == es::nr_write() || nr == es::nr_close() || nr == es::nr_exit() || nr == es::nr_socket() || nr == es::nr_bind() || nr == es::nr_setsockopt() || nr == es::nr_sendto(),
    ensures sent_ok(kn, mem, l, nr, c, es::scall(mem, nr, a)->Some_0),
{
    hide(mem_rep);
    hide(can_read);
    hide(buf);
    hide(plain);
    hide(es::kread);
    let sc = es::scall(mem, nr, a)->Some_0;
    assert(arg_ok(kn, mem, l, nr, a, c, 0) && arg_ok(kn, mem, l, nr, a, c, 1) && arg_ok(kn, mem, l, nr, a, c, 2));
    assert(arg_ok(kn, mem, l, nr, a, c, 3) && arg_ok(kn, mem, l, nr, a, c, 4) && arg_ok(kn, mem, l, nr, a, c, 5));
    if ptr_len(mem, nr, a, 1) is Some { lemma_kread(kn, mem, l, c, a[1], arg(c, 1), ptr_len(mem, nr, a, 1)->Some_0); }
    if ptr_len(mem, nr, a, 3) is Some { lemma_kread(kn, mem, l, c, a[3], arg(c, 3), ptr_len(mem, nr, a, 3)->Some_0); }
    if ptr_len(mem, nr, a, 4) is Some { lemma_kread(kn, mem, l, c, a[4], arg(c, 4), ptr_len(mem, nr, a, 4)->Some_0); }
    assert(io_args(c) =~= sc.args);
    assert(io_sent(c) =~= sc.sent);
    assert(outputs(c).len() == 0 && sc.outs.len() == 0);
}

proof fn lemma_pre_open(kn: Known, mem: Mem, l: Lie, nr: nat, a: Seq<nat>, c: MState)
    requires mem_rep(kn, mem, l, c), lone(mem), args_ok(kn, mem, l, nr, a, c), es::scall(mem, nr, a) is Some, nr == es::nr_openat(),
    ensures sent_ok(kn, mem, l, nr, c, es::scall(mem, nr, a)->Some_0),
{
    hide(mem_rep);
    hide(buf);
    hide(plain);
    hide(es::kread);
    hide(es::cstr);
    hide(cstr_at);
    hide(cstr_len);
    let sc = es::scall(mem, nr, a)->Some_0;
    assert(arg_ok(kn, mem, l, nr, a, c, 0) && arg_ok(kn, mem, l, nr, a, c, 1) && arg_ok(kn, mem, l, nr, a, c, 2));
    lemma_path(kn, mem, l, c, a[1], arg(c, 1));
    assert(io_args(c) =~= sc.args);
    assert(outputs(c).len() == 0 && sc.outs.len() == 0);
}

proof fn lemma_pre_recv(kn: Known, mem: Mem, l: Lie, nr: nat, a: Seq<nat>, c: MState)
    requires mem_rep(kn, mem, l, c), lone(mem), args_ok(kn, mem, l, nr, a, c), es::scall(mem, nr, a) is Some, nr == es::nr_recvfrom(),
    ensures sent_ok(kn, mem, l, nr, c, es::scall(mem, nr, a)->Some_0), addr_ok(mem, a, c),
{
    hide(mem_rep);
    hide(can_write);
    hide(es::can_w);
    hide(es::kread);
    hide(es::outs_apart);
    let sc = es::scall(mem, nr, a)->Some_0;
    let cap = es::le4(es::kread(mem, a[5], 4)->Some_0);
    assert(arg_ok(kn, mem, l, nr, a, c, 0) && arg_ok(kn, mem, l, nr, a, c, 1) && arg_ok(kn, mem, l, nr, a, c, 2));
    assert(arg_ok(kn, mem, l, nr, a, c, 3) && arg_ok(kn, mem, l, nr, a, c, 4) && arg_ok(kn, mem, l, nr, a, c, 5));
    lemma_kread(kn, mem, l, c, a[5], arg(c, 5), 4);
    let id = choose|id: nat| #[trigger] lies(kn, mem, l, a[5], arg(c, 5), 4, id);
    lemma_lies(kn, mem, l, c, a[5], arg(c, 5), 4, id);
    lemma_le4(c, arg(c, 5));
    assert(addr_cap(c) == cap);
    lemma_can_w(kn, mem, l, c, a[1], arg(c, 1), a[2]);
    lemma_can_w(kn, mem, l, c, a[5], arg(c, 5), 4);
    lemma_can_w(kn, mem, l, c, a[4], arg(c, 4), cap);
    assert(sc.outs == seq![(a[1], a[2]), (a[5], 4), (a[4], cap)]);
    assert(io_args(c) =~= sc.args);
    assert(io_sent(c) =~= sc.sent);
    assert forall|x: u64| #[trigger] in_outputs(c, x) implies exists|k: int| 0 <= k < sc.outs.len() && outs_at(nr, c)[k] <= x < outs_at(nr, c)[k] + (#[trigger] sc.outs[k]).1 by {
        let j = choose|j: int| 0 <= j < outputs(c).len() && in_range((#[trigger] outputs(c)[j]).0, outputs(c)[j].1, x);
        let k = if j == 0 { 0int } else if j == 1 { 2 } else { 1 };
        assert(outs_at(nr, c)[k] <= x < outs_at(nr, c)[k] + sc.outs[k].1);
    }
}

proof fn lemma_pre_poll(kn: Known, mem: Mem, l: Lie, nr: nat, a: Seq<nat>, c: MState)
    requires mem_rep(kn, mem, l, c), lone(mem), args_ok(kn, mem, l, nr, a, c), es::scall(mem, nr, a) is Some, nr == es::nr_ppoll(),
    ensures sent_ok(kn, mem, l, nr, c, es::scall(mem, nr, a)->Some_0),
{
    hide(mem_rep);
    hide(can_write);
    hide(can_read);
    hide(plain);
    hide(es::can_w);
    hide(es::kread);
    hide(es::outs_apart);
    let sc = es::scall(mem, nr, a)->Some_0;
    assert(arg_ok(kn, mem, l, nr, a, c, 0) && arg_ok(kn, mem, l, nr, a, c, 1) && arg_ok(kn, mem, l, nr, a, c, 2) && arg_ok(kn, mem, l, nr, a, c, 3));
    let (n, t) = (es::low32(a[1]) * 8, if a[2] == 0 { 0nat } else { 16 });
    assert((int_of(arg(c, 1)) * POLLFD_LEN) as nat == n);
    lemma_kread(kn, mem, l, c, a[0], arg(c, 0), n);
    lemma_kread(kn, mem, l, c, a[2], arg(c, 2), t);
    lemma_can_w(kn, mem, l, c, a[0], arg(c, 0), n);
    lemma_can_w(kn, mem, l, c, a[2], arg(c, 2), t);
    assert(sc.outs == seq![(a[0], n), (a[2], t)]);
    assert(io_args(c) =~= sc.args);
    if t == 0 { assert(bytes(c, arg(c, 2), 0) =~= seq![]); }
    assert(io_sent(c) =~= sc.sent);
    assert forall|x: u64| #[trigger] in_outputs(c, x) implies exists|k: int| 0 <= k < sc.outs.len() && outs_at(nr, c)[k] <= x < outs_at(nr, c)[k] + (#[trigger] sc.outs[k]).1 by {
        let j = choose|j: int| 0 <= j < outputs(c).len() && in_range((#[trigger] outputs(c)[j]).0, outputs(c)[j].1, x);
        assert(outs_at(nr, c)[j] <= x < outs_at(nr, c)[j] + sc.outs[j].1);
    }
}

/// **A call that MIR may make the machine may make**, and both hand over the same.
pub proof fn thm_sys_pre(kn: Known, mem: Mem, l: Lie, nr: nat, a: Seq<nat>, c: MState)
    requires mem_rep(kn, mem, l, c), lone(mem), args_ok(kn, mem, l, nr, a, c), es::scall(mem, nr, a) is Some,
    ensures sent_ok(kn, mem, l, nr, c, es::scall(mem, nr, a)->Some_0), nr == es::nr_recvfrom() ==> addr_ok(mem, a, c),
{
    hide(mem_rep);
    hide(args_ok);
    hide(sent_ok);
    if nr == es::nr_read() || nr == es::nr_fstat() || nr == es::nr_clock() || nr == es::nr_random() { lemma_pre_out(kn, mem, l, nr, a, c); }
    else if nr == es::nr_openat() { lemma_pre_open(kn, mem, l, nr, a, c); }
    else if nr == es::nr_recvfrom() { lemma_pre_recv(kn, mem, l, nr, a, c); }
    else if nr == es::nr_ppoll() { lemma_pre_poll(kn, mem, l, nr, a, c); }
    else { lemma_pre_in(kn, mem, l, nr, a, c); }
}

// ---- after the call ----

/// The kernel's answer in `d` as MIR gets it.
pub open spec fn ret_of(c: MState, d: MState) -> ctmir::sem_eff::IoRet { ctmir::sem_eff::IoRet { ret: d.gpr[0], got: io_got(c, d) } }

/// The answer is one that MIR's row allows, `ns` bytes into each buffer.
pub open spec fn got_ok(nr: nat, a: Seq<nat>, c: MState, d: MState, sc: SCall, ns: Seq<nat>) -> bool {
    let r = ret_of(c, d);
    &&& es::delivered(nr, sc.outs, r) == Some(ns) && es::ret_ok(nr, a, r.ret as nat) && r.got.len() == es::total(ns, ns.len())
    &&& ns.len() == sc.outs.len() && forall|i: int| 0 <= i < ns.len() ==> #[trigger] ns[i] <= sc.outs[i].1
    &&& gets(d, outs_at(nr, c), ns, r.got)
}

proof fn lemma_total0(ns: Seq<nat>, k: nat)
    requires forall|i: int| 0 <= i < ns.len() ==> #[trigger] ns[i] == 0,
    ensures es::total(ns, k) == 0,
    decreases k,
{
    if k > 0 { lemma_total0(ns, (k - 1) as nat); }
}

/// The scalar arguments and lengths that bound the answer.
proof fn lemma_bounds(kn: Known, mem: Mem, l: Lie, nr: nat, a: Seq<nat>, c: MState, r: u64)
    requires args_ok(kn, mem, l, nr, a, c), es::scall(mem, nr, a) is Some, nr != es::nr_mmap(), nr != es::nr_exit(), is_err(r) || ret_ok(c, r),
    ensures es::ret_ok(nr, a, r as nat),
{
    assert(arg_ok(kn, mem, l, nr, a, c, 1) && arg_ok(kn, mem, l, nr, a, c, 2));
}

/// What was delivered to three buffers, the second of four bytes.
#[verifier::spinoff_prover]
proof fn lemma_three(d: MState, x: u64, y: u64, z: u64, r: nat, m: nat)
    ensures gets(d, seq![x, y, z], seq![r, 4nat, m], bytes(d, x, r) + bytes(d, y, 4) + bytes(d, z, m)),
{
    let (ms, ns, g1, g2, g3) = (seq![x, y, z], seq![r, 4nat, m], bytes(d, x, r), bytes(d, y, 4), bytes(d, z, m));
    let got = g1 + g2 + g3;
    reveal_with_fuel(es::total, 4);
    assert(es::total(ns, 0) == 0 && es::total(ns, 1) == r && es::total(ns, 2) == r + 4);
    assert forall|k: int, i: int| 0 <= k < ns.len() && 0 <= i < ns[k] implies #[trigger] d.mem[wrap(#[trigger] ms[k] + i)] == got[es::total(ns, k as nat) + i] by {
        if k == 0 { assert(got[i] == g1[i]); } else if k == 1 { assert(got[r + i] == g2[i]); } else { assert(got[r + 4 + i] == g3[i]); }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_got_recv(kn: Known, mem: Mem, l: Lie, nr: nat, a: Seq<nat>, c: MState, d: MState) -> (ns: Seq<nat>)
    requires
        args_ok(kn, mem, l, nr, a, c), es::scall(mem, nr, a) is Some, nr == es::nr_recvfrom(), !is_err(d.gpr[0]), sys_post(c, d), sent_ok(kn, mem, l, nr, c, es::scall(mem, nr, a)->Some_0),
        addr_ok(mem, a, c),
    ensures got_ok(nr, a, c, d, es::scall(mem, nr, a)->Some_0, ns),
{
    hide(es::kread);
    hide(es::can_w);
    hide(outs_ok);
    hide(mem_frame);
    let sc = es::scall(mem, nr, a)->Some_0;
    let (r, q) = (d.gpr[0], ret_of(c, d));
    lemma_bounds(kn, mem, l, nr, a, c, r);
    assert(arg_ok(kn, mem, l, nr, a, c, 1) && arg_ok(kn, mem, l, nr, a, c, 2));
    lemma_le4(d, arg(c, 5));
    let cap = addr_cap(c);
    let (g1, g2) = (bytes(d, arg(c, 1), r as nat), bytes(d, arg(c, 5), 4));
    let m = min_nat(es::le4(g2), cap);
    let g3 = bytes(d, arg(c, 4), m);
    assert(q.got == g1 + g2 + g3);
    assert(q.got.subrange(r as int, r + 4) =~= g2);
    let ns = seq![r as nat, 4nat, m];
    assert(sc.outs[2].1 == cap);
    assert(es::delivered(nr, sc.outs, q) == Some(ns));
    reveal_with_fuel(es::total, 4);
    assert(es::total(ns, 0) == 0 && es::total(ns, 1) == r && es::total(ns, 2) == r + 4 && es::total(ns, 3) == r + 4 + m);
    assert(outs_at(nr, c) =~= seq![arg(c, 1), arg(c, 5), arg(c, 4)]);
    lemma_three(d, arg(c, 1), arg(c, 5), arg(c, 4), r as nat, m);
    ns
}

#[verifier::spinoff_prover]
proof fn lemma_got(kn: Known, mem: Mem, l: Lie, nr: nat, a: Seq<nat>, c: MState, d: MState) -> (ns: Seq<nat>)
    requires
        args_ok(kn, mem, l, nr, a, c), es::scall(mem, nr, a) is Some, nr != es::nr_mmap(), nr != es::nr_exit(), nr != es::nr_recvfrom(), nr != es::nr_ppoll(), !is_err(d.gpr[0]),
        sys_post(c, d),
    ensures got_ok(nr, a, c, d, es::scall(mem, nr, a)->Some_0, ns),
{
    hide(es::kread);
    hide(es::can_w);
    hide(es::cstr);
    hide(mem_frame);
    let sc = es::scall(mem, nr, a)->Some_0;
    let (r, q) = (d.gpr[0], ret_of(c, d));
    lemma_bounds(kn, mem, l, nr, a, c, r);
    assert(arg_ok(kn, mem, l, nr, a, c, 0) && arg_ok(kn, mem, l, nr, a, c, 1) && arg_ok(kn, mem, l, nr, a, c, 2));
    let ns = es::delivered(nr, sc.outs, q)->Some_0;
    reveal_with_fuel(es::total, 2);
    if nr == es::nr_read() || nr == es::nr_random() { assert(ns =~= seq![r as nat]); }
    else if nr == es::nr_fstat() { assert(ns =~= seq![144nat]); }
    else if nr == es::nr_clock() { assert(ns =~= seq![16nat]); }
    else { assert(ns =~= seq![]); }
    ns
}

#[verifier::spinoff_prover]
proof fn lemma_got_poll(kn: Known, mem: Mem, l: Lie, nr: nat, a: Seq<nat>, c: MState, d: MState) -> (ns: Seq<nat>)
    requires args_ok(kn, mem, l, nr, a, c), es::scall(mem, nr, a) is Some, nr == es::nr_ppoll(), !is_err(d.gpr[0]), sys_post(c, d),
    ensures got_ok(nr, a, c, d, es::scall(mem, nr, a)->Some_0, ns),
{
    hide(es::kread);
    hide(es::can_w);
    hide(es::outs_apart);
    hide(mem_frame);
    let sc = es::scall(mem, nr, a)->Some_0;
    let (r, q) = (d.gpr[0], ret_of(c, d));
    lemma_bounds(kn, mem, l, nr, a, c, r);
    assert(arg_ok(kn, mem, l, nr, a, c, 0) && arg_ok(kn, mem, l, nr, a, c, 1) && arg_ok(kn, mem, l, nr, a, c, 2));
    let (n, t) = (es::low32(a[1]) * 8, if a[2] == 0 { 0nat } else { 16 });
    assert((int_of(arg(c, 1)) * POLLFD_LEN) as nat == n);
    assert(sc.outs == seq![(a[0], n), (a[2], t)]);
    let ns = seq![n, t];
    assert(es::delivered(nr, sc.outs, q)->Some_0 =~= ns);
    reveal_with_fuel(es::total, 3);
    assert(es::total(ns, 0) == 0 && es::total(ns, 1) == n && es::total(ns, 2) == n + t);
    let (g1, g2) = (bytes(d, arg(c, 0), n), bytes(d, arg(c, 2), t));
    assert(q.got =~= g1 + g2);
    assert(gets(d, outs_at(nr, c), ns, q.got)) by {
        assert forall|k: int, i: int| 0 <= k < ns.len() && 0 <= i < ns[k] implies #[trigger] d.mem[wrap(#[trigger] outs_at(nr, c)[k] + i)] == q.got[es::total(ns, k as nat) + i] by {
            if k == 0 { assert(q.got[i] == g1[i]); } else { assert(q.got[n + i] == g2[i]); }
        }
    }
    ns
}

/// After a failure nothing was delivered.
proof fn lemma_got_err(kn: Known, mem: Mem, l: Lie, nr: nat, a: Seq<nat>, c: MState, d: MState) -> (ns: Seq<nat>)
    requires args_ok(kn, mem, l, nr, a, c), es::scall(mem, nr, a) is Some, is_err(d.gpr[0]),
    ensures got_ok(nr, a, c, d, es::scall(mem, nr, a)->Some_0, ns),
{
    hide(es::scall);
    let sc = es::scall(mem, nr, a)->Some_0;
    let ns = Seq::new(sc.outs.len(), |i: int| 0nat);
    lemma_total0(ns, ns.len());
    assert(es::delivered(nr, sc.outs, ret_of(c, d))->Some_0 =~= ns);
    ns
}

proof fn lemma_got_all(kn: Known, mem: Mem, l: Lie, nr: nat, a: Seq<nat>, c: MState, d: MState) -> (ns: Seq<nat>)
    requires
        args_ok(kn, mem, l, nr, a, c), es::scall(mem, nr, a) is Some, nr != es::nr_mmap(), nr != es::nr_exit(), sys_post(c, d), sent_ok(kn, mem, l, nr, c, es::scall(mem, nr, a)->Some_0),
        nr == es::nr_recvfrom() ==> addr_ok(mem, a, c),
    ensures got_ok(nr, a, c, d, es::scall(mem, nr, a)->Some_0, ns),
{
    hide(args_ok);
    hide(es::scall);
    hide(sys_post);
    hide(sent_ok);
    hide(got_ok);
    hide(addr_ok);
    if is_err(d.gpr[0]) { lemma_got_err(kn, mem, l, nr, a, c, d) }
    else if nr == es::nr_recvfrom() { lemma_got_recv(kn, mem, l, nr, a, c, d) }
    else if nr == es::nr_ppoll() { lemma_got_poll(kn, mem, l, nr, a, c, d) }
    else { lemma_got(kn, mem, l, nr, a, c, d) }
}

/// MIR's call, asked for with the numbers `nr` and `a`.
pub open spec fn asked(vs: Seq<EV>, nr: nat, a: Seq<nat>) -> bool {
    vs.len() == 7 && a.len() == 6 && num_arg(vs[0]) == Ok::<nat, ctmir::sem_eff::Er>(nr) && forall|i: int| 0 <= i < 6 ==> num_arg(#[trigger] vs[i + 1]) == Ok::<nat, ctmir::sem_eff::Er>(a[i])
}

pub proof fn lemma_asked(vs: Seq<EV>, nr: nat, a: Seq<nat>)
    requires asked(vs, nr, a),
    ensures !(exists|i: int| 0 <= i < 7 && num_arg(#[trigger] vs[i]) is Err), Seq::new(6, |i: int| num_arg(vs[i + 1])->Ok_0) == a, num_arg(vs[0])->Ok_0 == nr,
{
    hide(num_arg);
    assert forall|i: int| 0 <= i < 7 implies !(num_arg(#[trigger] vs[i]) is Err) by { if i > 0 { assert(vs[(i - 1) + 1] == vs[i]); } }
    assert(Seq::new(6, |i: int| num_arg(vs[i + 1])->Ok_0) =~= a);
}

/// The exchange that MIR makes for the machine's call from `c` to `d`.
pub open spec fn call_of(mem: Mem, nr: nat, a: Seq<nat>) -> ctmir::sem_eff::IoCall {
    let sc = es::scall(mem, nr, a)->Some_0;
    ctmir::sem_eff::IoCall { nr: nr as u64, args: sc.args, sent: sc.sent }
}

/// The same objects, with other bytes, and the same mappings.
pub open spec fn reshaped(mem: Mem, mem2: Mem) -> bool {
    mem2.maps == mem.maps && mem2.objs.len() == mem.objs.len()
        && forall|k: int| 0 <= k < mem.objs.len() ==> (#[trigger] mem2.objs[k]) == (ctmir::sem_eff::Obj { bytes: mem2.objs[k].bytes, ..mem.objs[k] })
}

proof fn lemma_reshaped(mem: Mem, outs: Seq<(nat, nat)>, ns: Seq<nat>, got: Seq<u8>, k: nat)
    ensures reshaped(mem, es::write_outs(mem, outs, ns, got, k)),
    decreases k,
{
    if !(k == 0 || k > outs.len() || k > ns.len()) { lemma_reshaped(mem, outs, ns, got, (k - 1) as nat); }
}

/// **A call of the kernel but `mmap` and `exit_group`.** Where MIR's environment answers as the kernel did, `sys_leaf` returns what the machine has in rax, with
/// the same exchange, and the memories are related. Without `named` the call is undefined.
#[verifier::spinoff_prover]
pub proof fn thm_sys(kn: Known, e: ctmir::sem_eff::EEnv, mem: Mem, io: ctmir::sem_eff::Io, l: Lie, vs: Seq<EV>, nr: nat, a: Seq<nat>, c: MState, d: MState) -> (mem2: Mem)
    requires
        mem_rep(kn, mem, l, c), lone(mem), whole_objs(mem), args_ok(kn, mem, l, nr, a, c), asked(vs, nr, a), es::scall(mem, nr, a) is Some,
        nr != es::nr_mmap(), nr != es::nr_exit(), es::named(mem, nr, a, vs), sys_post(c, d), (e.io)(io, call_of(mem, nr, a)) == ret_of(c, d),
    ensures
        io_abs(c, d) == Some((call_in(call_of(mem, nr, a)), IoRet { ret: d.gpr[0], got: ret_of(c, d).got })),
        es::sys_leaf(e, mem, io, vs) == LRes::Val(mem2, io.push((call_of(mem, nr, a), ret_of(c, d))), enc(d.gpr[0] as nat, 8, None)),
        mem_rep(kn, mem2, l, d), whole_objs(mem2), forall|top: int| #[trigger] low(mem, l, top) ==> low(mem2, l, top), reshaped(mem, mem2), stirred(kn, l, mem, mem2, c, d),
{
    hide(mem_rep);
    hide(whole_objs);
    hide(lone);
    hide(args_ok);
    hide(es::scall);
    hide(es::named);
    hide(asked);
    hide(num_arg);
    hide(outs_ok);
    hide(gets);
    hide(reshaped);
    let sc = es::scall(mem, nr, a)->Some_0;
    thm_sys_pre(kn, mem, l, nr, a, c);
    let ns = lemma_got_all(kn, mem, l, nr, a, c, d);
    lemma_asked(vs, nr, a);
    let ms = outs_at(nr, c);
    assert(c.gpr[0] == nr) by { reveal(args_ok); }
    assert(mem_frame(c, d));
    assert(only_outs(c, d, sc.outs, ms)) by {
        assert forall|x: u64| c.mem.dom().contains(x) && #[trigger] d.mem[x] != c.mem[x] implies exists|k: int| 0 <= k < sc.outs.len() && ms[k] <= x < ms[k] + (#[trigger] sc.outs[k]).1 by { assert(in_outputs(c, x)); }
    }
    let got = ret_of(c, d).got;
    thm_outs(kn, mem, l, c, d, sc.outs, ms, ns, got);
    lemma_reshaped(mem, sc.outs, ns, got, ns.len());
    lemma_outs_left(kn, mem, l, sc.outs, ms, ns, got, ns.len());
    lemma_stays_outs(mem, l, es::write_outs(mem, sc.outs, ns, got, ns.len()), sc.outs, ns.len());
    thm_stir_outs(kn, mem, l, c, d, sc.outs, ms);
    let mem2 = es::write_outs(mem, sc.outs, ns, got, ns.len());
    assert(mem2.maps == mem.maps && mem2.objs.len() == mem.objs.len()) by { reveal(reshaped); }
    assert(later(mem.maps, mem2.maps, c.mem.dom()));
    mem2
}

// ---- mmap ----

/// MIR's memory with one more mapping.
pub open spec fn with_map(mem: Mem, n: nat, r: nat) -> Mem { Mem { maps: mem.maps.push((n, r)), ..mem } }

/// What the machine maps and may write grows, and nothing it had changes: the memories stay related.
#[verifier::spinoff_prover]
pub proof fn lemma_more(kn: Known, mem: Mem, l: Lie, s: MState, t: MState)
    requires
        mem_rep(kn, mem, l, s), whole_objs(mem), s.mem.dom().subset_of(t.mem.dom()), s.wr.subset_of(t.wr),
        forall|a: u64| s.mem.dom().contains(a) ==> #[trigger] t.mem[a] == s.mem[a], forall|a: u64| s.mem.dom().contains(a) && #[trigger] t.wr.contains(a) ==> s.wr.contains(a),
    ensures mem_rep(kn, mem, l, t),
{
    hide(bytes_rep);
    hide(ptr_rep);
    hide(loose);
    hide(crate::alloc_rep::own);
    hide(crate::alloc_rep::heap_ok);
    hide(crate::alloc_rep::view);
    let hp = kn.recs;
    if l.heap {
        assert forall|a: u64| #[trigger] crate::alloc_rep::own(s, hp, a as int) implies t.mem[a] == s.mem[a] by { crate::ef_wrote::lemma_own_there(s, hp, a); }
        lemma_own_same(s, t, hp);
    }
    assert forall|k: nat| #[trigger] seen(mem, l, k) implies placed(kn, mem, l, t, k) by {
        let (o, a) = (mem.objs[k as int], (l.at)(k)->Some_0);
        assert(placed(kn, mem, l, s, k));
        assert forall|x: u64| a <= x < a + o.size implies #[trigger] t.mem[x] == s.mem[x] by { assert(s.mem.dom().contains(wrap(a as u64 + (x - a)))); }
        lemma_obj_kept(kn, mem, l, mem, l, o, a, s, t);
        if o.wr { assert forall|i: int| 0 <= i < o.size implies t.wr.contains(#[trigger] wrap(a as u64 + i)) by { assert(s.wr.contains(wrap(a as u64 + i))); } }
    }
    assert forall|k: nat, a: nat| #[trigger] kn.copy.contains((k, a)) implies frozen(mem, k) && mem.objs[k as int].live && obj_rep(kn, mem, l, mem.objs[k as int], a, t)
        && forall|i: int| 0 <= i < mem.objs[k as int].size ==> !t.wr.contains(#[trigger] wrap(a + i)) by {
        let o = mem.objs[k as int];
        assert(obj_rep(kn, mem, l, o, a, s));
        assert forall|x: u64| a <= x < a + o.size implies #[trigger] t.mem[x] == s.mem[x] by { assert(s.mem.dom().contains(wrap(a as u64 + (x - a)))); }
        lemma_obj_kept(kn, mem, l, mem, l, o, a, s, t);
        assert forall|i: int| 0 <= i < o.size implies !t.wr.contains(#[trigger] wrap(a + i)) by { assert(s.mem.dom().contains(wrap(a as u64 + i))); assert(!s.wr.contains(wrap(a + i))); }
    }
    assert forall|k: int| 0 <= k < mem.maps.len() && !es::is_err((#[trigger] mem.maps[k]).1) implies mapped(t, mem.maps[k].1 as u64, es::page_up(mem.maps[k].0)) && crate::state::writable(t, mem.maps[k].1 as u64, es::page_up(mem.maps[k].0)) by {
        assert(crate::state::writable(s, mem.maps[k].1 as u64, es::page_up(mem.maps[k].0)));
        assert(mapped(s, mem.maps[k].1 as u64, es::page_up(mem.maps[k].0)));
        assert forall|i: int| 0 <= i < es::page_up(mem.maps[k].0) implies t.mem.dom().contains(#[trigger] wrap(mem.maps[k].1 as u64 + i)) by { assert(s.mem.dom().contains(wrap(mem.maps[k].1 as u64 + i))); }
    }
}

/// MIR's kernel may give the address that the machine's gave.
proof fn lemma_map_ok(kn: Known, mem: Mem, l: Lie, c: MState, d: MState)
    requires
        mem_rep(kn, mem, l, c), !is_err(d.gpr[0]), mmap_ok(c, d),
    ensures es::map_ok(mem, arg(c, 1) as nat, d.gpr[0] as nat),
{
    let (r, n) = (d.gpr[0], arg(c, 1));
    let z = es::page_up(n as nat);
    assert(z == page_up(n));
    assert forall|k: int| 0 <= k < mem.maps.len() && !es::is_err((#[trigger] mem.maps[k]).1) implies es::clear_of(r as nat, z, mem.maps[k].1, es::page_up(mem.maps[k].0)) by {
        let (b, w) = (mem.maps[k].1, es::page_up(mem.maps[k].0));
        assert(mapped(c, b as u64, w));
        if w > 0 && !(r + z <= b || b + w <= r) {
            let x = if r as nat >= b { r as nat } else { b };
            assert(in_range(r, z, x as u64));
            assert(c.mem.dom().contains(wrap(b as u64 + (x - b))));
        }
    }
}

/// **`mmap`**: it makes no exchange. Where MIR's environment gives the address that the kernel gave, `sys_leaf` returns it, and the memories are related.
#[verifier::spinoff_prover]
pub proof fn thm_mmap(kn: Known, e: ctmir::sem_eff::EEnv, mem: Mem, io: ctmir::sem_eff::Io, l: Lie, vs: Seq<EV>, a: Seq<nat>, c: MState, d: MState)
    requires
        mem_rep(kn, mem, l, c), whole_objs(mem), args_ok(kn, mem, l, es::nr_mmap(), a, c), asked(vs, es::nr_mmap(), a),
        !(es::map_leaf(e, mem, io, a) == LRes::Err(ctmir::sem_eff::Er::Ub(ctmir::sem_eff::Uk::Sys))), sys_post(c, d), (e.map)(mem.maps, a[1]) == d.gpr[0],
    ensures
        sys_pre(c), io_abs(c, d) is None, a[1] == arg(c, 1),
        es::sys_leaf(e, mem, io, vs) == LRes::Val(with_map(mem, a[1], d.gpr[0] as nat), io, enc(d.gpr[0] as nat, 8, None)),
        mem_rep(kn, with_map(mem, a[1], d.gpr[0] as nat), l, d), stirred(kn, l, mem, with_map(mem, a[1], d.gpr[0] as nat), c, d),
{
    hide(mem_rep);
    hide(num_arg);
    lemma_asked(vs, es::nr_mmap(), a);
    let nr = es::nr_mmap();
    assert(arg_ok(kn, mem, l, nr, a, c, 0) && arg_ok(kn, mem, l, nr, a, c, 1) && arg_ok(kn, mem, l, nr, a, c, 2));
    assert(arg_ok(kn, mem, l, nr, a, c, 3) && arg_ok(kn, mem, l, nr, a, c, 4) && arg_ok(kn, mem, l, nr, a, c, 5));
    let (r, mem2) = (d.gpr[0], with_map(mem, a[1], d.gpr[0] as nat));
    if !is_err(r) {
        lemma_map_ok(kn, mem, l, c, d);
    } else {
        assert forall|x: u64| c.mem.dom().contains(x) implies #[trigger] d.mem[x] == c.mem[x] by { assert(outputs(c).len() == 0); assert(!in_outputs(c, x)); }
    }
    assert(es::map_ok(mem, a[1], r as nat));
    assert forall|x: u64| c.mem.dom().contains(x) && #[trigger] d.wr.contains(x) implies c.wr.contains(x) by {}
    lemma_more(kn, mem, l, c, d);
    thm_stir_more(kn, mem, l, writables(mem, l), c, d);
    lemma_stays_map(mem, l, mem2, (a[1], d.gpr[0] as nat));
    lemma_with_map(kn, mem, l, c, d, a[1]);
    assert(page_up(arg(c, 1)) == es::page_up(a[1]));
    assert(later(mem.maps, mem2.maps, c.mem.dom())) by {
        assert forall|x: u64| #[trigger] in_maps(mem2.maps, x as int) implies in_maps(mem.maps, x as int) || !c.mem.dom().contains(x) by {
            let k = choose|k: int| 0 <= k < mem2.maps.len() && !es::is_err((#[trigger] mem2.maps[k]).1) && mem2.maps[k].1 <= x < mem2.maps[k].1 + es::page_up(mem2.maps[k].0);
            if k < mem.maps.len() { assert(mem2.maps[k] == mem.maps[k]); } else { assert(in_range(r, page_up(arg(c, 1)), x)); }
        }
    }
}

proof fn lemma_with_map(kn: Known, mem: Mem, l: Lie, c: MState, d: MState, n: nat)
    requires mem_rep(kn, mem, l, d), n == arg(c, 1), is_err(d.gpr[0]) || mmap_ok(c, d),
    ensures mem_rep(kn, with_map(mem, n, d.gpr[0] as nat), l, d),
{
    hide(bytes_rep);
    hide(loose);
    hide(crate::alloc_rep::heap_ok);
    hide(crate::alloc_rep::view);
    hide(ptr_rep);
    let (r, mem2) = (d.gpr[0], with_map(mem, n, d.gpr[0] as nat));
    assert forall|p: ctmir::sem_eff::PV, x: nat| #[trigger] ptr_rep(kn, mem2, l, p, x) == ptr_rep(kn, mem, l, p, x) by { reveal(ptr_rep); lemma_frozen_map(mem, n, r as nat); }
    assert forall|o: ctmir::sem_eff::Obj, a: nat| #[trigger] obj_rep(kn, mem, l, o, a, d) implies obj_rep(kn, mem2, l, o, a, d) by {
        lemma_bytes_kept_all(kn, mem, l, mem2, o, a, d);
    }
    lemma_frozen_map(mem, n, r as nat);
    assert forall|k: nat| #[trigger] seen(mem2, l, k) == seen(mem, l, k) by {}
    assert forall|k: nat| #[trigger] is_block(mem2, l, k) == is_block(mem, l, k) by {}
    assert forall|k: nat| #[trigger] extent(mem2, l, k) == extent(mem, l, k) by {}
    if !is_err(r) {
        assert forall|i: int| 0 <= i < es::page_up(n) implies d.mem.dom().contains(#[trigger] wrap(r + i)) by {
            assert(page_up(arg(c, 1)) == es::page_up(n));
            assert(in_range(r, page_up(arg(c, 1)), wrap(r + i)));
        }
    }
    assert forall|k: int| 0 <= k < mem2.maps.len() && !es::is_err((#[trigger] mem2.maps[k]).1) implies mapped(d, mem2.maps[k].1 as u64, es::page_up(mem2.maps[k].0)) by {
        if k < mem.maps.len() { assert(mem2.maps[k] == mem.maps[k]); }
    }
}

proof fn lemma_frozen_map(mem: Mem, n: nat, r: nat)
    ensures forall|k: nat| #[trigger] frozen(with_map(mem, n, r), k) == frozen(mem, k),
{
}

proof fn lemma_bytes_kept_all(kn: Known, mem: Mem, l: Lie, mem2: Mem, o: ctmir::sem_eff::Obj, a: nat, s: MState)
    requires obj_rep(kn, mem, l, o, a, s), forall|p: ctmir::sem_eff::PV, x: nat| #[trigger] ptr_rep(kn, mem2, l, p, x) == ptr_rep(kn, mem, l, p, x),
    ensures obj_rep(kn, mem2, l, o, a, s),
{
    hide(ptr_rep);
    lemma_bytes_kept(kn, mem, l, mem2, l, o.bytes, o.addr, crate::abi_val::mem_rd(s.mem, a as int), crate::abi_val::mem_rd(s.mem, a as int));
}

} // verus!
