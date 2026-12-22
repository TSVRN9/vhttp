//! `rt_sys6` as the runtime's Rust calls it (docs/x86/runtime.md §6): the proved contract `rt_sys::sys6_contract`, read at the
//! states whose argument registers hold the caller's numbers and the addresses of its slices (`entered`, `returned`). `crates/rt`
//! puts exactly these two on its one wrapper. Below them, proved here from `sys::sys_pre` and `sys::sys_post`: what a caller
//! has to pass (`fits`) and what it gets (`told`, `exch`), without registers or addresses.
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::*;
#[cfg(verus_keep_ghost)]
use crate::alloc_wit::reg_there;
#[cfg(verus_keep_ghost)]
use crate::rt_sys::*;
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::sys::*;
use crate::sys::{IoCall, IoRet};
#[cfg(verus_keep_ghost)]
use heap::model::*;
#[cfg(verus_keep_ghost)]
use heap::setup::*;
use vstd::prelude::*;

verus! {

/// An argument: a number, or a slice, passed as its address, that the callee may read or may also write.
pub ghost enum Val { Num(u64), In(Seq<u8>), Out(Seq<u8>) }

pub open spec fn room(v: Val) -> nat { match v { Val::Num(_) => 0, Val::In(b) => b.len(), Val::Out(b) => b.len() } }

/// The `k`-th of seven integer arguments in C (psABI §3.2.3): six registers, then the stack.
pub open spec fn c_arg(s: MState, k: int) -> u64 {
    if k == 0 { s.gpr[7] } else if k == 1 { s.gpr[6] } else if k == 2 { s.gpr[2] } else if k == 3 { s.gpr[1] } else if k == 4 { s.gpr[8] }
    else if k == 5 { s.gpr[9] } else { le_bytes(s.mem, wrap(s.gpr[4] + 8), 8) as u64 }
}

/// `p` passes `v`: a slice is at `p`, not null, with these bytes, and an `Out` one is writable.
pub open spec fn held(s: MState, p: u64, v: Val) -> bool {
    match v {
        Val::Num(n) => p == n,
        Val::In(b) => p != 0 && can_read(s, p, b.len()) && bytes(s, p, b.len()) == b,
        Val::Out(b) => p != 0 && can_write(s, p, b.len()) && bytes(s, p, b.len()) == b,
    }
}

pub open spec fn clear_of(p: int, n: int, q: int, m: int) -> bool { n == 0 || m == 0 || p + n <= q || q + m <= p }

/// `rt_sys6` is entered in `s` with the arguments `a`. What Rust and the ABI give at a call: DF is clear; `&mut` slices meet no
/// other argument, nor the return address and the seventh argument on the stack.
pub open spec fn entered(s: MState, a: Seq<Val>) -> bool {
    &&& a.len() == 7
    &&& state_ok(s) && !s.df && mapped(s, s.gpr[4], 16) && s.gpr[4] + 16 <= u64::MAX
    &&& forall|k: int| 0 <= k < 7 ==> held(s, c_arg(s, k), #[trigger] a[k])
    &&& forall|j: int, k: int| 0 <= j < 7 && 0 <= k < 7 && j != k && #[trigger] a[j] is Out ==>
        clear_of(c_arg(s, j) as int, room(a[j]) as int, c_arg(s, k) as int, room(#[trigger] a[k]) as int)
    &&& forall|j: int| 0 <= j < 7 && #[trigger] a[j] is Out ==> clear_of(c_arg(s, j) as int, room(a[j]) as int, s.gpr[4] as int, 16)
}

/// What a holder of the runtime's ghost token knows of the kernel: memory it mapped through the token, and the exchanges made.
pub ghost struct KernV { pub own: Set<u64>, pub log: Seq<(IoCall, IoRet)> }

/// The token over one call. What was mapped stays mapped and writable: no call in the table unmaps or protects.
pub open spec fn kern_step(k0: KernV, k1: KernV, s: MState, c: MState, d: MState) -> bool {
    &&& forall|x: u64| #[trigger] k0.own.contains(x) ==> s.mem.dom().contains(x) && s.wr.contains(x)
    &&& forall|x: u64| #[trigger] k1.own.contains(x) <==> k0.own.contains(x) || (d.mem.dom().contains(x) && !s.mem.dom().contains(x))
    &&& k1.log == match io_abs(c, d) { Some(e) => k0.log.push(e), None => k0.log }
}

/// It came back in `t` with `r`, the call's record `cs`, and `o` in the `Out` slices.
pub open spec fn returned(a: Seq<Val>, o: Seq<Seq<u8>>, r: u64, k0: KernV, k1: KernV, s: MState, t: MState, cs: Seq<(MState, MState)>) -> bool {
    &&& entered(s, a) && (sys6_contract().post)(s, t, cs)
    &&& r == t.gpr[0]
    &&& forall|k: int| 0 <= k < 7 && #[trigger] a[k] is Out ==> o[k] == bytes(t, c_arg(s, k), room(a[k]))
    &&& kern_step(k0, k1, s, cs[0].0, cs[0].1)
}

/// **The wrapper's precondition**: the proved one, wherever it is entered.
pub open spec fn sys6_may(a: Seq<Val>) -> bool { forall|s: MState| #[trigger] entered(s, a) ==> (sys6_contract().pre)(s) }

/// **The wrapper's postcondition**: the proved one, from where it was entered.
pub open spec fn sys6_did(a: Seq<Val>, o: Seq<Seq<u8>>, r: u64, k0: KernV, k1: KernV) -> bool {
    exists|s: MState, t: MState, cs: Seq<(MState, MState)>| #[trigger] returned(a, o, r, k0, k1, s, t, cs)
}

// ---- without the machine: what to pass ----

pub open spec fn num(v: Val) -> u64 { match v { Val::Num(n) => n, _ => 0 } }

pub open spec fn data(v: Val) -> Seq<u8> { match v { Val::Num(_) => seq![], Val::In(b) => b, Val::Out(b) => b } }

/// Little-endian.
pub open spec fn le_of(b: Seq<u8>) -> nat
    decreases b.len(),
{
    if b.len() == 0 { 0 } else { b[0] as nat + 0x100 * le_of(b.subrange(1, b.len() as int)) }
}

/// `v` is a slice to read, or to write, and `n` its length.
pub open spec fn rd_len(v: Val, n: Val) -> bool { v is In && n == Val::Num(data(v).len() as u64) }

pub open spec fn wr_len(v: Val, n: Val) -> bool { v is Out && n == Val::Num(data(v).len() as u64) }

/// A path: no NUL but the last byte, at most PATH_MAX.
pub open spec fn path_ok(b: Seq<u8>) -> bool {
    0 < b.len() <= 4096 && b[b.len() - 1] == 0 && forall|k: int| 0 <= k < b.len() - 1 ==> #[trigger] b[k] != 0
}

/// The arguments of a call the runtime makes, the number first.
pub open spec fn fits(a: Seq<Val>) -> bool {
    let nr = num(a[0]);
    &&& a.len() == 7 && a[0] is Num && (nr == SYS_GETRANDOM || a[1] is Num)
    &&& if nr == SYS_READ { wr_len(a[2], a[3]) }
        else if nr == SYS_WRITE { rd_len(a[2], a[3]) }
        else if nr == SYS_CLOSE || nr == SYS_SOCKET || nr == SYS_EXIT_GROUP { true }
        else if nr == SYS_FSTAT { a[2] is Out && room(a[2]) == STAT_LEN }
        else if nr == SYS_MMAP {
            a[1] == Val::Num(0) && a[2] is Num && a[3] == Val::Num(3) && a[4] == Val::Num(0x22) && a[5] == Val::Num(u64::MAX) && a[6] == Val::Num(0)
        }
        else if nr == SYS_BIND { rd_len(a[2], a[3]) && room(a[2]) < 0x1_0000_0000 }
        else if nr == SYS_SETSOCKOPT { rd_len(a[4], a[5]) && room(a[4]) < 0x1_0000_0000 }
        else if nr == SYS_SENDTO { rd_len(a[2], a[3]) && a[4] == Val::Num(0x4000) && rd_len(a[5], a[6]) && room(a[5]) < 0x1_0000_0000 }
        else if nr == SYS_RECVFROM {
            wr_len(a[2], a[3]) && a[4] == Val::Num(0) && a[5] is Out && a[6] is Out && room(a[6]) == 4 && le_of(data(a[6])) == room(a[5])
        }
        else if nr == SYS_OPENAT { a[2] is In && path_ok(data(a[2])) && a[3] == Val::Num(0x8_0000) }
        else if nr == SYS_CLOCK_GETTIME { a[2] is Out && room(a[2]) == TIMESPEC_LEN }
        else if nr == SYS_GETRANDOM { wr_len(a[1], a[2]) && a[3] == Val::Num(0) }
        else { false }
}

// ---- and what comes back ----

/// The result when it is no failure.
pub open spec fn told(a: Seq<Val>, r: u64) -> bool {
    let nr = num(a[0]);
    is_err(r) || (if nr == SYS_READ || nr == SYS_RECVFROM || nr == SYS_WRITE || nr == SYS_SENDTO { r <= room(a[2]) }
        else if nr == SYS_GETRANDOM { r <= room(a[1]) }
        else if nr == SYS_OPENAT || nr == SYS_SOCKET { r <= 0x7fff_ffff }
        else if nr == SYS_MMAP || nr == SYS_EXIT_GROUP { true }
        else { r == 0 })
}

/// The runtime's calls: what fits went in, and came back so. `rt::sys::sys` ensures it.
pub open spec fn came_back(a: Seq<Val>, o: Seq<Seq<u8>>, r: u64, k0: KernV, k1: KernV) -> bool {
    &&& told(a, r)
    &&& forall|k: int| 0 <= k < 7 && #[trigger] a[k] is Out ==> o[k].len() == room(a[k])
    &&& exch(a, o, r) matches Some(e) ==> k1.log == k0.log.push(e)
    &&& num(a[0]) != SYS_MMAP ==> k1.own == k0.own && k1.log.len() == k0.log.len() + 1
    &&& num(a[0]) == SYS_MMAP ==> k1.log == k0.log && if is_err(r) { k1.own == k0.own } else { granted(k0, k1, r, num(a[2])) }
}

/// The memory of a mapping of `n` bytes that the kernel granted at `r`: whole pages, zero, and nobody's before.
pub open spec fn granted(k0: KernV, k1: KernV, r: u64, n: u64) -> bool {
    &&& n > 0 && r % PAGE == 0 && r + page_up(n) <= two_64()
    &&& forall|x: u64| #[trigger] in_range(r, page_up(n), x) ==> !k0.own.contains(x)
    &&& forall|x: u64| #[trigger] k1.own.contains(x) <==> k0.own.contains(x) || in_range(r, page_up(n), x)
}

pub open spec fn two_64() -> int { 0x1_0000_0000_0000_0000 }

/// What was exchanged in a call that moves data: `io_abs` in the caller's own values.
pub open spec fn exch(a: Seq<Val>, o: Seq<Seq<u8>>, r: u64) -> Option<(IoCall, IoRet)> {
    let nr = num(a[0]);
    let fd = int_of(num(a[1]));
    if nr == SYS_WRITE {
        Some((IoCall { nr, args: seq![fd, room(a[2]) as u64], sent: data(a[2]) }, IoRet { ret: r, got: seq![] }))
    } else if nr == SYS_SENDTO {
        Some((IoCall { nr, args: seq![fd, room(a[2]) as u64, 0x4000, room(a[5]) as u64], sent: data(a[2]) + data(a[5]) }, IoRet { ret: r, got: seq![] }))
    } else if nr == SYS_RECVFROM {
        let got = if is_err(r) { seq![] } else {
            o[2].subrange(0, r as int) + o[6] + o[5].subrange(0, min_nat(le_of(o[6]), room(a[5])) as int)
        };
        Some((IoCall { nr, args: seq![fd, room(a[2]) as u64, 0, room(a[5]) as u64], sent: seq![] }, IoRet { ret: r, got }))
    } else if nr == SYS_READ {
        Some((IoCall { nr, args: seq![fd, room(a[2]) as u64], sent: seq![] }, IoRet { ret: r, got: if is_err(r) { seq![] } else { o[2].subrange(0, r as int) } }))
    } else if nr == SYS_GETRANDOM {
        Some((IoCall { nr, args: seq![room(a[1]) as u64, 0], sent: seq![] }, IoRet { ret: r, got: if is_err(r) { seq![] } else { o[1].subrange(0, r as int) } }))
    } else { None }
}

// ---- the proofs ----

proof fn lemma_le_of(m: Map<u64, u8>, p: u64, n: nat)
    ensures le_bytes(m, p, n) == le_of(Seq::new(n, |k: int| m[wrap(p + k)])),
    decreases n,
{
    let b = Seq::new(n, |k: int| m[wrap(p + k)]);
    if n > 0 {
        let q = wrap(p + 1);
        lemma_le_of(m, q, (n - 1) as nat);
        assert(wrap(p + 0) == p);
        assert(b.subrange(1, n as int) =~= Seq::new((n - 1) as nat, |k: int| m[wrap(q + k)])) by {
            assert forall|k: int| 0 <= k < n - 1 implies wrap(p + (k + 1)) == #[trigger] wrap(q + k) by {}
        }
    }
}

/// The kernel's arguments are the wrapper's after the number.
proof fn lemma_args(s: MState)
    requires s.gpr.len() == 16,
    ensures ({
        let c = sys6_call(s);
        c.gpr[0] == c_arg(s, 0) && forall|k: int| 0 <= k < 6 ==> #[trigger] arg(c, k) == c_arg(s, k + 1)
    }),
{
}

/// Reading and writing look at memory, not at registers.
proof fn lemma_mem_only(s: MState, c: MState, p: u64, n: nat)
    requires c.mem == s.mem, c.wr == s.wr,
    ensures can_read(c, p, n) == can_read(s, p, n), can_write(c, p, n) == can_write(s, p, n), bytes(c, p, n) == bytes(s, p, n),
{
    assert(bytes(c, p, n) =~= bytes(s, p, n));
}

/// Each argument as the kernel's checks see it.
#[verifier::spinoff_prover]
proof fn lemma_slot(s: MState, a: Seq<Val>, k: int)
    requires entered(s, a), 1 <= k < 7,
    ensures ({
        let c = sys6_call(s);
        let p = arg(c, k - 1);
        &&& p == c_arg(s, k) && held(c, p, a[k]) && c.gpr[0] == c_arg(s, 0)
        &&& !(a[k] is Num) ==> p + room(a[k]) <= two_64() && p != 0
        &&& a[k] is Out ==> clear_of(p as int, room(a[k]) as int, s.gpr[4] as int, 16)
    }),
{
    lemma_args(s);
    assert(held(s, c_arg(s, k), a[k]));
    lemma_mem_only(s, sys6_call(s), c_arg(s, k), room(a[k]));
}

/// `sys_pre` of the call.
#[verifier::spinoff_prover]
proof fn lemma_may_pre(s: MState, a: Seq<Val>)
    requires entered(s, a), fits(a),
    ensures sys_pre(sys6_call(s)),
{
    hide(entered);
    hide(le_bytes);
    hide(state_ok);
    hide(sys6_call);
    hide(mapped);
    hide(writable);
    let c = sys6_call(s);
    assert(state_ok(c) && held(s, c_arg(s, 0), a[0])) by { reveal(entered); reveal(state_ok); reveal(sys6_call); }
    lemma_slot(s, a, 1);
    lemma_slot(s, a, 2);
    lemma_slot(s, a, 3);
    lemma_slot(s, a, 4);
    lemma_slot(s, a, 5);
    lemma_slot(s, a, 6);
    let nr = c.gpr[0];
    if nr == SYS_RECVFROM {
        lemma_le_of(c.mem, arg(c, 5), 4);
        assert(bytes(c, arg(c, 5), 4) =~= Seq::new(4, |k: int| c.mem[wrap(arg(c, 5) + k)]));
    }
    if nr == SYS_OPENAT {
        let b = data(a[2]);
        let p = arg(c, 1);
        let n = (b.len() - 1) as nat;
        assert(bytes(c, p, b.len()) == b);
        assert(b[n as int] == c.mem[wrap(p + n)]);
        assert forall|k: int| 0 <= k < n implies #[trigger] c.mem[wrap(p + k)] != 0 by { assert(b[k] == c.mem[wrap(p + k)]); }
        assert(cstr_at(c, p, n));
    }
}

/// The kernel does not write over the return address.
#[verifier::spinoff_prover]
proof fn lemma_may_ret(s: MState, a: Seq<Val>)
    requires entered(s, a), fits(a),
    ensures forall|k: int| 0 <= k < 8 ==> !in_outputs(sys6_call(s), #[trigger] wrap(s.gpr[4] + k)),
{
    hide(entered);
    hide(le_bytes);
    hide(sys6_call);
    hide(mapped);
    hide(writable);
    let c = sys6_call(s);
    assert(held(s, c_arg(s, 0), a[0]) && s.gpr[4] + 16 <= u64::MAX) by { reveal(entered); }
    lemma_slot(s, a, 1);
    lemma_slot(s, a, 2);
    lemma_slot(s, a, 3);
    lemma_slot(s, a, 5);
    lemma_slot(s, a, 6);
    if c.gpr[0] == SYS_RECVFROM {
        lemma_le_of(c.mem, arg(c, 5), 4);
        assert(bytes(c, arg(c, 5), 4) =~= Seq::new(4, |k: int| c.mem[wrap(arg(c, 5) + k)]));
    }
    assert forall|k: int| 0 <= k < 8 implies !in_outputs(c, #[trigger] wrap(s.gpr[4] + k)) by {
        let x = wrap(s.gpr[4] + k);
        assert(x == s.gpr[4] + k);
        assert forall|j: int| 0 <= j < outputs(c).len() implies !in_range((#[trigger] outputs(c)[j]).0, outputs(c)[j].1, x) by {
            let nr = c.gpr[0];
            assert(nr == num(a[0]));
            if nr == SYS_RECVFROM {
                assert(outputs(c)[j] == if j == 0 { (arg(c, 1), room(a[2])) } else if j == 1 { (arg(c, 4), room(a[5])) } else { (arg(c, 5), 4nat) });
            } else if nr == SYS_GETRANDOM {
                assert(outputs(c)[j] == (arg(c, 0), room(a[1])));
            } else {
                assert(outputs(c)[j] == (arg(c, 1), room(a[2])));
            }
        }
    }
}

/// **What fits may be passed.**
pub proof fn lemma_may(a: Seq<Val>)
    requires fits(a),
    ensures sys6_may(a),
{
    hide(fits);
    hide(sys_pre);
    hide(in_outputs);
    assert forall|s: MState| #[trigger] entered(s, a) implies sys6_pre(s) by {
        lemma_may_pre(s, a);
        lemma_may_ret(s, a);
    }
}

/// The call's own state is the wrapper's entry, but for registers.
#[verifier::spinoff_prover]
proof fn lemma_did_open(a: Seq<Val>, o: Seq<Seq<u8>>, r: u64, k0: KernV, k1: KernV, s: MState, t: MState, cs: Seq<(MState, MState)>)
    requires returned(a, o, r, k0, k1, s, t, cs), a[0] is Num,
    ensures ({
        let (c, d) = cs[0];
        &&& c == sys6_call(s) && c.mem == s.mem && c.wr == s.wr && c.gpr[0] == num(a[0]) && d.gpr[0] == r && d.mem == t.mem
        &&& sys_post(c, d) && kern_step(k0, k1, c, c, d)
        &&& forall|k: int| 1 <= k < 7 && #[trigger] a[k] is Out ==> o[k] == bytes(d, arg(c, k - 1), room(a[k]))
    }),
{
    hide(entered);
    hide(sys_post);
    hide(le_bytes);
    hide(io_abs);
    let (c, d) = cs[0];
    assert(s.gpr.len() == 16 && held(s, c_arg(s, 0), a[0])) by { reveal(entered); }
    assert(sys6_post(s, t, cs));
    assert(t.gpr.len() == 16);
    lemma_args(s);
    assert forall|k: int| 1 <= k < 7 && #[trigger] a[k] is Out implies o[k] == bytes(d, arg(c, k - 1), room(a[k])) by {
        assert(arg(c, k - 1) == c_arg(s, k));
        assert(bytes(t, c_arg(s, k), room(a[k])) =~= bytes(d, c_arg(s, k), room(a[k])));
    }
}

/// **What comes back**: the result's range, and the exchange, which the token has on record.
#[verifier::spinoff_prover]
pub proof fn lemma_told(a: Seq<Val>, o: Seq<Seq<u8>>, r: u64, k0: KernV, k1: KernV)
    requires fits(a), sys6_did(a, o, r, k0, k1),
    ensures came_back(a, o, r, k0, k1),
{
    hide(entered);
    hide(le_bytes);
    hide(io_abs);
    let (s, t, cs) = choose|s: MState, t: MState, cs: Seq<(MState, MState)>| #[trigger] returned(a, o, r, k0, k1, s, t, cs);
    let (c, d) = cs[0];
    lemma_did_open(a, o, r, k0, k1, s, t, cs);
    lemma_slot(s, a, 1);
    lemma_slot(s, a, 2);
    lemma_slot(s, a, 3);
    let nr = num(a[0]);
    if nr != SYS_MMAP {
        assert(d.mem.dom() == c.mem.dom());
        assert(k1.own =~= k0.own);
        assert(io_abs(c, d) is Some) by { reveal(io_abs); }
    } else {
        assert(io_abs(c, d) is None) by { reveal(io_abs); }
        if is_err(r) {
            assert(k1.own =~= k0.own);
        } else {
            assert(mmap_ok(c, d));
        }
    }
    if exch(a, o, r) is Some { lemma_exch(a, o, r, s, c, d); }
}

#[verifier::spinoff_prover]
proof fn lemma_exch(a: Seq<Val>, o: Seq<Seq<u8>>, r: u64, s: MState, c: MState, d: MState)
    requires
        fits(a), entered(s, a), c == sys6_call(s), d.gpr[0] == r, told(a, r), exch(a, o, r) is Some, c.gpr[0] == num(a[0]),
        forall|k: int| 1 <= k < 7 && #[trigger] a[k] is Out ==> o[k] == bytes(d, arg(c, k - 1), room(a[k])),
    ensures io_abs(c, d) == exch(a, o, r),
{
    hide(entered);
    hide(le_bytes);
    hide(sys6_call);
    lemma_slot(s, a, 1);
    lemma_slot(s, a, 2);
    lemma_slot(s, a, 3);
    lemma_slot(s, a, 4);
    lemma_slot(s, a, 5);
    lemma_slot(s, a, 6);
    let nr = num(a[0]);
    let (x, y) = (io_abs(c, d)->Some_0, exch(a, o, r)->Some_0);
    if nr == SYS_RECVFROM {
        lemma_le_of(c.mem, arg(c, 5), 4);
        assert(bytes(c, arg(c, 5), 4) =~= Seq::new(4, |k: int| c.mem[wrap(arg(c, 5) + k)]));
        lemma_le_of(d.mem, arg(c, 5), 4);
        assert(bytes(d, arg(c, 5), 4) =~= Seq::new(4, |k: int| d.mem[wrap(arg(c, 5) + k)]));
        if !is_err(r) {
            let m = min_nat(le_of(o[6]), room(a[5]));
            assert(o[2].subrange(0, r as int) =~= bytes(d, arg(c, 1), r as nat));
            assert(o[5].subrange(0, m as int) =~= bytes(d, arg(c, 4), m));
        }
    }
    assert(x.0.args =~= y.0.args);
    assert(x.0.sent =~= y.0.sent);
    assert(x.1.got =~= y.1.got);
}

// ---- the allocator's set-up ----

/// The records `w` were set over the regions `rs`, all mapped between `k0` and `k1`, none meeting another.
pub open spec fn set_up(w: Seq<u64>, rs: Seq<(u64, nat)>, k0: Set<u64>, k1: Set<u64>) -> bool {
    &&& w.len() == 512 && rs.len() == 64
    &&& forall|b: int| 0 <= b < 64 ==> reg_ok(w, b, #[trigger] rs[b])
    &&& forall|b: int| 0 <= b < 64 ==> reg_new(k0, k1, #[trigger] rs[b])
    &&& forall|b: int, d: int| 0 <= b < d < 64 && rs[b].1 > 0 && rs[d].1 > 0 ==>
        (#[trigger] rs[b]).0 + rs[b].1 <= (#[trigger] rs[d]).0 || rs[d].0 + rs[d].1 <= rs[b].0
}

pub open spec fn reg_new(k0: Set<u64>, k1: Set<u64>, r: (u64, nat)) -> bool {
    r.1 > 0 ==> r.0 + r.1 <= u64::MAX && forall|x: u64| r.0 <= x < r.0 + r.1 ==> #[trigger] k1.contains(x) && !k0.contains(x)
}

/// The `n` bytes at `p` count as mapped.
pub open spec fn owns(k: Set<u64>, p: int, n: int) -> bool { forall|x: u64| p <= x < p + n ==> #[trigger] k.contains(x) }

/// **From the set-up to the first request**: the records at `hp`, which the kernel's token counted as mapped before
/// (`k0`), hold `w`: that is the heap the entry points' contracts start from.
#[verifier::spinoff_prover]
proof fn lemma_ready(s: MState, hp: u64, w: Seq<u64>, rs: Seq<(u64, nat)>, k0: Set<u64>, k1: Set<u64>)
    requires
        set_up(w, rs, k0, k1), hp + 4096 <= u64::MAX, owns(k0, hp as int, 4096),
        forall|x: u64| #[trigger] k0.contains(x) ==> k1.contains(x),
        forall|x: u64| #[trigger] k1.contains(x) ==> s.mem.dom().contains(x) && s.wr.contains(x),
        forall|b: int, j: int| 0 <= b < 64 && 0 <= j < 8 ==> #[trigger] rec_w(s, hp, b, j) == rw(w, b, j),
    ensures heap_ok(s, hp), view(s, hp) == fresh_v(w), fresh(view(s, hp)),
{
    hide(heap_ok);
    hide(rec_w);
    hide(reg_ok);
    hide(fresh);
    assert(rw_range(s, hp as int, 4096)) by {
        assert forall|x: u64| hp <= x < hp + 4096 implies #[trigger] s.mem.dom().contains(x) && s.wr.contains(x) by {
            assert(k0.contains(x));
        }
    }
    assert forall|b: int| 0 <= b < 64 implies reg_there(s, hp, #[trigger] rs[b]) by {
        let r = rs[b];
        assert(reg_new(k0, k1, r));
        if r.1 > 0 {
            assert forall|x: u64| r.0 <= x < r.0 + r.1 implies #[trigger] s.mem.dom().contains(x) && s.wr.contains(x) by {
                assert(k1.contains(x));
            }
            if hp + 4096 > r.0 && r.0 + r.1 > hp {
                let x = if hp >= r.0 { hp } else { r.0 };
                assert(k0.contains(x) && k1.contains(x));
                assert(false);
            }
        }
    }
    crate::alloc_wit::lemma_setup(s, hp, w, rs);
}

/// **The records `w` make a heap**: whichever state holds them at bytes the kernel's token counted as mapped before the set-up (`k0`), and has
/// mapped what it counts after (`k1`), is one from which the entry points' contracts start, with nothing handed out.
pub open spec fn makes_heap(w: Seq<u64>, k0: Set<u64>, k1: Set<u64>) -> bool {
    forall|s: MState, hp: u64| {
        &&& hp + 4096 <= u64::MAX && owns(k0, hp as int, 4096)
        &&& forall|x: u64| #[trigger] k1.contains(x) ==> s.mem.dom().contains(x) && s.wr.contains(x)
        &&& forall|b: int, j: int| 0 <= b < 64 && 0 <= j < 8 ==> #[trigger] rec_w(s, hp, b, j) == rw(w, b, j)
    } ==> #[trigger] heap_ok(s, hp) && view(s, hp) == fresh_v(w) && fresh(view(s, hp))
}

pub proof fn lemma_makes_heap(w: Seq<u64>, rs: Seq<(u64, nat)>, k0: Set<u64>, k1: Set<u64>)
    requires set_up(w, rs, k0, k1), forall|x: u64| #[trigger] k0.contains(x) ==> k1.contains(x),
    ensures makes_heap(w, k0, k1),
{
    hide(heap_ok);
    hide(fresh);
    hide(rec_w);
    hide(set_up);
    assert forall|s: MState, hp: u64| {
        &&& hp + 4096 <= u64::MAX && owns(k0, hp as int, 4096)
        &&& forall|x: u64| #[trigger] k1.contains(x) ==> s.mem.dom().contains(x) && s.wr.contains(x)
        &&& forall|b: int, j: int| 0 <= b < 64 && 0 <= j < 8 ==> #[trigger] rec_w(s, hp, b, j) == rw(w, b, j)
    } implies #[trigger] heap_ok(s, hp) && view(s, hp) == fresh_v(w) && fresh(view(s, hp)) by { lemma_ready(s, hp, w, rs, k0, k1); }
}

} // verus!
