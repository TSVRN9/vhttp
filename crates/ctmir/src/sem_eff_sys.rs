//! System calls for `sem_eff`: `x86::sys`'s rows (docs/x86/design.md §7.4), read at the program's memory instead of the
//! machine's. The kernel takes addresses, not pointers: it reads and writes whatever live object is there, whatever the
//! provenance. A call whose row's precondition fails is undefined (`Uk::Sys`).
//!
//! The exchange (`IoCall`, `IoRet`) has only what the program hands over and what is delivered. A buffer past the
//! delivered bytes may hold anything afterwards (`sys::sys_post`), so it becomes uninitialised.
//!
//! `mmap` has no exchange (`sys::io_abs`) and none here (`map_leaf`): what comes back is an address, which says nothing of the world outside.
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_heap::apart;
use vstd::prelude::*;

verus! {

// The numbers of `x86::sys` (arch/x86/entry/syscalls/syscall_64.tbl).
pub open spec fn nr_read() -> nat { 0 }
pub open spec fn nr_write() -> nat { 1 }
pub open spec fn nr_close() -> nat { 3 }
pub open spec fn nr_fstat() -> nat { 5 }
pub open spec fn nr_socket() -> nat { 41 }
pub open spec fn nr_sendto() -> nat { 44 }
pub open spec fn nr_recvfrom() -> nat { 45 }
pub open spec fn nr_mmap() -> nat { 9 }
pub open spec fn nr_bind() -> nat { 49 }
pub open spec fn nr_setsockopt() -> nat { 54 }
pub open spec fn nr_clock() -> nat { 228 }
pub open spec fn nr_exit() -> nat { 231 }
pub open spec fn nr_openat() -> nat { 257 }
pub open spec fn nr_ppoll() -> nat { 271 }
pub open spec fn nr_random() -> nat { 318 }

pub open spec fn low32(x: nat) -> nat { x % 0x1_0000_0000 }

pub open spec fn is_err(r: nat) -> bool { r >= 0xffff_ffff_ffff_f001 }

// ------------------------------------------------------------------ memory by address

/// The live object that holds `n > 0` bytes at address `a`; writable if `w`.
pub open spec fn holds(o: Obj, a: nat, n: nat, w: bool) -> bool { o.live && o.bytes.len() == o.size && o.addr <= a && a + n <= o.addr + o.size && (w ==> o.wr) }

pub open spec fn obj_at(mem: Mem, a: nat, n: nat, w: bool) -> Option<nat> { crate::sem::find(mem.objs, |o: Obj| holds(o, a, n, w)) }

/// The kernel may write `n` bytes at `a`.
pub open spec fn can_w(mem: Mem, a: nat, n: nat) -> bool { n == 0 || obj_at(mem, a, n, true) is Some }

/// The `n` bytes at `a`, all initialised.
pub open spec fn kread(mem: Mem, a: nat, n: nat) -> Option<Seq<u8>> {
    if n == 0 { Some(seq![]) } else {
        match obj_at(mem, a, n, false) {
            Some(k) => {
                let o = mem.objs[k as int];
                let bs = o.bytes.subrange(a - o.addr, a - o.addr + n);
                if forall|i: int| 0 <= i < n ==> (#[trigger] bs[i]) is By { Some(Seq::new(n, |i: int| bs[i]->By_0)) } else { None }
            },
            None => None,
        }
    }
}

/// `n` bytes at `a`, of which the first are `bs` and the rest unknown.
pub open spec fn kwrite(mem: Mem, a: nat, n: nat, bs: Seq<u8>) -> Mem {
    if n == 0 { mem } else {
        match obj_at(mem, a, n, true) {
            Some(k) => put_bytes(mem, k, (a - mem.objs[k as int].addr) as nat, Seq::new(n, |i: int| if i < bs.len() { AB::By(bs[i], None) } else { AB::Un })),
            None => mem,
        }
    }
}

/// The length of the NUL-terminated string at `a`, below PATH_MAX.
pub open spec fn cstr(mem: Mem, a: nat, n: nat) -> bool {
    n < 4096 && (kread(mem, a, n + 1) matches Some(s) && s[n as int] == 0 && forall|k: int| 0 <= k < n ==> #[trigger] s[k] != 0)
}

pub open spec fn le4(s: Seq<u8>) -> nat { s[0] as nat + 256 * s[1] as nat + 65536 * s[2] as nat + 16777216 * s[3] as nat }

// ------------------------------------------------------------------ the rows

/// What a call hands over: its scalar arguments and bytes (`sys::io_args`, `io_sent`), and the buffers the kernel may
/// write, as (address, length).
pub struct SCall { pub args: Seq<u64>, pub sent: Seq<u8>, pub outs: Seq<(nat, nat)> }

pub open spec fn u(x: nat) -> u64 { x as u64 }

/// `sys_pre`, `io_args`, `io_sent` and `outputs` of `x86::sys` for the call `nr` on `a`; `None` without a row or when its
/// precondition fails.
pub open spec fn scall(mem: Mem, nr: nat, a: Seq<nat>) -> Option<SCall> {
    let a0 = u(low32(a[0]));
    if nr == nr_read() {
        if can_w(mem, a[1], a[2]) { Some(SCall { args: seq![a0, u(a[2])], sent: seq![], outs: seq![(a[1], a[2])] }) } else { None }
    } else if nr == nr_write() {
        match kread(mem, a[1], a[2]) { Some(s) => Some(SCall { args: seq![a0, u(a[2])], sent: s, outs: seq![] }), None => None }
    } else if nr == nr_close() || nr == nr_exit() {
        Some(SCall { args: seq![a0], sent: seq![], outs: seq![] })
    } else if nr == nr_fstat() {
        if can_w(mem, a[1], 144) { Some(SCall { args: seq![a0], sent: seq![], outs: seq![(a[1], 144)] }) } else { None }
    } else if nr == nr_clock() {
        if can_w(mem, a[1], 16) { Some(SCall { args: seq![a0], sent: seq![], outs: seq![(a[1], 16)] }) } else { None }
    } else if nr == nr_socket() {
        Some(SCall { args: seq![a0, u(low32(a[1])), u(low32(a[2]))], sent: seq![], outs: seq![] })
    } else if nr == nr_bind() {
        match kread(mem, a[1], low32(a[2])) { Some(s) => Some(SCall { args: seq![a0, u(low32(a[2]))], sent: s, outs: seq![] }), None => None }
    } else if nr == nr_setsockopt() {
        match kread(mem, a[3], low32(a[4])) {
            Some(s) => Some(SCall { args: seq![a0, u(low32(a[1])), u(low32(a[2])), u(low32(a[4]))], sent: s, outs: seq![] }),
            None => None,
        }
    } else if nr == nr_sendto() {
        match (kread(mem, a[1], a[2]), kread(mem, a[4], low32(a[5]))) {
            (Some(s), Some(t)) => if low32(a[3]) == 0 || low32(a[3]) == 0x4000 {
                Some(SCall { args: seq![a0, u(a[2]), u(low32(a[3])), u(low32(a[5]))], sent: s + t, outs: seq![] })
            } else { None },
            _ => None,
        }
    } else if nr == nr_recvfrom() {
        match kread(mem, a[5], 4) {
            Some(c) => {
                let cap = le4(c);
                let outs = seq![(a[1], a[2]), (a[5], 4), (a[4], cap)];
                if can_w(mem, a[1], a[2]) && low32(a[3]) == 0 && a[4] != 0 && a[5] != 0 && can_w(mem, a[5], 4) && can_w(mem, a[4], cap) && outs_apart(outs) {
                    Some(SCall { args: seq![a0, u(a[2]), u(low32(a[3])), u(cap)], sent: seq![], outs })
                } else { None }
            },
            None => None,
        }
    } else if nr == nr_openat() {
        if (exists|n: nat| cstr(mem, a[1], n)) && (low32(a[2]) == 0 || low32(a[2]) == 0x8_0000) {
            match kread(mem, a[1], choose|n: nat| cstr(mem, a[1], n)) { Some(s) => Some(SCall { args: seq![a0, u(low32(a[2]))], sent: s, outs: seq![] }), None => None }
        } else { None }
    } else if nr == nr_ppoll() {
        let t = if a[2] == 0 { 0nat } else { 16 };
        let outs = seq![(a[0], low32(a[1]) * 8), (a[2], t)];
        match (kread(mem, a[0], low32(a[1]) * 8), kread(mem, a[2], t)) {
            (Some(s), Some(w)) => if can_w(mem, a[0], low32(a[1]) * 8) && can_w(mem, a[2], t) && a[3] == 0 && outs_apart(outs) {
                Some(SCall { args: seq![u(low32(a[1])), if a[2] == 0 { 0u64 } else { 1u64 }], sent: s + w, outs })
            } else { None },
            _ => None,
        }
    } else if nr == nr_random() {
        if can_w(mem, a[0], a[1]) { Some(SCall { args: seq![u(a[1]), u(low32(a[2]))], sent: seq![], outs: seq![(a[0], a[1])] }) } else { None }
    } else { None }
}

pub open spec fn outs_apart(o: Seq<(nat, nat)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < o.len() ==> (#[trigger] o[i]).1 == 0 || (#[trigger] o[j]).1 == 0 || apart(o[i].0, o[i].1, o[j].0, o[j].1)
}

/// How many bytes a successful call delivers into each of its buffers, given its result and what was delivered
/// (`sys::io_got`): the count's prefix, or all.
pub open spec fn delivered(nr: nat, outs: Seq<(nat, nat)>, r: IoRet) -> Option<Seq<nat>> {
    if is_err(r.ret as nat) { Some(Seq::new(outs.len(), |_i: int| 0nat)) }
    else if nr == nr_read() || nr == nr_random() { Some(seq![r.ret as nat]) }
    else if nr == nr_recvfrom() {
        if r.got.len() < r.ret + 4 { None } else {
            let l = le4(r.got.subrange(r.ret as int, r.ret + 4));
            Some(seq![r.ret as nat, 4, if l <= outs[2].1 { l } else { outs[2].1 }])
        }
    } else { Some(Seq::new(outs.len(), |i: int| outs[i].1)) }
}

/// The result is one the row allows (`sys::ret_ok`).
pub open spec fn ret_ok(nr: nat, a: Seq<nat>, r: nat) -> bool {
    is_err(r) || if nr == nr_read() || nr == nr_write() || nr == nr_sendto() || nr == nr_recvfrom() { r <= a[2] }
    else if nr == nr_random() { r <= a[1] }
    else if nr == nr_ppoll() { r <= low32(a[1]) }
    else if nr == nr_openat() || nr == nr_socket() { r <= 0x7fff_ffff }
    else { r == 0 }
}

pub open spec fn total(ns: Seq<nat>, k: nat) -> nat
    decreases k,
{
    if k == 0 || k > ns.len() { 0 } else { total(ns, (k - 1) as nat) + ns[k - 1] }
}

/// The first `k` buffers written: `ns[i]` bytes of `got` into buffer `i`, in order.
pub open spec fn write_outs(mem: Mem, outs: Seq<(nat, nat)>, ns: Seq<nat>, got: Seq<u8>, k: nat) -> Mem
    decreases k,
{
    if k == 0 || k > outs.len() || k > ns.len() { mem } else {
        let m1 = write_outs(mem, outs, ns, got, (k - 1) as nat);
        let at = total(ns, (k - 1) as nat);
        kwrite(m1, outs[k - 1].0, outs[k - 1].1, got.subrange(at as int, (at + ns[k - 1]) as int))
    }
}

/// `sys::page_up`.
pub open spec fn page_up(n: nat) -> nat { ((n + 4095) / 4096 * 4096) as nat }

/// Two areas have no byte in common.
pub open spec fn clear_of(a: nat, n: nat, b: nat, k: nat) -> bool { n == 0 || k == 0 || apart(a, n, b, k) }

/// The kernel may answer `r` to an `mmap` of `n` bytes (`sys::mmap_ok`): an error, or whole pages of no area granted before. It is a number of
/// the machine. Where the objects of the run lie is not (`EEnv`), so nothing is asked of the two together.
pub open spec fn map_ok(mem: Mem, n: nat, r: nat) -> bool {
    r <= u64::MAX && (is_err(r) || {
        &&& n > 0 && r % 4096 == 0 && r + page_up(n) <= 0x1_0000_0000_0000_0000
        &&& forall|k: int| 0 <= k < mem.maps.len() && !is_err((#[trigger] mem.maps[k]).1) ==> clear_of(r, page_up(n), mem.maps[k].1, page_up(mem.maps[k].0))
    })
}

/// `mmap`, in the one shape `sys::pre_mmap` allows: anonymous, private, readable and writable, where the kernel likes.
pub open spec fn map_leaf(e: EEnv, mem: Mem, io: Io, a: Seq<nat>) -> LRes {
    if a[0] != 0 || a[2] != 3 || a[3] != 0x22 || low32(a[4]) != 0xffff_ffff || a[5] != 0 { LRes::Err(Er::Ub(Uk::Sys)) } else {
        let r = (e.map)(mem.maps, a[1]);
        if map_ok(mem, a[1], r) { LRes::Val(Mem { maps: mem.maps.push((a[1], r)), ..mem }, io, enc(r, 8, None)) } else { LRes::Err(Er::Env) }
    }
}

/// The buffers of the call `nr` on `a`: which argument each is, and its length. A string's first byte stands for it.
pub open spec fn bufs(mem: Mem, nr: nat, a: Seq<nat>) -> Seq<(nat, nat)> {
    if nr == nr_read() || nr == nr_write() { seq![(1, a[2])] }
    else if nr == nr_fstat() { seq![(1, 144)] }
    else if nr == nr_clock() { seq![(1, 16)] }
    else if nr == nr_bind() { seq![(1, low32(a[2]))] }
    else if nr == nr_setsockopt() { seq![(3, low32(a[4]))] }
    else if nr == nr_sendto() { seq![(1, a[2]), (4, low32(a[5]))] }
    else if nr == nr_recvfrom() { seq![(1, a[2]), (4, match kread(mem, a[5], 4) { Some(c) => le4(c), None => 0 }), (5, 4)] }
    else if nr == nr_openat() { seq![(1, 1)] }
    else if nr == nr_ppoll() { seq![(0, low32(a[1]) * 8), (2, if a[2] == 0 { 0 } else { 16 })] }
    else if nr == nr_random() { seq![(0, a[1])] }
    else { seq![] }
}

/// The `n` bytes at the pointer `v` lie in the object it names.
pub open spec fn names(mem: Mem, v: EV, n: nat) -> bool {
    dec_pv(v.bs) matches Some(PV { addr, prov: Some(Prov::Obj { id, .. }) }) && id < mem.objs.len() && holds(mem.objs[id as int], addr, n, false)
}

/// **Each buffer lies in the object its pointer names**: the wrapper takes pointers, and an address alone gives no right to memory
/// (Reference, "Behavior considered undefined": an access through a dangling pointer).
pub open spec fn named(mem: Mem, nr: nat, a: Seq<nat>, vs: Seq<EV>) -> bool {
    forall|i: int| 0 <= i < bufs(mem, nr, a).len() && (#[trigger] bufs(mem, nr, a)[i]).1 > 0 ==> names(mem, vs[bufs(mem, nr, a)[i].0 as int + 1], bufs(mem, nr, a)[i].1)
}

/// **One system call**: `vs` is the number and the six arguments. An answer the row does not allow breaks the
/// environment's contract.
pub open spec fn sys_leaf(e: EEnv, mem: Mem, io: Io, vs: Seq<EV>) -> LRes {
    if exists|i: int| 0 <= i < 7 && num_arg(#[trigger] vs[i]) is Err { LRes::Err(Er::Ub(Uk::Invalid)) } else {
        let nr = num_arg(vs[0])->Ok_0;
        let a = Seq::new(6, |i: int| num_arg(vs[i + 1])->Ok_0);
        if nr == nr_mmap() { map_leaf(e, mem, io, a) } else if !named(mem, nr, a, vs) { LRes::Err(Er::Ub(Uk::Sys)) } else { match scall(mem, nr, a) {
            None => LRes::Err(Er::Ub(Uk::Sys)),
            Some(c) => {
                let q = IoCall { nr: nr as u64, args: c.args, sent: c.sent };
                let r = (e.io)(io, q);
                let io2 = io.push((q, r));
                if nr == nr_exit() { LRes::Exit(io2) } else {
                    match delivered(nr, c.outs, r) {
                        Some(ns) => if ret_ok(nr, a, r.ret as nat) && r.got.len() == total(ns, ns.len()) {
                            LRes::Val(write_outs(mem, c.outs, ns, r.got, ns.len()), io2, enc(r.ret as nat, 8, None))
                        } else { LRes::Err(Er::Env) },
                        None => LRes::Err(Er::Env),
                    }
                }
            },
        } }
    }
}

/// `exit_group(code)` by its own wrapper: the exchange `sys_leaf` makes for its number.
pub open spec fn exit_leaf(e: EEnv, io: Io, v: EV) -> LRes {
    match num_arg(v) {
        Err(r) => LRes::Err(r),
        Ok(n) => { let q = IoCall { nr: nr_exit() as u64, args: seq![u(low32(n))], sent: seq![] }; LRes::Exit(io.push((q, (e.io)(io, q)))) },
    }
}

} // verus!
