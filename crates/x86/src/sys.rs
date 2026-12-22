//! The kernel boundary (docs/x86/design.md §6 D8, §7.4): what each system call does to the machine state, by the Linux
//! x86-64 convention (psABI §A.2.1: number in rax, arguments in rdi, rsi, rdx, r10, r8, r9). These are P-OS's
//! behaviours, and the only place where code outside the executable acts on a run. A call without a row has
//! precondition `false`: a run that makes it faults. Numbers are those of the kernel's x86-64 table
//! (arch/x86/entry/syscalls/syscall_64.tbl); each row cites its section 2 man page.
//!
//! `sys_post` holds for every answer the kernel may give, so it promises little: any call may fail with -4095..-1
//! (man 2 intro, syscall(2)), counts may be short, a buffer the kernel was handed may hold anything afterwards, on
//! failure too. An argument the C prototype declares 32 bits wide (`int`, `socklen_t`, `unsigned int`) is its
//! register's low 32 bits (`int_of`); the bits above are whatever the compiler left. `flags` are not constrained here:
//! rflags come back as they were on Linux, and nothing is claimed of them.
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{env_ok, Env};
use vstd::prelude::*;

verus! {

pub const SYS_READ: u64 = 0;
pub const SYS_WRITE: u64 = 1;
pub const SYS_CLOSE: u64 = 3;
pub const SYS_FSTAT: u64 = 5;
pub const SYS_MMAP: u64 = 9;
pub const SYS_MPROTECT: u64 = 10;
pub const SYS_SOCKET: u64 = 41;
pub const SYS_SENDTO: u64 = 44;
pub const SYS_RECVFROM: u64 = 45;
pub const SYS_BIND: u64 = 49;
pub const SYS_SETSOCKOPT: u64 = 54;
pub const SYS_CLOCK_GETTIME: u64 = 228;
pub const SYS_EXIT_GROUP: u64 = 231;
pub const SYS_OPENAT: u64 = 257;
pub const SYS_PPOLL: u64 = 271;
pub const SYS_GETRANDOM: u64 = 318;

/// sizeof(struct stat) on x86-64 (asm/stat.h).
pub const STAT_LEN: u64 = 144;
/// sizeof(struct timespec): two 64-bit words.
pub const TIMESPEC_LEN: u64 = 16;
/// sizeof(struct pollfd): `int fd; short events; short revents` (poll(2)).
pub const POLLFD_LEN: u64 = 8;
/// The x86-64 page.
pub const PAGE: u64 = 4096;

// ---- arguments ----

/// Argument `k` (0 to 5): rdi, rsi, rdx, r10, r8, r9 (psABI §A.2.1).
pub open spec fn arg(s: MState, k: int) -> u64 {
    s.gpr[if k == 0 { 7int } else if k == 1 { 6 } else if k == 2 { 2 } else if k == 3 { 10 } else if k == 4 { 8 } else { 9 }]
}

/// The 32 bits of a 32-bit C argument.
pub open spec fn int_of(x: u64) -> u64 { x % 0x1_0000_0000 }

/// A failure return, -4095..-1.
pub open spec fn is_err(r: u64) -> bool { r >= 0xffff_ffff_ffff_f001 }

// ---- memory ----

pub open spec fn in_range(p: u64, n: nat, a: u64) -> bool { p <= a && a < p + n }

/// The kernel may read `n` bytes at `p`: they do not wrap and are mapped.
pub open spec fn can_read(s: MState, p: u64, n: nat) -> bool { p + n <= 0x1_0000_0000_0000_0000 && mapped(s, p, n) }

/// The kernel may write them: also writable.
pub open spec fn can_write(s: MState, p: u64, n: nat) -> bool { can_read(s, p, n) && writable(s, p, n) }

pub open spec fn bytes(s: MState, p: u64, n: nat) -> Seq<u8> { Seq::new(n, |k: int| s.mem[wrap(p + k)]) }

/// A NUL-terminated string of `n` bytes before the NUL at `p`, shorter than PATH_MAX (4096).
pub open spec fn cstr_at(s: MState, p: u64, n: nat) -> bool {
    &&& n < 4096
    &&& can_read(s, p, n + 1)
    &&& s.mem[wrap(p + n)] == 0
    &&& forall|k: int| 0 <= k < n ==> #[trigger] s.mem[wrap(p + k)] != 0
}

pub open spec fn cstr_len(s: MState, p: u64) -> nat { choose|n: nat| cstr_at(s, p, n) }

/// recvfrom's `*addrlen` as the caller left it: the room at `src_addr`.
pub open spec fn addr_cap(s: MState) -> nat { le_bytes(s.mem, arg(s, 5), 4) }

// ---- preconditions ----

/// read(2) `read(fd, buf, count)`: the kernel writes at most `count` bytes at `buf`.
pub open spec fn pre_read(s: MState) -> bool { can_write(s, arg(s, 1), arg(s, 2) as nat) }

/// write(2) `write(fd, buf, count)`: reads `count` bytes.
pub open spec fn pre_write(s: MState) -> bool { can_read(s, arg(s, 1), arg(s, 2) as nat) }

/// fstat(2) `fstat(fd, statbuf)`: writes a struct stat.
pub open spec fn pre_fstat(s: MState) -> bool { can_write(s, arg(s, 1), STAT_LEN as nat) }

/// mmap(2) `mmap(addr, length, prot, flags, fd, offset)`, one shape only: `addr` NULL, `prot` PROT_READ|PROT_WRITE (3),
/// `flags` MAP_PRIVATE|MAP_ANONYMOUS (0x22), `fd` -1, `offset` 0. No MAP_FIXED, so no mapping is replaced, and no
/// PROT_EXEC. `prot` and `flags` are the whole registers.
pub open spec fn pre_mmap(s: MState) -> bool {
    &&& arg(s, 0) == 0
    &&& arg(s, 2) == 3
    &&& arg(s, 3) == 0x22
    &&& int_of(arg(s, 4)) == 0xffff_ffff
    &&& arg(s, 5) == 0
}

/// mprotect(2) `mprotect(addr, len, prot)`, one shape only: whole pages that do not wrap, `prot` PROT_READ (1, the whole
/// register). Every mapped byte of them is writable, so none is code: the model has no way to say that code can no longer
/// be executed.
pub open spec fn pre_mprotect(s: MState) -> bool {
    &&& arg(s, 0) % PAGE == 0
    &&& arg(s, 1) > 0
    &&& arg(s, 0) + page_up(arg(s, 1)) <= 0x1_0000_0000_0000_0000
    &&& arg(s, 2) == 1
    &&& forall|a: u64| #[trigger] in_range(arg(s, 0), page_up(arg(s, 1)), a) && s.mem.dom().contains(a) ==> s.wr.contains(a)
}

/// bind(2) `bind(sockfd, addr, addrlen)`: reads `addrlen` bytes of the address.
pub open spec fn pre_bind(s: MState) -> bool { can_read(s, arg(s, 1), int_of(arg(s, 2)) as nat) }

/// setsockopt(2) `setsockopt(sockfd, level, optname, optval, optlen)`: reads `optlen` bytes of the value.
pub open spec fn pre_setsockopt(s: MState) -> bool { can_read(s, arg(s, 3), int_of(arg(s, 4)) as nat) }

/// send(2) `sendto(sockfd, buf, len, flags, dest_addr, addrlen)`: reads the datagram and the address. `flags` is 0 or
/// MSG_NOSIGNAL (0x4000): no MSG_ZEROCOPY, after which the kernel would read `buf` later.
pub open spec fn pre_sendto(s: MState) -> bool {
    &&& can_read(s, arg(s, 1), arg(s, 2) as nat)
    &&& int_of(arg(s, 3)) == 0 || int_of(arg(s, 3)) == 0x4000
    &&& can_read(s, arg(s, 4), int_of(arg(s, 5)) as nat)
}

/// recv(2) `recvfrom(sockfd, buf, len, flags, src_addr, addrlen)`: writes the datagram, the address (at most
/// `*addrlen` bytes) and `*addrlen`. `flags` is 0 (with MSG_TRUNC the result may exceed `len`); `src_addr` and
/// `addrlen` are not NULL, as the server passes both.
pub open spec fn pre_recvfrom(s: MState) -> bool {
    &&& can_write(s, arg(s, 1), arg(s, 2) as nat)
    &&& int_of(arg(s, 3)) == 0
    &&& arg(s, 4) != 0 && arg(s, 5) != 0
    &&& can_write(s, arg(s, 5), 4)
    &&& can_write(s, arg(s, 4), addr_cap(s))
}

/// openat(2) `openat(dirfd, pathname, flags, mode)`: reads the path. Read-only: `flags` is O_RDONLY, with or without
/// O_CLOEXEC (0x80000), so the file is neither created nor truncated, and no descriptor the program opens can write its
/// own memory through /proc/self/mem.
pub open spec fn pre_openat(s: MState) -> bool {
    &&& exists|n: nat| cstr_at(s, arg(s, 1), n)
    &&& int_of(arg(s, 2)) == 0 || int_of(arg(s, 2)) == 0x8_0000
}

/// poll(2) `ppoll(fds, nfds, tmo_p, sigmask, sigsetsize)`: writes `revents` of the array, and Linux's system call writes
/// the time left to `tmo_p` (C library/kernel differences). `tmo_p` may be NULL (no timeout); `sigmask` is NULL.
pub open spec fn pre_ppoll(s: MState) -> bool {
    &&& can_write(s, arg(s, 0), (int_of(arg(s, 1)) * POLLFD_LEN) as nat)
    &&& arg(s, 2) != 0 ==> can_write(s, arg(s, 2), TIMESPEC_LEN as nat)
    &&& arg(s, 3) == 0
}

/// clock_gettime(2) `clock_gettime(clockid, tp)`: writes a struct timespec.
pub open spec fn pre_clock_gettime(s: MState) -> bool { can_write(s, arg(s, 1), TIMESPEC_LEN as nat) }

/// getrandom(2) `getrandom(buf, buflen, flags)`: writes at most `buflen` bytes.
pub open spec fn pre_getrandom(s: MState) -> bool { can_write(s, arg(s, 0), arg(s, 1) as nat) }

/// The system call that `s`, whose `rip` is after the SYSCALL, asks for may be made: its number has a row and its pointer
/// arguments are mapped as the kernel uses them. close(2), socket(2) and exit_group(2) take no pointer.
pub open spec fn sys_pre(s: MState) -> bool {
    &&& state_ok(s)
    &&& {
        let nr = s.gpr[0];
        if nr == SYS_READ { pre_read(s) }
        else if nr == SYS_WRITE { pre_write(s) }
        else if nr == SYS_CLOSE || nr == SYS_SOCKET || nr == SYS_EXIT_GROUP { true }
        else if nr == SYS_FSTAT { pre_fstat(s) }
        else if nr == SYS_MMAP { pre_mmap(s) }
        else if nr == SYS_MPROTECT { pre_mprotect(s) }
        else if nr == SYS_BIND { pre_bind(s) }
        else if nr == SYS_SETSOCKOPT { pre_setsockopt(s) }
        else if nr == SYS_SENDTO { pre_sendto(s) }
        else if nr == SYS_RECVFROM { pre_recvfrom(s) }
        else if nr == SYS_OPENAT { pre_openat(s) }
        else if nr == SYS_PPOLL { pre_ppoll(s) }
        else if nr == SYS_CLOCK_GETTIME { pre_clock_gettime(s) }
        else if nr == SYS_GETRANDOM { pre_getrandom(s) }
        else { false }
    }
}

// ---- postconditions ----

/// The bytes the kernel was handed to write, as (pointer, length) pairs; any of them may change, whatever the result.
pub open spec fn outputs(s: MState) -> Seq<(u64, nat)> {
    let nr = s.gpr[0];
    if nr == SYS_READ { seq![(arg(s, 1), arg(s, 2) as nat)] }
    else if nr == SYS_FSTAT { seq![(arg(s, 1), STAT_LEN as nat)] }
    else if nr == SYS_RECVFROM { seq![(arg(s, 1), arg(s, 2) as nat), (arg(s, 4), addr_cap(s)), (arg(s, 5), 4nat)] }
    else if nr == SYS_PPOLL {
        seq![(arg(s, 0), (int_of(arg(s, 1)) * POLLFD_LEN) as nat),
            (arg(s, 2), if arg(s, 2) == 0 { 0nat } else { TIMESPEC_LEN as nat })]
    }
    else if nr == SYS_CLOCK_GETTIME { seq![(arg(s, 1), TIMESPEC_LEN as nat)] }
    else if nr == SYS_GETRANDOM { seq![(arg(s, 0), arg(s, 1) as nat)] }
    else { seq![] }
}

pub open spec fn in_outputs(s: MState, a: u64) -> bool {
    exists|j: int| 0 <= j < outputs(s).len() && in_range((#[trigger] outputs(s)[j]).0, outputs(s)[j].1, a)
}

/// The mapped and writable sets are unchanged, and so is every byte outside the outputs.
pub open spec fn mem_frame(s: MState, s2: MState) -> bool {
    &&& s2.mem.dom() == s.mem.dom()
    &&& s2.wr == s.wr
    &&& forall|a: u64| s.mem.dom().contains(a) && !in_outputs(s, a) ==> #[trigger] s2.mem[a] == s.mem[a]
}

/// The result when it is not a failure: a count of at most the length handed over (read(2), write(2), send(2), recv(2),
/// getrandom(2), poll(2): the number of entries), a new descriptor, which is an `int` (openat(2), socket(2)), or 0.
pub open spec fn ret_ok(s: MState, r: u64) -> bool {
    let nr = s.gpr[0];
    if nr == SYS_READ || nr == SYS_WRITE || nr == SYS_SENDTO || nr == SYS_RECVFROM { r <= arg(s, 2) }
    else if nr == SYS_GETRANDOM { r <= arg(s, 1) }
    else if nr == SYS_PPOLL { r <= int_of(arg(s, 1)) }
    else if nr == SYS_OPENAT || nr == SYS_SOCKET { r <= 0x7fff_ffff }
    else { r == 0 }
}

/// `length` rounded up to whole pages (mmap(2): the mapping is in pages).
pub open spec fn page_up(n: u64) -> nat { ((n + PAGE - 1) / PAGE as int * PAGE) as nat }

/// A successful mmap(2) at `r = s2.gpr[0]`: page-aligned, whole pages that do not wrap and were neither mapped nor
/// writable, now both and zero (MAP_ANONYMOUS: "its contents are initialized to zero"). Nothing else changes.
pub open spec fn mmap_ok(s: MState, s2: MState) -> bool {
    let p = s2.gpr[0];
    let n = page_up(arg(s, 1));
    &&& arg(s, 1) > 0
    &&& p % PAGE == 0
    &&& p + n <= 0x1_0000_0000_0000_0000
    &&& forall|a: u64| #[trigger] in_range(p, n, a) ==> !s.mem.dom().contains(a) && !s.wr.contains(a)
    &&& forall|a: u64| #[trigger] s2.mem.dom().contains(a) <==> s.mem.dom().contains(a) || in_range(p, n, a)
    &&& forall|a: u64| #[trigger] s2.wr.contains(a) <==> s.wr.contains(a) || in_range(p, n, a)
    &&& forall|a: u64| s.mem.dom().contains(a) ==> #[trigger] s2.mem[a] == s.mem[a]
    &&& forall|a: u64| #[trigger] in_range(p, n, a) ==> s2.mem[a] == 0
}

/// mprotect(2) with PROT_READ: no byte changes. On success exactly the bytes of the pages stop being writable; on failure
/// some of them may have ("the protections on some of the pages in the range may have been changed", POSIX mprotect).
pub open spec fn mprotect_ok(s: MState, s2: MState) -> bool {
    let (p, n) = (arg(s, 0), page_up(arg(s, 1)));
    &&& s2.mem == s.mem
    &&& is_err(s2.gpr[0]) || s2.gpr[0] == 0
    &&& forall|a: u64| #[trigger] s2.wr.contains(a) ==> s.wr.contains(a)
    &&& forall|a: u64| s.wr.contains(a) && !in_range(p, n, a) ==> #[trigger] s2.wr.contains(a)
    &&& !is_err(s2.gpr[0]) ==> forall|a: u64| #[trigger] in_range(p, n, a) ==> !s2.wr.contains(a)
}

/// What it may have done when it comes back in `s2`: the memory it writes and nothing else (no byte
/// of the stack below `rsp` either), the pages it maps, `rax`.
///
/// exit_group(2) does not return. `false` here would make `env_ok` unsatisfiable and every theorem empty, so its row
/// allows any result and no change to memory: the model runs on past the call, which the real process does not. The
/// real run is a prefix of the model's. A claim that reads what follows is about code that never runs, so the image must
/// hold a faulting instruction (UD2) after the call.
pub open spec fn sys_post(s: MState, s2: MState) -> bool {
    let nr = s.gpr[0];
    let r = s2.gpr[0];
    if nr == SYS_EXIT_GROUP { mem_frame(s, s2) }
    else if nr == SYS_MMAP {
        if is_err(r) { mem_frame(s, s2) } else { mmap_ok(s, s2) }
    } else if nr == SYS_MPROTECT {
        mprotect_ok(s, s2)
    } else if nr == SYS_READ || nr == SYS_WRITE || nr == SYS_CLOSE || nr == SYS_FSTAT || nr == SYS_SOCKET || nr == SYS_BIND
        || nr == SYS_SETSOCKOPT || nr == SYS_SENDTO || nr == SYS_RECVFROM || nr == SYS_OPENAT || nr == SYS_PPOLL
        || nr == SYS_CLOCK_GETTIME || nr == SYS_GETRANDOM {
        mem_frame(s, s2) && (is_err(r) || ret_ok(s, r))
    } else {
        false
    }
}

// ---- leakage and exchanges ----

/// How many argument registers the number's system call has.
pub open spec fn nargs(nr: u64) -> nat {
    if nr == SYS_CLOSE || nr == SYS_EXIT_GROUP { 1 }
    else if nr == SYS_FSTAT || nr == SYS_CLOCK_GETTIME { 2 }
    else if nr == SYS_READ || nr == SYS_WRITE || nr == SYS_SOCKET || nr == SYS_BIND || nr == SYS_GETRANDOM || nr == SYS_MPROTECT { 3 }
    else if nr == SYS_OPENAT { 4 }
    else if nr == SYS_SETSOCKOPT || nr == SYS_PPOLL { 5 }
    else if nr == SYS_MMAP || nr == SYS_SENDTO || nr == SYS_RECVFROM { 6 }
    else { 0 }
}

/// The number and the arguments that number has: what the call leaks, as whole registers.
pub open spec fn sys_args(s: MState) -> Seq<u64> {
    seq![s.gpr[0]] + Seq::new(nargs(s.gpr[0]), |k: int| arg(s, k))
}

/// What the program and the kernel exchange in a call, free of addresses and registers: the call's number, its scalar
/// arguments and the bytes it hands over; its result and the bytes it delivers.
pub struct IoCall { pub nr: u64, pub args: Seq<u64>, pub sent: Seq<u8> }

pub struct IoRet { pub ret: u64, pub got: Seq<u8> }

/// The scalar arguments: 32-bit ones cut to 32 bits, `size_t` ones whole. openat's `mode` is unused without O_CREAT.
pub open spec fn io_args(s: MState) -> Seq<u64> {
    let nr = s.gpr[0];
    let a0 = int_of(arg(s, 0));
    if nr == SYS_READ || nr == SYS_WRITE { seq![a0, arg(s, 2)] }
    else if nr == SYS_CLOSE || nr == SYS_FSTAT || nr == SYS_EXIT_GROUP || nr == SYS_CLOCK_GETTIME { seq![a0] }
    else if nr == SYS_SOCKET { seq![a0, int_of(arg(s, 1)), int_of(arg(s, 2))] }
    else if nr == SYS_BIND { seq![a0, int_of(arg(s, 2))] }
    else if nr == SYS_SETSOCKOPT { seq![a0, int_of(arg(s, 1)), int_of(arg(s, 2)), int_of(arg(s, 4))] }
    else if nr == SYS_SENDTO { seq![a0, arg(s, 2), int_of(arg(s, 3)), int_of(arg(s, 5))] }
    else if nr == SYS_RECVFROM { seq![a0, arg(s, 2), int_of(arg(s, 3)), addr_cap(s) as u64] }
    else if nr == SYS_OPENAT { seq![a0, int_of(arg(s, 2))] }
    // the count, and whether there is a timeout
    else if nr == SYS_PPOLL { seq![int_of(arg(s, 1)), if arg(s, 2) == 0 { 0u64 } else { 1u64 }] }
    else if nr == SYS_GETRANDOM { seq![arg(s, 1), int_of(arg(s, 2))] }
    else { seq![] }
}

/// The poll array and the timeout, as they are in `m`; `s` holds the call's registers.
pub open spec fn poll_bytes(s: MState, m: MState) -> Seq<u8> {
    bytes(m, arg(s, 0), (int_of(arg(s, 1)) * POLLFD_LEN) as nat)
        + if arg(s, 2) == 0 { seq![] } else { bytes(m, arg(s, 2), TIMESPEC_LEN as nat) }
}

/// The bytes handed over; `args` says where each part ends.
pub open spec fn io_sent(s: MState) -> Seq<u8> {
    let nr = s.gpr[0];
    if nr == SYS_WRITE { bytes(s, arg(s, 1), arg(s, 2) as nat) }
    else if nr == SYS_BIND { bytes(s, arg(s, 1), int_of(arg(s, 2)) as nat) }
    else if nr == SYS_SETSOCKOPT { bytes(s, arg(s, 3), int_of(arg(s, 4)) as nat) }
    else if nr == SYS_SENDTO { bytes(s, arg(s, 1), arg(s, 2) as nat) + bytes(s, arg(s, 4), int_of(arg(s, 5)) as nat) }
    else if nr == SYS_OPENAT { bytes(s, arg(s, 1), cstr_len(s, arg(s, 1))) }
    else if nr == SYS_PPOLL { poll_bytes(s, s) }
    else { seq![] }
}

pub open spec fn min_nat(a: nat, b: nat) -> nat { if a <= b { a } else { b } }

/// The bytes a successful call delivers: the count's prefix of the buffer, or the whole struct. recvfrom: the datagram,
/// the new `*addrlen`, and as much of the address as there was room for (recv(2): a longer address is truncated).
pub open spec fn io_got(s: MState, s2: MState) -> Seq<u8> {
    let nr = s.gpr[0];
    let r = s2.gpr[0];
    if is_err(r) { seq![] }
    else if nr == SYS_READ { bytes(s2, arg(s, 1), r as nat) }
    else if nr == SYS_GETRANDOM { bytes(s2, arg(s, 0), r as nat) }
    else if nr == SYS_FSTAT { bytes(s2, arg(s, 1), STAT_LEN as nat) }
    else if nr == SYS_CLOCK_GETTIME { bytes(s2, arg(s, 1), TIMESPEC_LEN as nat) }
    else if nr == SYS_RECVFROM {
        bytes(s2, arg(s, 1), r as nat) + bytes(s2, arg(s, 5), 4)
            + bytes(s2, arg(s, 4), min_nat(le_bytes(s2.mem, arg(s, 5), 4), addr_cap(s)))
    }
    else if nr == SYS_PPOLL { poll_bytes(s, s2) }
    else { seq![] }
}

/// The exchange of the call made in `s` that came back in `s2`; `None` for one that only manages memory.
pub open spec fn io_abs(s: MState, s2: MState) -> Option<(IoCall, IoRet)> {
    if s.gpr[0] == SYS_MMAP || s.gpr[0] == SYS_MPROTECT {
        None
    } else {
        Some((IoCall { nr: s.gpr[0], args: io_args(s), sent: io_sent(s) }, IoRet { ret: s2.gpr[0], got: io_got(s, s2) }))
    }
}

/// The registers across a system call: only rax, rcx and r11 change (SDM Vol. 2, SYSCALL; psABI §A.2.1). The
/// constant-time mode is the thread's too (Intel document 370550-001 §3.1.9: the kernel switches it with the thread).
pub open spec fn sys_ret(s: MState, s2: MState) -> bool {
    &&& s2.rip == s.rip
    &&& s2.xmm == s.xmm
    &&& s2.df == s.df
    &&& s2.doitm == s.doitm
    &&& forall|j: int| 0 <= j < 16 && j != 0 && j != 1 && j != 11 ==> #[trigger] s2.gpr[j] == s.gpr[j]
}

// ---- satisfiability ----

/// The answer "-1": every call may fail and change nothing.
pub open spec fn failed(s: MState) -> MState { MState { gpr: s.gpr.update(0, 0xffff_ffff_ffff_ffffu64), ..s } }

/// Every call that may be made has an answer the contracts allow.
pub proof fn lemma_sys_sat(s: MState)
    requires sys_pre(s),
    ensures
        state_ok(failed(s)) && sys_ret(s, failed(s)) && sys_post(s, failed(s)),
        exists|s2: MState| state_ok(s2) && #[trigger] sys_ret(s, s2) && sys_post(s, s2),
{
    let s2 = failed(s);
    assert(s2.gpr[0] == 0xffff_ffff_ffff_ffffu64);
    assert(mem_frame(s, s2));
    assert(sys_ret(s, s2));
}

/// `env_ok` is satisfiable, so the theorems over environments are not empty.
pub proof fn lemma_env_sat()
    ensures exists|e: Env| env_ok(e),
{
    let e = Env { ans: |k: nat, s: MState| failed(s) };
    assert forall|k: nat, s: MState| sys_pre(s) implies {
        let s2 = #[trigger] (e.ans)(k, s);
        state_ok(s2) && sys_ret(s, s2) && sys_post(s, s2)
    } by {
        lemma_sys_sat(s);
    }
    assert(env_ok(e));
}

// ---- witnesses ----

/// close(2) needs nothing but a whole state and leaks its number and descriptor; an mmap with MAP_FIXED (0x32) or
/// PROT_EXEC (7) has no row, neither has mprotect to anything but PROT_READ, nor execve (59); a page's worth and one byte is two pages.
proof fn witness_sys(s: MState)
    requires state_ok(s),
    ensures
        s.gpr[0] == 3 ==> sys_pre(s) && sys_args(s) == seq![3u64, s.gpr[7]],
        s.gpr[0] == 9 && s.gpr[10] == 0x32 ==> !sys_pre(s),
        s.gpr[0] == 9 && s.gpr[2] == 7 ==> !sys_pre(s),
        s.gpr[0] == 10 && s.gpr[2] == 5 ==> !sys_pre(s),
        s.gpr[0] == 59 ==> !sys_pre(s),
        page_up(4097) == 8192,
{
    if s.gpr[0] == 3 {
        assert(sys_args(s) =~= seq![3u64, s.gpr[7]]);
    }
}

} // verus!
