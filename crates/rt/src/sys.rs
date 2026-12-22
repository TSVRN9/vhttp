//! The system calls the server makes, over the boundary `Wrap`: its contracts are the ones `x86::rt_sys` proves on the image's
//! bytes, as `x86::rt_call` reads them. Everything else is verified against them: what each call is given fits its row of
//! `x86::sys`, and no other call is made.
//!
//! The process installs no signal handler, so the kernel restarts an interrupted call by itself; the one error it reports then,
//! EINTR from a receipt with a time limit after SIGCONT, is a receipt of nothing.
use crate::sockaddr::MAX;
pub use liballoc::vec::Vec; // for the executable, which must not name `alloc` itself: that renames std's fns in its MIR
use vstd::prelude::*;
#[cfg(feature = "model")]
pub use x86::{rt_call::{KernV, Val}, sys::{IoCall, IoRet}};
#[cfg(all(feature = "model", verus_keep_ghost))]
use x86::rt_call::*;
#[cfg(all(feature = "model", verus_keep_ghost))]
use x86::sys::*;

/// Where ghost code is erased, its types only have to exist.
#[cfg(not(feature = "model"))]
mod erased {
    pub struct KernV;
    pub struct Val;
    pub struct IoCall;
    pub struct IoRet;
}
#[cfg(not(feature = "model"))]
pub use erased::*;

verus! {

/// An argument: a number, a slice the kernel reads, or one it may write.
pub enum A<'a> { N(u64), R(&'a [u8]), W(&'a mut [u8]) }

impl<'a> A<'a> {
    pub open spec fn v(self) -> Val { match self { A::N(n) => Val::Num(n), A::R(b) => Val::In(b@), A::W(b) => Val::Out(b@) } }

    #[verifier::prophetic]
    pub open spec fn fin(self) -> Seq<u8> { match self { A::W(b) => final(b)@, _ => seq![] } }
}

/// What a holder knows of the kernel: `x86::rt_call::kern_step` says how a call changes it. A new one knows nothing, and there
/// is an answer to every call made with it: what `Wrap` promises is not empty.
pub tracked struct Kern<W> { ghost v: KernV, w: core::marker::PhantomData<W> }

impl<W> Kern<W> {
    pub closed spec fn view(self) -> KernV { self.v }

    pub proof fn new() -> (tracked k: Kern<W>)
        ensures k@ == (KernV { own: Set::empty(), log: Seq::empty() }), x86::rt_call_wit::answers(k@),
    {
        x86::rt_call_wit::lemma_answers(KernV { own: Set::empty(), log: Seq::empty() });
        Kern { v: KernV { own: Set::empty(), log: Seq::empty() }, w: core::marker::PhantomData }
    }
}

pub open spec fn argv(nr: u64, a: Val, b: Val, c: Val, d: Val, e: Val, f: Val) -> Seq<Val> { seq![Val::Num(nr), a, b, c, d, e, f] }

pub open spec fn outv(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>, e: Seq<u8>, f: Seq<u8>) -> Seq<Seq<u8>> { seq![seq![], a, b, c, d, e, f] }

/// **The boundary**: the two pieces of assembly this crate calls (rt.s), which the executable's `glue` implements in one line each.
/// The contracts are the ones proved on the image's bytes, and that those bytes keep them is what a `tv` row for the call will
/// show (docs/x86/runtime.md §6).
pub trait Wrap: Sized {
    /// One system call but `exit_group`: `rt_sys6` with the slices' addresses. `x86::rt_sys::sys6_contract`, entered as
    /// `x86::rt_call::entered` says.
    fn sys6(nr: u64, a: A<'_>, b: A<'_>, c: A<'_>, d: A<'_>, e: A<'_>, f: A<'_>, Tracked(k): Tracked<&mut Kern<Self>>) -> (r: u64)
        requires sys6_may(argv(nr, a.v(), b.v(), c.v(), d.v(), e.v(), f.v())),
        ensures
            sys6_did(argv(nr, a.v(), b.v(), c.v(), d.v(), e.v(), f.v()), outv(a.fin(), b.fin(), c.fin(), d.fin(), e.fin(), f.fin()), r, old(k)@,
                final(k)@);

    /// `exit_group`: `rt_exit`, which does not return (`x86::rt_sys::exit_ok`).
    fn exit(code: u32) -> !;
}

/// `sys6` without the machine's states: the arguments fit a row, and the answer is one the row allows.
fn sys<W: Wrap>(nr: u64, a: A<'_>, b: A<'_>, c: A<'_>, d: A<'_>, e: A<'_>, f: A<'_>, Tracked(k): Tracked<&mut Kern<W>>) -> (r: u64)
    requires fits(argv(nr, a.v(), b.v(), c.v(), d.v(), e.v(), f.v())),
    ensures
        came_back(argv(nr, a.v(), b.v(), c.v(), d.v(), e.v(), f.v()), outv(a.fin(), b.fin(), c.fin(), d.fin(), e.fin(), f.fin()), r, old(k)@,
            final(k)@),
{
    let ghost k0 = k@;
    let ghost v = argv(nr, a.v(), b.v(), c.v(), d.v(), e.v(), f.v());
    let ghost o = outv(a.fin(), b.fin(), c.fin(), d.fin(), e.fin(), f.fin());
    proof { lemma_may(v); }
    let r = W::sys6(nr, a, b, c, d, e, f, Tracked(k));
    proof { lemma_told(v, o, r, k0, k@); }
    r
}

/// **The errors a call may come back with**: the kernel's error numbers, 1 to 4095 (`x86::sys::is_err`).
pub open spec fn allowed_sys_err(e: u64) -> bool { 1 <= e <= 4095 }

/// 0 is none, so a failure always names one.
pub proof fn lemma_allowed_sys_err_rejects()
    ensures !allowed_sys_err(0), !allowed_sys_err(4096),
{
}

/// The result, or the error number.
fn res(r: u64) -> (x: Result<u64, u64>)
    ensures x == if is_err(r) { Err::<u64, u64>((u64::MAX - r + 1) as u64) } else { Ok::<u64, u64>(r) }, x matches Err(e) ==> allowed_sys_err(e),
{
    if r >= 0xffff_ffff_ffff_f001 { Err(u64::MAX - r + 1) } else { Ok(r) }
}

/// `nr` is a call whose exchange with the kernel is not told in detail.
pub open spec fn one_more(k0: KernV, k1: KernV) -> bool { k1.own == k0.own && k1.log.len() == k0.log.len() + 1 }

pub fn close<W: Wrap>(fd: u64, Tracked(k): Tracked<&mut Kern<W>>)
    ensures one_more(old(k)@, final(k)@),
{
    let _ = sys::<W>(3, A::N(fd), A::N(0), A::N(0), A::N(0), A::N(0), A::N(0), Tracked(k));
}

pub open spec fn wrote(fd: u64, b: Seq<u8>, r: u64) -> (IoCall, IoRet) {
    (IoCall { nr: SYS_WRITE, args: seq![int_of(fd), b.len() as u64], sent: b }, IoRet { ret: r, got: seq![] })
}

/// How much of `b` was written; 0 at an error.
fn write<W: Wrap>(fd: u64, b: &[u8], Tracked(k): Tracked<&mut Kern<W>>) -> (r: usize)
    ensures r <= b@.len(), final(k)@.own == old(k)@.own, exists|x: u64| final(k)@.log == old(k)@.log.push(#[trigger] wrote(fd, b@, x)),
{
    let ghost a = argv(1, Val::Num(fd), Val::In(b@), Val::Num(b@.len() as u64), Val::Num(0), Val::Num(0), Val::Num(0));
    let r = sys::<W>(1, A::N(fd), A::R(b), A::N(b.len() as u64), A::N(0), A::N(0), A::N(0), Tracked(k));
    assert(exch(a, outv(seq![], seq![], seq![], seq![], seq![], seq![]), r) == Some(wrote(fd, b@, r)));
    match res(r) { Ok(n) => n as usize, Err(_) => 0 }
}

/// All of `b` to stderr; stops at an error.
pub fn log<W: Wrap>(b: &[u8], Tracked(k): Tracked<&mut Kern<W>>)
    ensures final(k)@.own == old(k)@.own,
{
    let mut at = 0;
    while at < b.len()
        invariant at <= b@.len(), k@.own == old(k)@.own,
        decreases b@.len() - at,
    {
        let n = write::<W>(2, vstd::slice::slice_subrange(b, at, b.len()), Tracked(k));
        if n == 0 { return; }
        at += n;
    }
}

/// `b` to stderr in one call; what the kernel leaves over is lost. For `die`: no slicing, so nothing in it can panic, also as compiled.
fn say<W: Wrap>(b: &[u8], Tracked(k): Tracked<&mut Kern<W>>) {
    let _ = write::<W>(2, b, Tracked(k));
}

/// `what:n` in one line on stderr, without the allocator or `core::fmt`, then exit. The panic handler ends here, and the checked stack bound
/// (`x86::stk`) refuses a panic inside a panic, so the machine code of this function must have no call that panics.
pub fn die<W: Wrap>(what: &[u8], n: u64, code: u32) -> ! {
    let tracked mut k = Kern::<W>::new();
    let mut d = [0u8; 20];
    let mut i = 20;
    let mut n = n;
    while i > 0
        invariant_except_break i == 20 || n > 0,
        invariant 0 <= i <= 20,
        ensures i < 20,
        decreases i,
    {
        i -= 1;
        d[i] = 48 + (n % 10) as u8;
        n /= 10;
        if n == 0 { break; }
    }
    say::<W>(b"server stopped: ", Tracked(&mut k));
    say::<W>(what, Tracked(&mut k));
    say::<W>(b":", Tracked(&mut k));
    while i < 20
        invariant i <= 20,
        decreases 20 - i,
    {
        say::<W>(&[d[i]], Tracked(&mut k));
        i += 1;
    }
    say::<W>(b"\n", Tracked(&mut k));
    W::exit(code)
}

/// A new private zeroed mapping of `len` bytes.
pub fn mmap<W: Wrap>(len: u64, Tracked(k): Tracked<&mut Kern<W>>) -> (r: Result<u64, u64>)
    ensures
        final(k)@.log == old(k)@.log,
        match r { Ok(p) => granted(old(k)@, final(k)@, p, len), Err(_) => final(k)@.own == old(k)@.own },
        r matches Err(e) ==> allowed_sys_err(e),
{
    let ghost a = argv(9, Val::Num(0), Val::Num(len), Val::Num(3), Val::Num(0x22), Val::Num(u64::MAX), Val::Num(0));
    assert(num(a[2]) == len);
    res(sys::<W>(9, A::N(0), A::N(len), A::N(3), A::N(0x22), A::N(u64::MAX), A::N(0), Tracked(k)))
}

/// The little-endian word at `at`.
fn word(b: &[u8], at: usize) -> (r: u64)
    requires at <= 8, at + 8 <= b@.len(),
{
    let mut r = 0u64;
    let mut i = 8;
    while i > 0
        invariant i <= 8, at <= 8, at + 8 <= b@.len(),
        decreases i,
    {
        i -= 1;
        r = (r << 8) | b[at + i] as u64;
    }
    r
}

fn put_word(b: &mut [u8; 16], at: usize, v: u64)
    requires at + 8 <= 16,
{
    let mut v = v;
    let mut i = 0;
    while i < 8
        invariant i <= 8, at + 8 <= 16,
        decreases 8 - i,
    {
        b[at + i] = (v & 0xff) as u8;
        v = v >> 8;
        i += 1;
    }
}

/// `CLOCK_MONOTONIC` in µs.
pub fn clock_us<W: Wrap>(Tracked(k): Tracked<&mut Kern<W>>) -> (r: u64)
    ensures one_more(old(k)@, final(k)@),
{
    let mut t = [0u8; 16];
    match res(sys::<W>(228, A::N(1), A::W(&mut t), A::N(0), A::N(0), A::N(0), A::N(0), Tracked(k))) {
        Ok(_) => word(&t, 0).saturating_mul(1_000_000).saturating_add(word(&t, 8) / 1000),
        Err(e) => die::<W>(b"clock_gettime", e, 1),
    }
}

/// The bytes the generator gave in the exchanges `l`, one after the other.
pub open spec fn drawn(l: Seq<(IoCall, IoRet)>) -> Seq<u8>
    decreases l.len(),
{
    if l.len() == 0 { seq![] } else { drawn(l.drop_last()) + if l.last().0.nr == SYS_GETRANDOM { l.last().1.got } else { seq![] } }
}

pub open spec fn drew(n: u64, r: u64, g: Seq<u8>) -> (IoCall, IoRet) {
    (IoCall { nr: SYS_GETRANDOM, args: seq![n, 0], sent: seq![] }, IoRet { ret: r, got: g })
}

/// One call for the generator's bytes, which start `out`: how many.
fn draw<W: Wrap>(out: &mut [u8], Tracked(k): Tracked<&mut Kern<W>>) -> (r: usize)
    ensures
        0 < r <= old(out)@.len() == final(out)@.len(), final(k)@.own == old(k)@.own,
        final(k)@.log == old(k)@.log.push(drew(old(out)@.len() as u64, r as u64, final(out)@.subrange(0, r as int))),
{
    let n = out.len() as u64;
    let ghost a = argv(318, Val::Out(out@), Val::Num(n), Val::Num(0), Val::Num(0), Val::Num(0), Val::Num(0));
    assert(a[1] is Out);
    let r = sys::<W>(318, A::W(out), A::N(n), A::N(0), A::N(0), A::N(0), A::N(0), Tracked(k));
    match res(r) {
        Ok(0) => die::<W>(b"getrandom", 0, 1),
        Ok(g) => {
            assert(exch(a, outv(out@, seq![], seq![], seq![], seq![], seq![]), r) == Some(drew(n, r, out@.subrange(0, r as int))));
            g as usize
        },
        Err(e) => die::<W>(b"getrandom", e, 1),
    }
}

/// Fills `out` from the kernel's generator, waiting until it is seeded: **`out` is what the calls gave, in order, and
/// nothing else**. There is no fallback: the process stops.
pub fn random<W: Wrap>(out: &mut [u8], Tracked(k): Tracked<&mut Kern<W>>)
    ensures
        final(out)@.len() == old(out)@.len(), final(k)@.own == old(k)@.own,
        exists|l: Seq<(IoCall, IoRet)>| final(k)@.log == old(k)@.log + l && final(out)@ == #[trigger] drawn(l),
{
    let mut at = 0;
    let n = out.len();
    let ghost mut l: Seq<(IoCall, IoRet)> = seq![];
    assert(out@.subrange(0, 0) =~= drawn(l));
    assert(k@.log =~= old(k)@.log + l);
    while at < n
        invariant
            at <= n == out@.len() == old(out)@.len(), k@.own == old(k)@.own, k@.log == old(k)@.log + l, out@.subrange(0, at as int) == drawn(l),
        decreases n - at,
    {
        let ghost b0 = out@;
        let (done, rest) = out.split_at_mut(at);
        let m = rest.len();
        let g = draw::<W>(rest, Tracked(k));
        proof {
            let e = drew(m as u64, g as u64, out@.subrange(at as int, n as int).subrange(0, g as int));
            let l0 = l;
            l = l0.push(e);
            assert(l.drop_last() =~= l0 && l.last() == e);
            assert(out@.subrange(at as int, n as int) =~= final(rest)@);
            assert(k@.log =~= old(k)@.log + l);
            assert(out@.subrange(0, at + g) =~= b0.subrange(0, at as int) + e.1.got);
        }
        at += g;
    }
    assert(out@.subrange(0, n as int) =~= out@);
}

/// More than any certificate file or command line holds.
pub const FILE_MAX: usize = 0x100_0000;

/// What `fd` still holds, `None` at an error or above `FILE_MAX`.
fn read_all<W: Wrap>(fd: u64, Tracked(k): Tracked<&mut Kern<W>>) -> (r: Option<Vec<u8>>)
    ensures final(k)@.own == old(k)@.own,
{
    let mut out: Vec<u8> = Vec::new();
    let mut buf = [0u8; 4096];
    while out.len() <= FILE_MAX
        invariant k@.own == old(k)@.own, out@.len() <= FILE_MAX + 4096,
        decreases FILE_MAX + 4097 - out@.len(),
    {
        let ghost a = argv(0, Val::Num(fd), Val::Out(buf@), Val::Num(4096), Val::Num(0), Val::Num(0), Val::Num(0));
        assert(a[2] is Out);
        match res(sys::<W>(0, A::N(fd), A::W(&mut buf), A::N(4096), A::N(0), A::N(0), A::N(0), Tracked(k))) {
            Ok(0) => return Some(out),
            Ok(n) => out.extend_from_slice(vstd::slice::slice_subrange(&buf, 0, n as usize)),
            Err(_) => return None,
        }
    }
    None
}

/// The contents of the regular file `path` names, `None` when it names none, a call fails or it is above `FILE_MAX`.
pub fn read_file<W: Wrap>(path: &[u8], Tracked(k): Tracked<&mut Kern<W>>) -> (r: Option<Vec<u8>>)
    ensures final(k)@.own == old(k)@.own,
{
    if path.len() >= 4096 { return None; }
    let mut i = 0;
    while i < path.len()
        invariant i <= path@.len(), forall|j: int| 0 <= j < i ==> #[trigger] path@[j] != 0,
        decreases path@.len() - i,
    {
        if path[i] == 0 { return None; }
        i += 1;
    }
    let mut p = vstd::slice::slice_to_vec(path);
    p.push(0);
    // AT_FDCWD, O_RDONLY | O_CLOEXEC
    let fd = match res(sys::<W>(257, A::N(0xffff_ffff_ffff_ff9c), A::R(p.as_slice()), A::N(0x8_0000), A::N(0), A::N(0), A::N(0), Tracked(k))) {
        Ok(fd) => fd,
        Err(_) => return None,
    };
    let mut st = [0u8; 144];
    let r = match res(sys::<W>(5, A::N(fd), A::W(&mut st), A::N(0), A::N(0), A::N(0), A::N(0), Tracked(k))) {
        // st_mode, 32 bits at byte 24: S_IFREG
        Ok(_) => if st[25] & 0xf0 == 0x80 { read_all::<W>(fd, Tracked(k)) } else { None },
        Err(_) => None,
    };
    close::<W>(fd, Tracked(k));
    r
}

// ---- a UDP socket, by its descriptor; an address is a struct sockaddr_in or sockaddr_in6 as bytes ----

/// socket(2) with SOCK_DGRAM | SOCK_CLOEXEC, then bind(2). `sa` starts with the family, one byte.
pub fn udp<W: Wrap>(sa: &[u8], Tracked(k): Tracked<&mut Kern<W>>) -> (r: Result<u64, u64>)
    requires 0 < sa@.len() <= MAX,
    ensures final(k)@.own == old(k)@.own, r matches Err(e) ==> allowed_sys_err(e),
{
    let fd = match res(sys::<W>(41, A::N(sa[0] as u64), A::N(0x8_0002), A::N(0), A::N(0), A::N(0), A::N(0), Tracked(k))) {
        Ok(fd) => fd,
        Err(e) => return Err(e),
    };
    match res(sys::<W>(49, A::N(fd), A::R(sa), A::N(sa.len() as u64), A::N(0), A::N(0), A::N(0), Tracked(k))) {
        Ok(_) => Ok(fd),
        Err(e) => {
            close::<W>(fd, Tracked(k));
            Err(e)
        },
    }
}

fn opt<W: Wrap>(fd: u64, level: u64, name: u64, v: &[u8], Tracked(k): Tracked<&mut Kern<W>>) -> (r: bool)
    requires v@.len() <= 16,
    ensures one_more(old(k)@, final(k)@),
{
    res(sys::<W>(54, A::N(fd), A::N(level), A::N(name), A::R(v), A::N(v.len() as u64), A::N(0), Tracked(k))).is_ok()
}

/// An option whose value is a small C `int`.
pub fn set_int<W: Wrap>(fd: u64, level: u64, name: u64, v: u8, Tracked(k): Tracked<&mut Kern<W>>) -> (r: bool)
    ensures one_more(old(k)@, final(k)@),
{
    let b = [v, 0, 0, 0];
    opt::<W>(fd, level, name, &b, Tracked(k))
}

/// SO_RCVTIMEO; 0 waits without limit.
pub fn set_timeout<W: Wrap>(fd: u64, us: u64, Tracked(k): Tracked<&mut Kern<W>>) -> (r: bool)
    ensures one_more(old(k)@, final(k)@),
{
    let mut tv = [0u8; 16];
    put_word(&mut tv, 0, us / 1_000_000);
    put_word(&mut tv, 8, us % 1_000_000);
    opt::<W>(fd, 1, 20, &tv, Tracked(k))
}

/// A receipt on `fd` into `n` bytes that returned `r`: the datagram, the sender's address and its length.
pub open spec fn received(fd: u64, n: u64, r: u64, d: Seq<u8>, len: Seq<u8>, sa: Seq<u8>) -> (IoCall, IoRet) {
    (IoCall { nr: SYS_RECVFROM, args: seq![int_of(fd), n, 0, MAX as u64], sent: seq![] }, IoRet { ret: r, got: d + len + sa })
}

/// One call more, the receipt of `d` from `sa` with room for `room` bytes.
pub open spec fn got_one(k0: KernV, k1: KernV, fd: u64, room: nat, d: Seq<u8>, sa: Seq<u8>) -> bool {
    exists|len: Seq<u8>| k1.log == k0.log.push(#[trigger] received(fd, room as u64, d.len() as u64, d, len, sa))
}

/// One datagram: its length, and that of the sender's address in `sa`, cut to `MAX`.
pub fn recv<W: Wrap>(fd: u64, buf: &mut [u8], sa: &mut [u8; MAX], Tracked(k): Tracked<&mut Kern<W>>) -> (r: Option<(usize, usize)>)
    ensures
        final(buf)@.len() == old(buf)@.len(), final(k)@.own == old(k)@.own,
        r matches Some((n, m)) ==> n <= old(buf)@.len() && m <= MAX && got_one(old(k)@, final(k)@, fd, old(buf)@.len(), final(buf)@.subrange(0, n as int),
            final(sa)@.subrange(0, m as int)),
{
    let mut l = [MAX as u8, 0, 0, 0];
    let n = buf.len() as u64;
    let ghost a = argv(45, Val::Num(fd), Val::Out(buf@), Val::Num(n), Val::Num(0), Val::Out(sa@), Val::Out(l@));
    proof {
        assert(a[2] is Out && a[5] is Out && a[6] is Out);
        lemma_le4(l@);
    }
    let r = sys::<W>(45, A::N(fd), A::W(buf), A::N(n), A::N(0), A::W(sa), A::W(&mut l), Tracked(k));
    proof { lemma_le4(l@); }
    match res(r) {
        Ok(r) => {
            assert(r <= n);
            let m = if l[1] == 0 && l[2] == 0 && l[3] == 0 && l[0] < MAX as u8 { l[0] as usize } else { MAX };
            assert(k@.log == old(k)@.log.push(received(fd, n, r, buf@.subrange(0, r as int), l@, sa@.subrange(0, m as int))));
            let r = r as usize;
            assert(got_one(old(k)@, k@, fd, n as nat, buf@.subrange(0, r as int), sa@.subrange(0, m as int)));
            Some((r, m))
        },
        Err(_) => None,
    }
}

proof fn lemma_le4(b: Seq<u8>)
    requires b.len() == 4,
    ensures le_of(b) == b[0] as nat + 0x100 * (b[1] as nat + 0x100 * (b[2] as nat + 0x100 * (b[3] as nat))),
{
    let (c, d, e) = (b.subrange(1, 4), b.subrange(2, 4), b.subrange(3, 4));
    assert(c.subrange(1, 3) =~= d && d.subrange(1, 2) =~= e && e.subrange(1, 1).len() == 0);
    assert(le_of(e.subrange(1, 1)) == 0);
    assert(le_of(e) == b[3] as nat);
    assert(le_of(d) == b[2] as nat + 0x100 * le_of(e));
    assert(le_of(c) == b[1] as nat + 0x100 * le_of(d));
}

pub open spec fn sent(fd: u64, d: Seq<u8>, sa: Seq<u8>, r: u64) -> (IoCall, IoRet) {
    (IoCall { nr: SYS_SENDTO, args: seq![int_of(fd), d.len() as u64, 0x4000, sa.len() as u64], sent: d + sa }, IoRet { ret: r, got: seq![] })
}

/// Sends `d` to `sa` (MSG_NOSIGNAL): the kernel's result.
pub fn send<W: Wrap>(fd: u64, d: &[u8], sa: &[u8], Tracked(k): Tracked<&mut Kern<W>>) -> (r: u64)
    requires sa@.len() <= MAX,
    ensures final(k)@.own == old(k)@.own, final(k)@.log == old(k)@.log.push(sent(fd, d@, sa@, r)),
{
    let ghost a = argv(44, Val::Num(fd), Val::In(d@), Val::Num(d@.len() as u64), Val::Num(0x4000), Val::In(sa@), Val::Num(sa@.len() as u64));
    let r = sys::<W>(44, A::N(fd), A::R(d), A::N(d.len() as u64), A::N(0x4000), A::R(sa), A::N(sa.len() as u64), Tracked(k));
    assert(exch(a, outv(seq![], seq![], seq![], seq![], seq![], seq![]), r) == Some(sent(fd, d@, sa@, r)));
    r
}

} // verus!
