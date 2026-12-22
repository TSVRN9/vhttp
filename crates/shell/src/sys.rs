//! The system calls: `Sys` is all the unverified adapter `crates/os` implements,
//! one method per system call, over integers and byte buffers. No method has a requires or an ensures, so any value the
//! OS returns is consistent with it, and every call is memory-safe whatever its arguments, so the adapter's `unsafe`
//! rests on nothing proved here. `Rec` is the one holder of a `Sys`: it records each call with what came back, so a
//! statement about the calls made is a statement about `Rec::log`.
//!
//! The numbers are Linux's on a little-endian machine; `crates/os` checks each against libc at compile time.
use vstd::prelude::*;

use crate::theorem::MAX_RECV;

verus! {

pub const AF_INET: i32 = 2;

pub const AF_INET6: i32 = 10;

pub const IPPROTO_IP: i32 = 0;

pub const IPPROTO_IPV6: i32 = 41;

pub const IP_MTU_DISCOVER: i32 = 10;

pub const IPV6_MTU_DISCOVER: i32 = 23;

pub const IPV6_V6ONLY: i32 = 26;

pub const IPV6_DONTFRAG: i32 = 62;

/// `IP_PMTUDISC_PROBE` and `IPV6_PMTUDISC_PROBE`: DF set, the kernel's path MTU ignored.
pub const PMTUDISC_PROBE: i32 = 3;

pub const SIGINT: u64 = 2;

pub const SIGTERM: u64 = 15;

/// The length of a `sockaddr_in6`, the longest address used.
pub const SA_MAX: usize = 28;

/// One `read`'s buffer.
pub const CHUNK: usize = 4096;

/// One `getrandom`'s buffer: at most 256 bytes are never cut short (getrandom(2)).
pub const RAND_CHUNK: usize = 256;

/// The calls. A result below 0 is the negated errno.
pub trait Sys {
    /// The arguments, without the program's name.
    fn args(&mut self) -> (r: Vec<Vec<u8>>);

    /// open(2), read only: a descriptor.
    fn open(&mut self, path: &Vec<u8>) -> (r: i64);

    /// read(2): the bytes read, 0 at the end.
    fn read(&mut self, fd: i32, buf: &mut [u8; CHUNK]) -> (r: i64);

    /// close(2).
    fn close(&mut self, fd: i32) -> (r: i64);

    /// write(2).
    fn write(&mut self, fd: i32, d: &[u8]) -> (r: i64);

    /// socket(2), a UDP socket of family `domain`, closed on exec.
    fn socket(&mut self, domain: i32) -> (r: i64);

    /// setsockopt(2) with an `int`.
    fn setsockopt(&mut self, fd: i32, level: i32, name: i32, val: i32) -> (r: i64);

    /// bind(2) to the first `len` bytes of `sa`.
    fn bind(&mut self, fd: i32, sa: &[u8; SA_MAX], len: usize) -> (r: i64);

    /// rt_sigprocmask(2), SIG_BLOCK: the signals of `mask` (bit `n - 1` is signal `n`) wait.
    fn sigblock(&mut self, mask: u64) -> (r: i64);

    /// signalfd4(2), close on exec: a descriptor that is ready while a signal of `mask` waits.
    fn signalfd(&mut self, mask: u64) -> (r: i64);

    /// ppoll(2) for input on `fd` and, unless it is negative, on `sig`, for at most `timeout` (seconds, nanoseconds;
    /// `None`: no limit): the number ready, and what each is ready for.
    fn wait(&mut self, fd: i32, sig: i32, timeout: Option<(i64, i64)>) -> (r: (i64, i16, i16));

    /// recvfrom(2) without waiting: the datagram's length, the sender's address in `sa` and its length.
    fn recvfrom(&mut self, fd: i32, buf: &mut [u8; MAX_RECV], sa: &mut [u8; SA_MAX]) -> (r: (i64, usize));

    /// sendto(2) to the first `len` bytes of `sa`.
    fn sendto(&mut self, fd: i32, d: &[u8], sa: &[u8; SA_MAX], len: usize) -> (r: i64);

    /// clock_gettime(2) of CLOCK_MONOTONIC: seconds, nanoseconds.
    fn clock(&mut self) -> (r: (i64, i64));

    /// getrandom(2).
    fn getrandom(&mut self, buf: &mut [u8; RAND_CHUNK]) -> (r: i64);

    /// exit_group(2).
    fn exit(&mut self, code: i32) -> !;
}

/// One call, with its arguments and what came back.
#[allow(inconsistent_fields)]
pub ghost enum Call {
    Args(Seq<Seq<u8>>),
    Open { path: Seq<u8>, fd: i64 },
    Read { fd: i32, got: Seq<u8> },
    /// A `read` whose result is no length of its buffer: an errno.
    ReadErr { fd: i32, r: i64 },
    Close { fd: i32 },
    Write { fd: i32, d: Seq<u8> },
    Socket { domain: i32, fd: i64 },
    SetOpt { fd: i32, level: i32, name: i32, val: i32, r: i64 },
    Bind { fd: i32, sa: Seq<u8>, r: i64 },
    SigBlock { mask: u64, r: i64 },
    SignalFd { mask: u64, fd: i64 },
    Wait { fd: i32, sig: i32, timeout: Option<(i64, i64)>, r: (i64, i16, i16) },
    Recv { fd: i32, r: i64 },
    Send { fd: i32, sa: Seq<u8>, d: Seq<u8>, r: i64 },
    Clock { r: (i64, i64) },
    Random { r: i64 },
}

/// The holder of the system calls. `s` is private and every method is one call and its record, so `log` is every call
/// this process made, in order, but `exit`.
pub struct Rec<S: Sys> {
    s: S,
    log: Ghost<Seq<Call>>,
}

impl<S: Sys> Rec<S> {
    /// Every call made, in order.
    pub closed spec fn log(&self) -> Seq<Call> {
        self.log@
    }

    pub fn new(s: S) -> (r: Self)
        ensures
            r.log() == Seq::<Call>::empty(),
    {
        Rec { s, log: Ghost(Seq::empty()) }
    }

    pub fn args(&mut self) -> (r: Vec<Vec<u8>>)
        ensures
            final(self).log() == old(self).log().push(Call::Args(r@.map_values(|v: Vec<u8>| v@))),
    {
        let r = self.s.args();
        self.log = Ghost(self.log@.push(Call::Args(r@.map_values(|v: Vec<u8>| v@))));
        r
    }

    pub fn open(&mut self, path: &Vec<u8>) -> (r: i64)
        ensures
            final(self).log() == old(self).log().push(Call::Open { path: path@, fd: r }),
    {
        let r = self.s.open(path);
        self.log = Ghost(self.log@.push(Call::Open { path: path@, fd: r }));
        r
    }

    /// `n` bytes at the front of `buf`, when the result is `n`, a length of it.
    pub fn read(&mut self, fd: i32, buf: &mut [u8; CHUNK]) -> (r: i64)
        ensures
            final(self).log() == old(self).log().push(
                if 0 <= r <= CHUNK {
                    Call::Read { fd, got: final(buf)@.take(r as int) }
                } else {
                    Call::ReadErr { fd, r }
                },
            ),
    {
        let r = self.s.read(fd, buf);
        self.log = Ghost(
            self.log@.push(
                if 0 <= r <= CHUNK {
                    Call::Read { fd, got: buf@.take(r as int) }
                } else {
                    Call::ReadErr { fd, r }
                },
            ),
        );
        r
    }

    pub fn close(&mut self, fd: i32)
        ensures
            final(self).log() == old(self).log().push(Call::Close { fd }),
    {
        let _ = self.s.close(fd);
        self.log = Ghost(self.log@.push(Call::Close { fd }));
    }

    pub fn write(&mut self, fd: i32, d: &[u8])
        ensures
            final(self).log() == old(self).log().push(Call::Write { fd, d: d@ }),
    {
        let _ = self.s.write(fd, d);
        self.log = Ghost(self.log@.push(Call::Write { fd, d: d@ }));
    }

    pub fn socket(&mut self, domain: i32) -> (r: i64)
        ensures
            final(self).log() == old(self).log().push(Call::Socket { domain, fd: r }),
    {
        let r = self.s.socket(domain);
        self.log = Ghost(self.log@.push(Call::Socket { domain, fd: r }));
        r
    }

    pub fn setsockopt(&mut self, fd: i32, level: i32, name: i32, val: i32) -> (r: i64)
        ensures
            final(self).log() == old(self).log().push(Call::SetOpt { fd, level, name, val, r }),
    {
        let r = self.s.setsockopt(fd, level, name, val);
        self.log = Ghost(self.log@.push(Call::SetOpt { fd, level, name, val, r }));
        r
    }

    pub fn bind(&mut self, fd: i32, sa: &[u8; SA_MAX], len: usize) -> (r: i64)
        requires
            len <= SA_MAX,
        ensures
            final(self).log() == old(self).log().push(Call::Bind { fd, sa: sa@.take(len as int), r }),
    {
        let r = self.s.bind(fd, sa, len);
        self.log = Ghost(self.log@.push(Call::Bind { fd, sa: sa@.take(len as int), r }));
        r
    }

    pub fn sigblock(&mut self, mask: u64) -> (r: i64)
        ensures
            final(self).log() == old(self).log().push(Call::SigBlock { mask, r }),
    {
        let r = self.s.sigblock(mask);
        self.log = Ghost(self.log@.push(Call::SigBlock { mask, r }));
        r
    }

    pub fn signalfd(&mut self, mask: u64) -> (r: i64)
        ensures
            final(self).log() == old(self).log().push(Call::SignalFd { mask, fd: r }),
    {
        let r = self.s.signalfd(mask);
        self.log = Ghost(self.log@.push(Call::SignalFd { mask, fd: r }));
        r
    }

    pub fn wait(&mut self, fd: i32, sig: i32, timeout: Option<(i64, i64)>) -> (r: (i64, i16, i16))
        ensures
            final(self).log() == old(self).log().push(Call::Wait { fd, sig, timeout, r }),
    {
        let r = self.s.wait(fd, sig, timeout);
        self.log = Ghost(self.log@.push(Call::Wait { fd, sig, timeout, r }));
        r
    }

    pub fn recvfrom(&mut self, fd: i32, buf: &mut [u8; MAX_RECV], sa: &mut [u8; SA_MAX]) -> (r: (i64, usize))
        ensures
            final(self).log() == old(self).log().push(Call::Recv { fd, r: r.0 }),
    {
        let r = self.s.recvfrom(fd, buf, sa);
        self.log = Ghost(self.log@.push(Call::Recv { fd, r: r.0 }));
        r
    }

    pub fn sendto(&mut self, fd: i32, d: &[u8], sa: &[u8; SA_MAX], len: usize) -> (r: i64)
        requires
            len <= SA_MAX,
        ensures
            final(self).log() == old(self).log().push(Call::Send { fd, sa: sa@.take(len as int), d: d@, r }),
    {
        let r = self.s.sendto(fd, d, sa, len);
        self.log = Ghost(self.log@.push(Call::Send { fd, sa: sa@.take(len as int), d: d@, r }));
        r
    }

    pub fn clock(&mut self) -> (r: (i64, i64))
        ensures
            final(self).log() == old(self).log().push(Call::Clock { r }),
    {
        let r = self.s.clock();
        self.log = Ghost(self.log@.push(Call::Clock { r }));
        r
    }

    pub fn getrandom(&mut self, buf: &mut [u8; RAND_CHUNK]) -> (r: i64)
        ensures
            final(self).log() == old(self).log().push(Call::Random { r }),
    {
        let r = self.s.getrandom(buf);
        self.log = Ghost(self.log@.push(Call::Random { r }));
        r
    }

    /// Ends the process.
    pub fn exit(&mut self, code: i32) -> !
    {
        self.s.exit(code)
    }
}

} // verus!
