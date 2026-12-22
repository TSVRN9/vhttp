//! The shell's `Io` over `sys`: what `crates/os` does over std, call for call. The trait asks for nothing (design §5.2); the
//! ensures here say more: what is sent is the datagram and its address and nothing else, what is received is what the kernel
//! gave, and the random bytes are the generator's.
use crate::sockaddr;
use crate::sys::*;
use liballoc::vec::Vec;
use shell::io::{Io, RAND_POOL};
use shell::theorem::{Addr, MAX_RECV};
use vstd::prelude::*;

verus! {

pub struct OsIo<W> {
    fd: u64,
    start: u64,
    k: Tracked<Kern<W>>,
}

/// Why a step of start-up failed, and the error number if it has one.
pub struct Stop { pub what: &'static [u8], pub errno: u64 }

/// **Why start-up may stop**: the kernel gave no socket, and its error number is reported; or the operator's input is refused, by one of
/// three messages and without a number.
pub open spec fn allowed_stop_err(e: Stop) -> bool {
    ||| e.what@ == b"bind"@ && allowed_sys_err(e.errno)
    ||| e.errno == 0 && (e.what@ == b"cannot read the arguments from /proc/self/cmdline"@ || e.what@ == b"usage: --cert FILE --key FILE [ADDRESS]"@
        || e.what@ == b"configuration refused"@)
}

/// Stopping for want of a socket without saying why is not allowed.
pub proof fn lemma_allowed_stop_err_rejects(e: Stop)
    requires e.what@.len() == 4, e.errno == 0,
    ensures !allowed_stop_err(e),
{
}

/// Requests the DF bit (RFC 9000 §14; design §5.5 item 4), the options `os::request_df` sets, by their numbers:
/// IP_MTU_DISCOVER (10) and IPV6_MTU_DISCOVER (23) to PMTUDISC_PROBE (3), IPV6_DONTFRAG (62) to 1.
fn request_df<W: Wrap>(fd: u64, v6: bool, Tracked(k): Tracked<&mut Kern<W>>) -> (r: bool) {
    let v4 = set_int::<W>(fd, 0, 10, 3, Tracked(k));
    if v6 {
        let a = set_int::<W>(fd, 41, 23, 3, Tracked(k));
        let b = set_int::<W>(fd, 41, 62, 1, Tracked(k));
        a && b && v4
    } else {
        v4
    }
}

/// The last call was a receipt of `d`, and `b` is the address the kernel wrote with it.
pub open spec fn from_kernel(k: KernV, fd: u64, d: Seq<u8>, b: Seq<u8>) -> bool {
    sockaddr::addr_ok(b) && exists|k0: KernV, sa: Seq<u8>| #[trigger] got_one(k0, k, fd, MAX_RECV as nat, d, sa) && sockaddr::addr_of(sa) == Some(b)
}

impl<W: Wrap> OsIo<W> {
    pub closed spec fn fd(self) -> u64 { self.fd }

    /// What is known of the kernel.
    pub closed spec fn kern(self) -> KernV { self.k@@ }

    /// The exchanges with it so far.
    pub open spec fn hist(self) -> Seq<(IoCall, IoRet)> { self.kern().log }

    /// A UDP socket on `a` with the DF request made, and the request's result.
    pub fn open(a: &Addr, Tracked(k): Tracked<Kern<W>>) -> (r: Result<(OsIo<W>, bool), Stop>)
        ensures r matches Err(e) ==> allowed_stop_err(e),
    {
        let tracked mut k = k;
        let (sa, n) = sockaddr::of_addr(&a.b);
        let sa: &[u8] = &sa;
        let fd = match udp::<W>(vstd::slice::slice_subrange(sa, 0, n), Tracked(&mut k)) {
            Ok(fd) => fd,
            Err(errno) => return Err(Stop { what: b"bind", errno }),
        };
        let df = request_df::<W>(fd, n == 28, Tracked(&mut k));
        let start = clock_us::<W>(Tracked(&mut k));
        Ok((OsIo { fd, start, k: Tracked(k) }, df))
    }
}

impl<W: Wrap> Io for OsIo<W> {
    /// The last exchange was the receipt: `buf` starts with its datagram, and the address is the one the kernel wrote.
    fn recv(&mut self, buf: &mut [u8; MAX_RECV], wait_until: Option<u64>) -> (r: Option<(usize, Addr)>)
        ensures
            r matches Some((n, a)) ==> n <= MAX_RECV && from_kernel(final(self).kern(), old(self).fd(), final(buf)@.subrange(0, n as int), a.b@),
    {
        // a zero timeout waits without limit, so the wait is at least 1 µs
        let wait = match wait_until {
            None => 0,
            Some(t) => {
                let w = t.saturating_sub(self.clock());
                if w == 0 { 1 } else { w }
            },
        };
        if !set_timeout::<W>(self.fd, wait, Tracked(self.k.borrow_mut())) { return None; }
        let ghost k0 = self.kern();
        let mut sa = [0u8; sockaddr::MAX];
        let (n, m) = match recv::<W>(self.fd, buf, &mut sa, Tracked(self.k.borrow_mut())) {
            Some(x) => x,
            None => return None,
        };
        let sa: &[u8] = &sa;
        let sa = vstd::slice::slice_subrange(sa, 0, m);
        proof { sockaddr::lemma_addr_ok(sa@); }
        match sockaddr::to_addr(sa) {
            Some(b) => {
                assert(from_kernel(self.kern(), old(self).fd(), buf@.subrange(0, n as int), b@)) by {
                    assert(got_one(k0, self.kern(), old(self).fd(), MAX_RECV as nat, buf@.subrange(0, n as int), sa@));
                }
                Some((n, Addr { b }))
            },
            None => None,
        }
    }

    /// One exchange: `d` to `to`, whole.
    fn send(&mut self, d: &[u8], to: Addr) -> (r: bool)
        ensures
            exists|n: u64| final(self).hist() == old(self).hist().push(#[trigger] sent(old(self).fd(), d@, sockaddr::sa_of(to.b@), n)) && r == (n == d@.len()),
    {
        let (sa, n) = sockaddr::of_addr(&to.b);
        let sa: &[u8] = &sa;
        let r = send::<W>(self.fd, d, vstd::slice::slice_subrange(sa, 0, n), Tracked(self.k.borrow_mut()));
        assert(self.hist() == old(self).hist().push(sent(old(self).fd(), d@, sockaddr::sa_of(to.b@), r)));
        r == d.len() as u64
    }

    fn clock(&mut self) -> (r: u64)
        ensures final(self).fd() == old(self).fd(),
    { clock_us::<W>(Tracked(self.k.borrow_mut())).saturating_sub(self.start) }

    /// The bytes are the generator's.
    fn random(&mut self, out: &mut [u8; RAND_POOL])
        ensures exists|l: Seq<(IoCall, IoRet)>| final(self).hist() == old(self).hist() + l && final(out)@ == #[trigger] drawn(l),
    { random::<W>(out, Tracked(self.k.borrow_mut())) }

    fn log(&mut self, line: &[u8]) {
        // one write per line, so lines of other writers of the same file do not split it
        let mut l = vstd::slice::slice_to_vec(line);
        l.push(10);
        log::<W>(l.as_slice(), Tracked(self.k.borrow_mut()));
    }
}

} // verus!
