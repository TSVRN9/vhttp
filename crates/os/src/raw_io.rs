//! The adapter over `rt`'s system calls (feature `nostd`): what `std_io` does, call for call, without std or libc.
use alloc::{format, string::String, vec::Vec};
use rt::{sockaddr, sys};
use shell::io::{Io, RAND_POOL};
use shell::theorem::{Addr, MAX_RECV};

pub struct OsIo {
    sock: sys::Udp,
    start: u64,
}

/// Requests the DF bit (RFC 9000 §14; design §5.5 item 4), the options `std_io::request_df` sets, by their numbers:
/// IP_MTU_DISCOVER (10) and IPV6_MTU_DISCOVER (23) to PMTUDISC_PROBE (3), IPV6_DONTFRAG (62) to 1.
fn request_df(sock: &sys::Udp, v6: bool) -> bool {
    let v4 = sock.set_int(0, 10, 3);
    if v6 { sock.set_int(41, 23, 3) & sock.set_int(41, 62, 1) & v4 } else { v4 }
}

impl OsIo {
    /// A UDP socket on `a` with the DF request made, and the request's result.
    pub fn open(a: &Addr) -> Result<(OsIo, bool), String> {
        let (sa, n) = sockaddr::of_addr(&a.b);
        let sock = sys::Udp::bind(&sa[..n]).map_err(|e| format!("bind: error {}", e.0))?;
        let df = request_df(&sock, n == 28);
        Ok((OsIo { sock, start: sys::clock_us() }, df))
    }
}

impl Io for OsIo {
    fn recv(&mut self, buf: &mut [u8; MAX_RECV], wait_until: Option<u64>) -> Option<(usize, Addr)> {
        // a zero timeout waits without limit, so the wait is at least 1 µs
        let wait = wait_until.map_or(0, |t| t.saturating_sub(self.clock()).max(1));
        if !self.sock.set_timeout(wait) {
            return None;
        }
        let mut sa = [0u8; sockaddr::MAX];
        let (n, k) = self.sock.recv(buf, &mut sa).ok()?;
        if n > buf.len() {
            return None;
        }
        Some((n, Addr { b: sockaddr::to_addr(sa.get(..k)?)? }))
    }

    fn send(&mut self, d: &[u8], to: Addr) -> bool {
        let (sa, n) = sockaddr::of_addr(&to.b);
        self.sock.send(d, &sa[..n]) == Ok(d.len())
    }

    fn clock(&mut self) -> u64 { sys::clock_us().saturating_sub(self.start) }

    fn random(&mut self, out: &mut [u8; RAND_POOL]) { sys::random(out) }

    fn log(&mut self, line: &[u8]) {
        // one write per line, so lines of other writers of the same file do not split it
        let mut l = Vec::with_capacity(line.len() + 1);
        l.extend_from_slice(line);
        l.push(b'\n');
        sys::log(&l);
    }
}

/// The operator's inputs, forwarded as bytes: every argument, and for each one the contents of the regular file it
/// names (empty when it names none). The verified loader decides what they mean (fills SH-6..8).
pub fn inputs(args: &[&[u8]]) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let files = args.iter().map(|a| sys::read_file(a).unwrap_or_default()).collect();
    (args.iter().map(|a| a.to_vec()).collect(), files)
}
