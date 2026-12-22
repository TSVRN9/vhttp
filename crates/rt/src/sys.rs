//! The system calls the server makes, one function each, all through `rt_sys6`: `x86::sys` has a row for each number and
//! argument shape used here, and no other call is made. A result in -4095..-1 is an error number.

extern "C" {
    fn rt_sys6(nr: u64, a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64) -> i64;
    fn rt_exit(code: u32) -> !;
}

/// The error number of a failed call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Errno(pub u32);

pub const EINTR: Errno = Errno(4);

fn res(r: i64) -> Result<u64, Errno> {
    if (-4095..0).contains(&r) { Err(Errno(r.unsigned_abs() as u32)) } else { Ok(r as u64) }
}

pub fn exit(code: u32) -> ! {
    // SAFETY: takes no pointer and does not return.
    unsafe { rt_exit(code) }
}

pub fn write(fd: u32, b: &[u8]) -> Result<usize, Errno> {
    // SAFETY: the kernel reads `b`, which is live for the call.
    res(unsafe { rt_sys6(1, fd as u64, b.as_ptr() as u64, b.len() as u64, 0, 0, 0) }).map(|n| n as usize)
}

/// All of `b` to stderr; stops at an error other than EINTR.
pub fn log(b: &[u8]) {
    let mut b = b;
    while !b.is_empty() {
        match write(2, b) {
            Ok(n) if n > 0 && n <= b.len() => b = &b[n..],
            Err(EINTR) => {},
            _ => return,
        }
    }
}

/// `what:n` in one line on stderr, without the allocator or `core::fmt`, then exit.
pub fn die(what: &[u8], n: u64, code: u32) -> ! {
    let mut d = [0u8; 20];
    let mut i = 20;
    let mut n = n;
    loop {
        i -= 1;
        d[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 || i == 0 { break; }
    }
    log(b"server stopped: ");
    log(what);
    log(b":");
    log(&d[i..]);
    log(b"\n");
    exit(code)
}

/// A new private zeroed mapping of `len` bytes.
pub fn mmap(len: u64) -> Result<u64, Errno> {
    // SAFETY: without MAP_FIXED the kernel replaces no mapping.
    res(unsafe { rt_sys6(9, 0, len, 3, 0x22, u64::MAX, 0) })
}

/// `CLOCK_MONOTONIC` in µs.
pub fn clock_us() -> u64 {
    let mut t = [0u64; 2];
    // SAFETY: the kernel writes a timespec, two 64-bit words, to `t`.
    match res(unsafe { rt_sys6(228, 1, t.as_mut_ptr() as u64, 0, 0, 0, 0) }) {
        Ok(_) => t[0].saturating_mul(1_000_000).saturating_add(t[1] / 1000),
        Err(e) => die(b"clock_gettime", e.0 as u64, 1),
    }
}

/// Fills `out` from the kernel's generator, waiting until it is seeded. There is no fallback: the process stops.
pub fn random(out: &mut [u8]) {
    let mut at = 0;
    while at < out.len() {
        let rest = &mut out[at..];
        // SAFETY: the kernel writes at most `rest.len()` bytes to `rest`.
        match res(unsafe { rt_sys6(318, rest.as_mut_ptr() as u64, rest.len() as u64, 0, 0, 0, 0) }) {
            Ok(n) if n > 0 && n as usize <= rest.len() => at += n as usize,
            Err(EINTR) => {},
            Err(e) => die(b"getrandom", e.0 as u64, 1),
            Ok(_) => die(b"getrandom", 0, 1),
        }
    }
}

/// An open file descriptor, closed on drop.
pub struct Fd(u32);

impl Drop for Fd {
    fn drop(&mut self) {
        // SAFETY: no memory is passed; the descriptor is this value's own.
        let _ = unsafe { rt_sys6(3, self.0 as u64, 0, 0, 0, 0, 0) };
    }
}

/// The contents of the regular file `path` names, `None` when it names none or a call fails.
pub fn read_file(path: &[u8]) -> Option<liballoc::vec::Vec<u8>> {
    let mut p = liballoc::vec::Vec::with_capacity(path.len() + 1);
    p.extend_from_slice(path);
    p.push(0);
    if path.contains(&0) || p.len() > 4096 {
        return None;
    }
    // AT_FDCWD, O_RDONLY | O_CLOEXEC. SAFETY: `p` is a NUL-terminated string.
    let fd = Fd(res(unsafe { rt_sys6(257, -100i64 as u64, p.as_ptr() as u64, 0x8_0000, 0, 0, 0) }).ok()? as u32);
    let mut st = [0u64; 18];
    // SAFETY: the kernel writes a struct stat, 144 bytes, to `st`.
    res(unsafe { rt_sys6(5, fd.0 as u64, st.as_mut_ptr() as u64, 0, 0, 0, 0) }).ok()?;
    // st_mode at byte 24: S_IFREG
    if st[3] as u32 & 0o170000 != 0o100000 {
        return None;
    }
    let mut out = liballoc::vec::Vec::new();
    let mut buf = [0u8; 4096];
    loop {
        // SAFETY: the kernel writes at most `buf.len()` bytes to `buf`.
        match res(unsafe { rt_sys6(0, fd.0 as u64, buf.as_mut_ptr() as u64, buf.len() as u64, 0, 0, 0) }) {
            Ok(0) => return Some(out),
            Ok(n) if n as usize <= buf.len() => out.extend_from_slice(&buf[..n as usize]),
            Err(EINTR) => {},
            _ => return None,
        }
    }
}

/// A UDP socket. An address is a struct sockaddr_in or sockaddr_in6 as bytes: 28 bytes hold either.
pub struct Udp(Fd);

impl Udp {
    /// socket(2) with SOCK_DGRAM | SOCK_CLOEXEC, then bind(2). `sa` starts with the family, host order.
    pub fn bind(sa: &[u8]) -> Result<Udp, Errno> {
        let fam = sa[0] as u64;
        // SAFETY: no memory is passed.
        let fd = Fd(res(unsafe { rt_sys6(41, fam, 0x8_0002, 0, 0, 0, 0) })? as u32);
        // SAFETY: the kernel reads `sa`.
        res(unsafe { rt_sys6(49, fd.0 as u64, sa.as_ptr() as u64, sa.len() as u64, 0, 0, 0) })?;
        Ok(Udp(fd))
    }

    fn opt(&self, level: u32, name: u32, p: u64, n: u64) -> bool {
        // SAFETY: the callers pass a live value of `n` bytes at `p`, which the kernel reads.
        res(unsafe { rt_sys6(54, self.0 .0 as u64, level as u64, name as u64, p, n, 0) }).is_ok()
    }

    pub fn set_int(&self, level: u32, name: u32, v: i32) -> bool { self.opt(level, name, &v as *const i32 as u64, 4) }

    /// SO_RCVTIMEO; 0 waits without limit.
    pub fn set_timeout(&self, us: u64) -> bool {
        let tv = [us / 1_000_000, us % 1_000_000];
        self.opt(1, 20, tv.as_ptr() as u64, 16)
    }

    /// One datagram: its length, and the sender's address and length in `sa`.
    pub fn recv(&self, buf: &mut [u8], sa: &mut [u8; crate::sockaddr::MAX]) -> Result<(usize, usize), Errno> {
        let mut n = crate::sockaddr::MAX as u32;
        // SAFETY: the kernel writes at most `buf.len()` bytes to `buf`, at most `n` to `sa`, and `n`.
        let r = res(unsafe {
            rt_sys6(45, self.0 .0 as u64, buf.as_mut_ptr() as u64, buf.len() as u64, 0, sa.as_mut_ptr() as u64, &mut n as *mut u32 as u64)
        })?;
        Ok((r as usize, n as usize))
    }

    pub fn send(&self, d: &[u8], sa: &[u8]) -> Result<usize, Errno> {
        // SAFETY: the kernel reads `d` and `sa`.
        res(unsafe { rt_sys6(44, self.0 .0 as u64, d.as_ptr() as u64, d.len() as u64, 0x4000, sa.as_ptr() as u64, sa.len() as u64) })
            .map(|n| n as usize)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn files() {
        let me = concat!(env!("CARGO_MANIFEST_DIR"), "/src/sys.rs");
        assert_eq!(read_file(me.as_bytes()).unwrap(), std::fs::read(me).unwrap());
        assert!(read_file(b"/nonexistent").is_none() && read_file(b"/").is_none() && read_file(b"/etc\0x").is_none());
    }

    #[test]
    fn random_and_clock() {
        let (mut a, mut b) = ([0u8; 700], [0u8; 700]);
        random(&mut a);
        random(&mut b);
        assert_ne!(a, b);
        let t = clock_us();
        assert!(t > 0 && clock_us() >= t);
    }

    #[test]
    fn udp() {
        use crate::sockaddr::{of_addr, to_addr, MAX};
        let (any, n) = of_addr(&[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 127, 0, 0, 1, 0, 0]);
        let s = Udp::bind(&any[..n]).unwrap();
        assert!(s.set_int(0, 10, 3) && s.set_timeout(1000));
        let (mut buf, mut sa) = ([0u8; 64], [0u8; MAX]);
        assert_eq!(s.recv(&mut buf, &mut sa), Err(Errno(11)));
        let peer = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
        let port = peer.local_addr().unwrap().port().to_be_bytes();
        let to = of_addr(&[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 127, 0, 0, 1, port[0], port[1]]);
        assert_eq!(s.send(b"ping", &to.0[..to.1]), Ok(4));
        let (k, from) = peer.recv_from(&mut buf).unwrap();
        assert_eq!(&buf[..k], b"ping");
        peer.send_to(b"pong!", from).unwrap();
        let (k, l) = s.recv(&mut buf, &mut sa).unwrap();
        assert_eq!((&buf[..k], &to_addr(&sa[..l]).unwrap()[13..]), (&b"pong!"[..], &[127, 0, 0, 1, port[0], port[1]][..]));
        assert!(Udp::bind(&[1; 16]).is_err());
    }
}
