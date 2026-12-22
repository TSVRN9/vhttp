//! The adapter (design §5.2, §5.5): `Os` implements `shell::sys::Sys`, one system call a method, and takes no decision:
//! which calls are made, with what, and what their results mean is verified code (`shell::host`). Every method is
//! memory-safe for any argument, since every pointer it passes is to a buffer it was given, with that buffer's length.
#![deny(unsafe_code)]

use shell::sys::{self, Sys, CHUNK, CTL_MAX, RAND_CHUNK, SA_MAX};
use shell::theorem::MAX_RECV;
use std::os::unix::ffi::OsStrExt;

pub struct Os;

// `shell::sys`'s numbers are this target's.
const _: () = {
    assert!(cfg!(target_os = "linux") && cfg!(target_endian = "little"));
    assert!(sys::AF_INET == libc::AF_INET && sys::AF_INET6 == libc::AF_INET6);
    assert!(sys::IPPROTO_IP == libc::IPPROTO_IP && sys::IPPROTO_IPV6 == libc::IPPROTO_IPV6);
    assert!(sys::IP_MTU_DISCOVER == libc::IP_MTU_DISCOVER && sys::IPV6_MTU_DISCOVER == libc::IPV6_MTU_DISCOVER);
    assert!(sys::IPV6_V6ONLY == libc::IPV6_V6ONLY && sys::IPV6_DONTFRAG == libc::IPV6_DONTFRAG);
    assert!(sys::PMTUDISC_PROBE == libc::IP_PMTUDISC_PROBE && sys::PMTUDISC_PROBE == libc::IPV6_PMTUDISC_PROBE);
    assert!(sys::SIGINT == libc::SIGINT as u64 && sys::SIGTERM == libc::SIGTERM as u64);
    assert!(sys::IP_PKTINFO == libc::IP_PKTINFO && sys::IPV6_RECVPKTINFO == libc::IPV6_RECVPKTINFO);
    assert!(SA_MAX == std::mem::size_of::<libc::sockaddr_in6>());
    // SAFETY: CMSG_LEN and CMSG_SPACE only compute.
    #[allow(unsafe_code)]
    unsafe {
        assert!(CTL_MAX == libc::CMSG_SPACE(std::mem::size_of::<libc::in6_pktinfo>() as u32) as usize);
        assert!(libc::CMSG_LEN(std::mem::size_of::<libc::in6_pktinfo>() as u32) == 36 && libc::IPV6_PKTINFO == 50);
        assert!(libc::CMSG_LEN(std::mem::size_of::<libc::in_pktinfo>() as u32) == 28);
    }
};

/// A call's result, or its errno negated.
fn res(r: i64) -> i64 {
    if r < 0 {
        -(std::io::Error::last_os_error().raw_os_error().unwrap_or(libc::EIO) as i64)
    } else {
        r
    }
}

#[allow(unsafe_code)]
impl Sys for Os {
    fn args(&mut self) -> Vec<Vec<u8>> {
        std::env::args_os().skip(1).map(|a| a.as_bytes().to_vec()).collect()
    }

    fn open(&mut self, path: &Vec<u8>) -> i64 {
        // a path with a zero byte names no file
        let Ok(p) = std::ffi::CString::new(path.as_slice()) else { return -(libc::ENOENT as i64) };
        // SAFETY: `p` is a live C string.
        res(unsafe { libc::open(p.as_ptr(), libc::O_RDONLY | libc::O_CLOEXEC) } as i64)
    }

    fn read(&mut self, fd: i32, buf: &mut [u8; CHUNK]) -> i64 {
        // SAFETY: `buf` is writable for its length.
        res(unsafe { libc::read(fd, buf.as_mut_ptr().cast(), buf.len()) } as i64)
    }

    fn close(&mut self, fd: i32) -> i64 {
        // SAFETY: no pointer; nothing here owns a descriptor by type.
        res(unsafe { libc::close(fd) } as i64)
    }

    fn write(&mut self, fd: i32, d: &[u8]) -> i64 {
        // SAFETY: `d` is readable for its length.
        res(unsafe { libc::write(fd, d.as_ptr().cast(), d.len()) } as i64)
    }

    fn socket(&mut self, domain: i32) -> i64 {
        // SAFETY: no pointer.
        res(unsafe { libc::socket(domain, libc::SOCK_DGRAM | libc::SOCK_CLOEXEC, 0) } as i64)
    }

    fn setsockopt(&mut self, fd: i32, level: i32, name: i32, val: i32) -> i64 {
        let n = std::mem::size_of_val(&val) as libc::socklen_t;
        // SAFETY: the pointer is to a live `int`, whose size is passed.
        res(unsafe { libc::setsockopt(fd, level, name, (&raw const val).cast(), n) } as i64)
    }

    fn bind(&mut self, fd: i32, sa: &[u8; SA_MAX], len: usize) -> i64 {
        // SAFETY: `sa` is readable for `len` cut to its size; the kernel copies it, whatever its alignment.
        res(unsafe { libc::bind(fd, sa.as_ptr().cast(), len.min(SA_MAX) as libc::socklen_t) } as i64)
    }

    fn sigblock(&mut self, mask: u64) -> i64 {
        let (m, none) = (&raw const mask, std::ptr::null::<u64>());
        // SAFETY: `mask` is the kernel's 8-byte signal set, whose size is passed; no old set is asked for.
        res(unsafe { libc::syscall(libc::SYS_rt_sigprocmask, libc::SIG_BLOCK, m, none, 8usize) })
    }

    fn signalfd(&mut self, mask: u64) -> i64 {
        // SAFETY: as above.
        res(unsafe { libc::syscall(libc::SYS_signalfd4, -1i32, &raw const mask, 8usize, libc::SFD_CLOEXEC) })
    }

    fn wait(&mut self, fd: i32, sig: i32, timeout: Option<(i64, i64)>) -> (i64, i16, i16) {
        let mut p = [fd, sig].map(|fd| libc::pollfd { fd, events: libc::POLLIN, revents: 0 });
        let t = timeout.map(|(s, ns)| libc::timespec { tv_sec: s, tv_nsec: ns });
        let t = t.as_ref().map_or(std::ptr::null(), |t| &raw const *t);
        // SAFETY: two live pollfds, a null or live timespec, and no signal mask.
        let r = res(unsafe { libc::ppoll(p.as_mut_ptr(), 2, t, std::ptr::null()) } as i64);
        (r, p[0].revents, p[1].revents)
    }

    fn recvmsg(&mut self, fd: i32, buf: &mut [u8; MAX_RECV], sa: &mut [u8; SA_MAX], ctl: &mut [u8; CTL_MAX]) -> (i64, usize, usize) {
        let mut v = libc::iovec { iov_base: buf.as_mut_ptr().cast(), iov_len: MAX_RECV };
        // SAFETY: a `msghdr` of zeros is one: null pointers, no lengths.
        let mut m: libc::msghdr = unsafe { std::mem::zeroed() };
        (m.msg_name, m.msg_namelen) = (sa.as_mut_ptr().cast(), SA_MAX as libc::socklen_t);
        (m.msg_iov, m.msg_iovlen) = (&raw mut v, 1);
        (m.msg_control, m.msg_controllen) = (ctl.as_mut_ptr().cast(), CTL_MAX);
        // SAFETY: `m` is live and each of its buffers is writable for the length beside it.
        let r = res(unsafe { libc::recvmsg(fd, &raw mut m, libc::MSG_DONTWAIT) } as i64);
        (r, m.msg_namelen as usize, m.msg_controllen)
    }

    fn sendmsg(&mut self, fd: i32, d: &[u8], sa: &[u8; SA_MAX], sn: usize, ctl: &[u8; CTL_MAX], cn: usize) -> i64 {
        let mut v = libc::iovec { iov_base: d.as_ptr().cast_mut().cast(), iov_len: d.len() };
        // SAFETY: as in `recvmsg`.
        let mut m: libc::msghdr = unsafe { std::mem::zeroed() };
        (m.msg_name, m.msg_namelen) = (sa.as_ptr().cast_mut().cast(), sn.min(SA_MAX) as libc::socklen_t);
        (m.msg_iov, m.msg_iovlen) = (&raw mut v, 1);
        (m.msg_control, m.msg_controllen) = (ctl.as_ptr().cast_mut().cast(), cn.min(CTL_MAX));
        // SAFETY: `m` is live and each of its buffers is readable for the length beside it; the call writes none.
        res(unsafe { libc::sendmsg(fd, &raw const m, 0) } as i64)
    }

    fn clock(&mut self) -> (i64, i64) {
        let mut t = libc::timespec { tv_sec: 0, tv_nsec: 0 };
        // SAFETY: a live timespec.
        unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &raw mut t) };
        (t.tv_sec, t.tv_nsec)
    }

    fn getrandom(&mut self, buf: &mut [u8; RAND_CHUNK]) -> i64 {
        // SAFETY: `buf` is writable for its length.
        res(unsafe { libc::getrandom(buf.as_mut_ptr().cast(), buf.len(), 0) } as i64)
    }

    fn exit(&mut self, code: i32) -> ! {
        std::process::exit(code)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use shell::sys::Rec;

    /// What the kernel holds for an option `start` set.
    #[allow(unsafe_code)]
    fn getsockopt(fd: i32, level: i32, name: i32) -> i32 {
        let (mut v, mut n) = (-1i32, 4 as libc::socklen_t);
        // SAFETY: `v` and `n` are live, and `n` is `v`'s size.
        assert_eq!(unsafe { libc::getsockopt(fd, level, name, (&raw mut v).cast(), &raw mut n) }, 0);
        v
    }

    fn started(at: &str) -> Option<i32> {
        let d = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/");
        let argv = ["--cert", &format!("{d}cert.pem"), "--key", &format!("{d}key.pem"), at].map(|s| s.as_bytes().to_vec());
        shell::host::start(&mut Rec::new(Os), &argv.to_vec()).ok().map(|x| x.1)
    }

    #[test]
    fn the_socket_has_its_options() {
        let v4 = started("127.0.0.1:0").unwrap();
        assert_eq!(getsockopt(v4, libc::IPPROTO_IP, libc::IP_MTU_DISCOVER), libc::IP_PMTUDISC_PROBE);
        assert_eq!(getsockopt(v4, libc::IPPROTO_IP, libc::IP_RECVERR), 0);
        assert_eq!(getsockopt(v4, libc::IPPROTO_IP, libc::IP_RECVTOS), 0);
        let Some(v6) = started("[::]:0") else {
            eprintln!("no IPv6 here: its half is skipped");
            return;
        };
        assert_eq!(getsockopt(v6, libc::IPPROTO_IP, libc::IP_MTU_DISCOVER), libc::IP_PMTUDISC_PROBE);
        assert_eq!(getsockopt(v6, libc::IPPROTO_IPV6, libc::IPV6_MTU_DISCOVER), libc::IPV6_PMTUDISC_PROBE);
        assert_eq!(getsockopt(v6, libc::IPPROTO_IPV6, libc::IPV6_DONTFRAG), 1);
        assert_eq!(getsockopt(v6, libc::IPPROTO_IPV6, libc::IPV6_V6ONLY), 0);
        assert_eq!(getsockopt(v6, libc::IPPROTO_IPV6, libc::IPV6_RECVERR), 0);
    }
}
