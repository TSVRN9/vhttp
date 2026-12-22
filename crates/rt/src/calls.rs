//! `shell::sys::Sys` over `rt_sys6`, call for call what `crates/os` does over libc. **For analysis only, not to be shipped**:
//! `x86::sys` has no row yet for rt_sigaction, rt_sigprocmask, signalfd4, recvmsg and sendmsg (the last two pass a `msghdr` with
//! pointers inside), so these calls are made without a proof that they keep a row, and `ctmir::sem_eff` gives them no meaning.
use crate::glue::{rt_sys6, Asm};
use alloc::vec::Vec;
use core::ptr::{null_mut, without_provenance_mut as n};
use rt::sys::Wrap;
use shell::sys::{Sys, CHUNK, CTL_MAX, RAND_CHUNK, SA_MAX};
use shell::theorem::MAX_RECV;
extern crate alloc;

pub struct Calls;

/// `struct msghdr` and its one `struct iovec`.
#[repr(C)]
struct Msg { name: *mut u8, namelen: u64, iov: *mut Iov, iovlen: u64, ctl: *mut u8, ctllen: u64, flags: u64 }

#[repr(C)]
struct Iov { base: *mut u8, len: usize }

/// The kernel's answer is a result or its error number negated.
fn call(nr: u64, a: *mut u8, b: *mut u8, c: *mut u8, d: *mut u8, e: *mut u8) -> i64 {
    // SAFETY: each caller below passes pointers to live buffers with their lengths.
    unsafe { rt_sys6(nr, a, b, c, d, e, null_mut()) as i64 }
}

fn i(x: i32) -> *mut u8 { n(x as u32 as usize) }

impl Sys for Calls {
    fn args(&mut self) -> Vec<Vec<u8>> { crate::glue::args() }

    fn open(&mut self, path: &Vec<u8>) -> i64 {
        let mut p = path.clone();
        if p.contains(&0) { return -2; }
        p.push(0);
        // AT_FDCWD, O_RDONLY | O_CLOEXEC
        call(257, i(-100), p.as_mut_ptr(), n(0x8_0000), n(0), n(0))
    }

    fn read(&mut self, fd: i32, buf: &mut [u8; CHUNK]) -> i64 { call(0, i(fd), buf.as_mut_ptr(), n(CHUNK), n(0), n(0)) }

    fn close_fd(&mut self, fd: i32) -> i64 { call(3, i(fd), n(0), n(0), n(0), n(0)) }

    fn write(&mut self, fd: i32, d: &[u8]) -> i64 { call(1, i(fd), d.as_ptr().cast_mut(), n(d.len()), n(0), n(0)) }

    fn socket(&mut self, domain: i32) -> i64 { call(41, i(domain), n(0x8_0002), n(0), n(0), n(0)) }

    fn setsockopt(&mut self, fd: i32, level: i32, name: i32, val: i32) -> i64 {
        let v = val.to_le_bytes();
        call(54, i(fd), i(level), i(name), v.as_ptr().cast_mut(), n(4))
    }

    fn bind(&mut self, fd: i32, sa: &[u8; SA_MAX], len: usize) -> i64 { call(49, i(fd), sa.as_ptr().cast_mut(), n(if len < SA_MAX { len } else { SA_MAX }), n(0), n(0)) }

    fn sigaction(&mut self, sig: u64) -> (i64, u64) {
        // the kernel's struct: handler, flags, restorer, mask
        let mut a = [0u64; 4];
        let r = call(13, n(sig as usize), null_mut(), a.as_mut_ptr().cast(), n(8), n(0));
        (r, a[0])
    }

    fn sigblock(&mut self, mask: u64) -> i64 {
        let mut m = mask;
        call(14, n(0), (&raw mut m).cast(), null_mut(), n(8), n(0))
    }

    fn signalfd(&mut self, mask: u64) -> i64 {
        let mut m = mask;
        call(289, i(-1), (&raw mut m).cast(), n(8), n(0x8_0000), n(0))
    }

    fn wait(&mut self, fd: i32, sig: i32, timeout: Option<(i64, i64)>) -> (i64, i16, i16) {
        // two struct pollfd: fd, events (POLLIN), revents
        let mut p = [[0u8; 8]; 2];
        (p[0][4], p[1][4]) = (1, 1);
        p[0][..4].copy_from_slice(&fd.to_le_bytes());
        p[1][..4].copy_from_slice(&sig.to_le_bytes());
        let mut t = [0i64; 2];
        let tp = match timeout { Some((s, ns)) => { t = [s, ns]; t.as_mut_ptr().cast() }, None => null_mut() };
        let r = call(271, p.as_mut_ptr().cast(), n(2), tp, null_mut(), n(8));
        (r, i16::from_le_bytes([p[0][6], p[0][7]]), i16::from_le_bytes([p[1][6], p[1][7]]))
    }

    fn recvmsg(&mut self, fd: i32, buf: &mut [u8; MAX_RECV], sa: &mut [u8; SA_MAX], ctl: &mut [u8; CTL_MAX]) -> (i64, usize, usize) {
        let mut v = Iov { base: buf.as_mut_ptr(), len: MAX_RECV };
        let mut m = Msg { name: sa.as_mut_ptr(), namelen: SA_MAX as u64, iov: &raw mut v, iovlen: 1, ctl: ctl.as_mut_ptr(), ctllen: CTL_MAX as u64, flags: 0 };
        // MSG_DONTWAIT
        let r = call(47, i(fd), (&raw mut m).cast(), n(0x40), n(0), n(0));
        (r, m.namelen as u32 as usize, m.ctllen as usize)
    }

    fn sendmsg(&mut self, fd: i32, d: &[u8], sa: &[u8; SA_MAX], sn: usize, ctl: &[u8; CTL_MAX], cn: usize) -> i64 {
        let mut v = Iov { base: d.as_ptr().cast_mut(), len: d.len() };
        let (sn, cn) = (if sn < SA_MAX { sn } else { SA_MAX }, if cn < CTL_MAX { cn } else { CTL_MAX });
        let mut m = Msg { name: sa.as_ptr().cast_mut(), namelen: sn as u64, iov: &raw mut v, iovlen: 1, ctl: ctl.as_ptr().cast_mut(), ctllen: cn as u64, flags: 0 };
        call(46, i(fd), (&raw mut m).cast(), n(0), n(0), n(0))
    }

    fn clock(&mut self) -> (i64, i64) {
        let mut t = [0i64; 2];
        call(228, n(1), t.as_mut_ptr().cast(), n(0), n(0), n(0));
        (t[0], t[1])
    }

    fn getrandom(&mut self, buf: &mut [u8; RAND_CHUNK]) -> i64 { call(318, buf.as_mut_ptr(), n(RAND_CHUNK), n(0), n(0), n(0)) }

    fn exit(&mut self, code: i32) -> ! { <Asm as Wrap>::exit(code as u32) }
}
