// The source of fwd-*.json: the lib.rs of a scratch crate `fwdfx` (edition 2021, own [workspace]), whose one dependency is a
// path crate `out` that stands for the OS:
//   #[inline(never)] pub fn send(fd: u32, d: &[u8], to: u32) -> Result<usize, u8> { if fd == to { Ok(d.len()) } else { Err(1) } }
//   #[inline(never)] pub fn see(_: *const u32) {}
//   #[inline(never)] pub fn set(level: u32, val: u32) -> bool { level == val }
// Dumped once per case below with
//   RUSTC_BOOTSTRAP=1 RUSTC_WORKSPACE_WRAPPER=ct-driver CT_CRATES=fwdfx CT_OUT=out RUSTFLAGS='-Cpanic=abort --cfg fx="CASE"' \
//       cargo rustc --release -- -Zinline-mir=no
// `base` is an adapter as it should be; every other case is one change to it.
#![allow(unexpected_cfgs)]

pub struct A { pub fd: u32, pub other: u32 }

impl A {
    /// Sends `d` to `to`: how much of it went, 0 for a failure.
    #[cfg(not(any(fx = "result", fx = "loop", fx = "closure", fx = "dropped", fx = "extra")))]
    pub fn send(&mut self, d: &[u8], to: u32) -> usize {
        match out::send(7, d, to) {
            Ok(n) => n,
            Err(_) => 0,
        }
    }
    #[cfg(fx = "result")]
    pub fn send(&mut self, d: &[u8], to: u32) -> usize {
        match out::send(7, d, to) {
            Ok(n) => n,
            Err(_) => 1,
        }
    }
    #[cfg(fx = "loop")]
    pub fn send(&mut self, d: &[u8], to: u32) -> usize {
        loop {
            match out::send(7, d, to) {
                Ok(n) => return n,
                Err(_) => (),
            }
        }
    }
    #[cfg(fx = "closure")]
    pub fn send(&mut self, d: &[u8], to: u32) -> usize {
        out::send(7, d, to).map_or(0, |n| n)
    }
    #[cfg(fx = "dropped")]
    pub fn send(&mut self, _d: &[u8], _to: u32) -> usize { 0 }
    #[cfg(fx = "extra")]
    pub fn send(&mut self, d: &[u8], to: u32) -> usize {
        let _ = out::send(7, d, to);
        match out::send(7, d, to) {
            Ok(n) => n,
            Err(_) => 0,
        }
    }

    /// One option set: `level` and `val` have one type, so only their places tell them apart.
    pub fn opt(&self, level: u32, val: u32) -> bool {
        #[cfg(not(fx = "swapped"))]
        return out::set(level, val);
        #[cfg(fx = "swapped")]
        return out::set(val, level);
    }
}

#[cfg(fx = "unlisted")]
pub fn wipe() { out::set(0, 0); }

/// Ends or not, without a call.
#[cfg(fx = "spin")]
pub fn wipe(b: bool) { if b { loop {} } }

/// Which fn runs is the vtable's.
#[cfg(fx = "dyn")]
pub fn wipe(p: &mut dyn Wipe) { p.wipe(3) }
#[cfg(fx = "dyn")]
pub trait Wipe { fn wipe(&mut self, n: u32); }
#[cfg(fx = "dyn")]
impl Wipe for A { fn wipe(&mut self, n: u32) { out::set(n, 0); } }

/// The address of a part of what an argument points to.
#[cfg(fx = "part")]
pub fn wipe(p: &mut A) -> *mut u32 { &raw mut p.fd }

/// A change of a local under a raw address of it.
#[cfg(fx = "write")]
pub fn wipe(p: u32) { let mut x = p; let a = &raw const x; x = 2; out::see(a); }

/// Never instantiated, so no dump holds its body.
#[cfg(fx = "generic")]
pub fn wipe<P>(_: P) { out::set(0, 0); }
