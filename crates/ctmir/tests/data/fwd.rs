// The source of fwd-*.json: the lib.rs of a scratch crate `fwdfx` (edition 2021, own [workspace]), whose one dependency is a
// path crate `out` that stands for the OS:
//   #[inline(never)] pub fn send(fd: u32, d: &[u8], to: u32) -> Result<usize, u8> { if fd == to { Ok(d.len()) } else { Err(1) } }
//   #[inline(never)] pub fn set(level: u32, val: u32) -> bool { level == val }
// Dumped once per case below with
//   RUSTC_BOOTSTRAP=1 RUSTC_WORKSPACE_WRAPPER=ct-driver CT_CRATES=fwdfx CT_OUT=out RUSTFLAGS='-Cpanic=abort --cfg fx="CASE"' \
//       cargo rustc --release -- -Zinline-mir=no
// `base` is an adapter as it should be; every other case is one change to it.
#![allow(unexpected_cfgs)]

pub struct A { pub fd: u32, pub other: u32 }

impl A {
    /// Sends `d` to `to`; whether all of it went.
    #[cfg(not(any(fx = "result", fx = "loop", fx = "closure", fx = "dropped", fx = "extra")))]
    pub fn send(&mut self, d: &[u8], to: u32) -> bool {
        match out::send(7, d, to) {
            Ok(n) => n == d.len(),
            Err(_) => false,
        }
    }
    #[cfg(fx = "result")]
    pub fn send(&mut self, d: &[u8], to: u32) -> bool {
        match out::send(7, d, to) {
            Ok(n) => n == d.len(),
            Err(_) => true,
        }
    }
    #[cfg(fx = "loop")]
    pub fn send(&mut self, d: &[u8], to: u32) -> bool {
        loop {
            match out::send(7, d, to) {
                Ok(n) => return n == d.len(),
                Err(_) => (),
            }
        }
    }
    #[cfg(fx = "closure")]
    pub fn send(&mut self, d: &[u8], to: u32) -> bool {
        out::send(7, d, to).map_or(false, |n| n == d.len())
    }
    #[cfg(fx = "dropped")]
    pub fn send(&mut self, _d: &[u8], _to: u32) -> bool { false }
    #[cfg(fx = "extra")]
    pub fn send(&mut self, d: &[u8], to: u32) -> bool {
        let _ = out::send(7, d, to);
        match out::send(7, d, to) {
            Ok(n) => n == d.len(),
            Err(_) => false,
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

/// Never instantiated, so no dump holds its body.
#[cfg(fx = "generic")]
pub fn wipe<P>(_: P) { out::set(0, 0); }
