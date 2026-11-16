//! A stand-in for a third-party crate: not dumped, so `grow` has no body in the shell's dump.
pub fn grow(v: &mut Vec<u8>, x: u8) {
    v.push(x);
}
