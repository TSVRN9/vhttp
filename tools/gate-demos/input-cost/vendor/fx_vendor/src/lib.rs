//! A stand-in for a third-party crate: not dumped, so `grow` has no body in the shell's dump.
pub fn grow(v: &mut Vec<u8>, x: u8) {
    v.push(x);
}

#[inline(never)]
fn noop(_: &mut Vec<u8>) {}

#[inline(never)]
fn noop2(v: &mut Vec<u8>) {
    let _ = v;
}

/// An indirect call inside third-party code: the fixture's std table allows it with a pinned body.
#[inline]
pub fn tick(v: &mut Vec<u8>, n: u8) {
    if n == 200 {
        noop(v); // called directly too, so the dump can name the fn items reified below
        noop2(v);
    }
    let f: fn(&mut Vec<u8>) = if n > 3 { noop } else { noop2 };
    f(v)
}
