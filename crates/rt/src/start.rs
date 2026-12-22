//! The program, from the state `_start` (start.s) leaves. The arguments are read from /proc/self/cmdline, so no pointer the kernel left on the stack has
//! to be believed.
use crate::alloc::init;
use crate::sys::{die, log, read_file, Kern, Wrap};
use liballoc::vec::Vec;
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;
#[cfg(all(feature = "model", verus_keep_ghost))]
use x86::rt_call::*;

verus! {

/// The strings of `b`, each ended by a NUL, but for the first `skip`.
pub open spec fn strings(b: Seq<u8>, at: int, skip: nat) -> Seq<Seq<u8>>
    decreases b.len() - at when 0 <= at <= b.len()
{
    let e = nul(b, at);
    if e >= b.len() || e < at { seq![] }
    else if skip > 0 { strings(b, e + 1, (skip - 1) as nat) }
    else { seq![b.subrange(at, e)] + strings(b, e + 1, 0) }
}

/// The first NUL from `at` on, or the length.
pub open spec fn nul(b: Seq<u8>, at: int) -> int
    decreases b.len() - at when 0 <= at <= b.len()
{
    if at >= b.len() || b[at] == 0 { at } else { nul(b, at + 1) }
}

pub open spec fn views(v: Seq<Vec<u8>>) -> Seq<Seq<u8>> { v.map_values(|x: Vec<u8>| x@) }

pub fn split(b: &[u8]) -> (r: Vec<Vec<u8>>)
    ensures views(r@) == strings(b@, 0, 1),
{
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut first = true;
    let mut at = 0;
    let mut i = 0;
    assert(views(out@) =~= seq![]);
    while i < b.len()
        invariant
            at <= i <= b@.len(), nul(b@, at as int) == nul(b@, i as int),
            views(out@) + strings(b@, at as int, if first { 1 } else { 0 }) == strings(b@, 0, 1),
        decreases b@.len() - i,
    {
        if b[i] == 0 {
            if first { first = false; } else {
                let ghost o = out@;
                let ghost s = b@.subrange(at as int, i as int);
                out.push(vstd::slice::slice_to_vec(vstd::slice::slice_subrange(b, at, i)));
                proof {
                    assert(views(out@) =~= views(o).push(s));
                    assert(views(o) + (seq![s] + strings(b@, i + 1, 0)) =~= views(o).push(s) + strings(b@, i + 1, 0));
                }
            }
            at = i + 1;
        }
        i += 1;
    }
    assert(views(out@) + seq![] =~= views(out@));
    out
}

/// The arguments after the program's name.
pub fn args<W: Wrap>(Tracked(k): Tracked<&mut Kern<W>>) -> (r: Vec<Vec<u8>>)
    ensures final(k)@.own == old(k)@.own,
{
    match read_file::<W>(b"/proc/self/cmdline", Tracked(k)) {
        Some(c) => split(c.as_slice()),
        None => die::<W>(b"cannot read the arguments from /proc/self/cmdline", 0, 1),
    }
}

/// The set-up before the program. `recs` are the allocator's records and `mode` is 1 when the constant-time mode reads as on (docs/x86/design.md
/// D9). Its requires is what `x86::rt_boot::booted` proves of the state `_start` calls it in: the records are 4096 aligned, writable
/// bytes that nothing else uses, and mapped.
pub fn begin<W: Wrap>(recs: *mut [u64; 512], mode: u64, Tracked(own): Tracked<PointsTo<[u64; 512]>>, Tracked(k): Tracked<Kern<W>>)
    requires own.ptr() == recs, owns(k@.own, recs@.addr as int, 4096),
{
    let tracked mut own = own;
    let tracked mut k = k;
    init::<W>(recs, Tracked(&mut own), Tracked(&mut k));
    // design D9: read back, not assumed
    if mode == 1 {
        log::<W>(b"constant-time mode DOITM: on at start-up, read back with RDDOITM\n", Tracked(&mut k));
    } else {
        log::<W>(b"constant-time mode DOITM: not confirmed, P-CPU's condition covers it\n", Tracked(&mut k));
    }
}

} // verus!
