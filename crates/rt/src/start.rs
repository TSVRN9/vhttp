//! The program, from the state `_start` (start.s) leaves. The arguments are read from /proc/self/cmdline, so no pointer the kernel left on the stack has
//! to be believed.
use crate::alloc::init;
#[cfg(verus_keep_ghost)]
use crate::io::allowed_stop_err;
use crate::io::{OsIo, Stop};
use crate::sys::{die, log, read_file, Kern, Wrap};
use liballoc::vec::Vec;
use shell::server::{Server, ServerConfig};
use shell::units::Units;
use shell::units_g::qsg_needs::ShippedUnits;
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

/// The operator's inputs: every argument after the program's name, and for each the contents of the regular file it names (empty when it
/// names none). The verified loader decides what they mean (fills SH-6..8).
fn inputs<W: Wrap>(Tracked(k): Tracked<&mut Kern<W>>) -> (r: Result<(Vec<Vec<u8>>, Vec<Vec<u8>>), Stop>)
    ensures r matches Ok((a, f)) ==> a@.len() == f@.len(), r matches Err(e) ==> allowed_stop_err(e), final(k)@.own == old(k)@.own,
{
    let args = match read_file::<W>(b"/proc/self/cmdline", Tracked(k)) {
        Some(c) => split(c.as_slice()),
        None => return Err(Stop { what: b"cannot read the arguments from /proc/self/cmdline", errno: 0 }),
    };
    let mut files: Vec<Vec<u8>> = Vec::new();
    let mut i = 0;
    while i < args.len()
        invariant i <= args@.len(), files@.len() == i, k@.own == old(k)@.own,
        decreases args@.len() - i,
    {
        files.push(match read_file::<W>(args[i].as_slice(), Tracked(k)) { Some(f) => f, None => Vec::new() });
        i += 1;
    }
    Ok((args, files))
}

/// Binds the socket with the DF request, and boots the verified server with units `U`: `os::start` without std.
fn start<'a, U: Units<'a>, W: Wrap>(cfg: &'a mut Option<ServerConfig>, Tracked(k): Tracked<Kern<W>>) -> (r: Result<(Server<'a, U>, OsIo<W>), Stop>)
    ensures r matches Err(e) ==> allowed_stop_err(e),
{
    let tracked mut k = k;
    let (args, files) = match inputs::<W>(Tracked(&mut k)) { Ok(x) => x, Err(e) => return Err(e) };
    let addr = match loader::load::listen(args.as_slice()).0 {
        Some(a) => a,
        None => return Err(Stop { what: b"usage: --cert FILE --key FILE [ADDRESS]", errno: 0 }),
    };
    let (mut io, df) = match OsIo::open(&addr, Tracked(k)) { Ok(x) => x, Err(e) => return Err(e) };
    match Server::<U>::boot(args.as_slice(), files.as_slice(), df, &mut io, cfg) {
        Some(s) => Ok((s, io)),
        None => Err(Stop { what: b"configuration refused", errno: 0 }),
    }
}

/// The program. `recs` are the allocator's records and `mode` is 1 when the constant-time mode reads as on (docs/x86/design.md
/// D9). Its requires is what `x86::rt_boot::booted` proves of the state `_start` calls it in: the records are 4096 aligned, writable
/// bytes that nothing else uses, and mapped.
pub fn main<W: Wrap>(recs: *mut [u64; 512], mode: u64, Tracked(own): Tracked<PointsTo<[u64; 512]>>, Tracked(k): Tracked<Kern<W>>) -> !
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
    let mut cfg = None;
    match start::<ShippedUnits<'_>, W>(&mut cfg, Tracked(k)) {
        Ok((s, mut io)) => {
            shell::run(s, &mut io);
            W::exit(0)
        },
        Err(e) => die::<W>(e.what, e.errno, 1),
    }
}

} // verus!
