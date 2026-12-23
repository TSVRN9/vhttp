//! ct-front's command line with CT-ASM's mode; every other call is `ctmir::front`'s.
//!
//! ```text
//! asm=<elf>,<manifest>,.. <dump> <out> <dump>..   CT-ASM over the executable's machine code (`asm_pipeline`): exit 0 when the
//!                                                report holds no `reject` line, 3 when it does, 1 and no report otherwise
//! ```
use crate::pipeline::asm_pipeline;
#[cfg(verus_keep_ghost)]
use crate::pipeline::asm_report_sound;
use ctmir::fmain::Front;
use ctmir::front::{add_rest, cut_at, failed, report, Outcome};
#[cfg(verus_keep_ghost)]
use ctmir::front::{after, cut, rest_files, wrote};
use ctmir::policy::{split_exec, starts_pub, sub};
#[cfg(verus_keep_ghost)]
use ctmir::policy::{split, starts};
#[cfg(verus_keep_ghost)]
use ctmir::rel::views;
use vstd::prelude::*;

verus! {

pub open spec fn is_asm(args: Seq<Seq<u8>>) -> bool { args.len() >= 3 && starts(args[0], b"asm="@) }

/// The executable, then the manifests.
pub open spec fn asm_names(args: Seq<Seq<u8>>) -> Seq<Seq<u8>> { split(after(args[0], 4), 44u8) }

/// A report of `asm_pipeline` over executable `elf`, dumps `ds` and manifests `ms`.
pub open spec fn asm_reported(elf: Seq<u8>, ds: Seq<Seq<u8>>, ms: Seq<Seq<u8>>, r: Seq<u8>) -> bool {
    exists|d: Seq<Vec<u8>>, m: Seq<Vec<u8>>| views(d) == ds && views(m) == ms && #[trigger] asm_report_sound(elf, d, m, r)
}

/// No line of `r` is a reject.
pub open spec fn no_reject(r: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < split(r, 10u8).len() ==> !starts(#[trigger] split(r, 10u8)[k], b"reject "@)
}

/// **What an `asm=` call's outcome means**, `fs` the bytes of the files read. The code is 0, 1 or 3. Code 1: no report is
/// written. Otherwise the out-file holds one report, sound for the files read, and the code is 0 exactly when it rejects no root.
pub open spec fn asm_ok(args: Seq<Seq<u8>>, fs: Seq<Seq<u8>>, o: Outcome) -> bool {
    let k = asm_names(args).len() as int;
    &&& o.code == 0 || o.code == 1 || o.code == 3
    &&& o.code == 1 ==> o.writes@.len() == 0
    &&& o.code != 1 ==> {
        &&& fs.len() == (asm_names(args) + rest_files(args)).len()
        &&& exists|r: Seq<u8>| #[trigger] wrote(args, o, r) && asm_reported(fs[0], cut(fs, k, fs.len() as int), cut(fs, 1, k), r)
            && (o.code == 0 <==> no_reject(r))
    }
}

fn is_asm_x(args: &Vec<Vec<u8>>) -> (r: bool)
    ensures r == is_asm(views(args@)),
{
    if args.len() < 3 { return false; }
    proof { assert(views(args@)[0] == args@[0]@); }
    starts_pub(&args[0], b"asm=")
}

fn asm_names_x(args: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
    requires is_asm(views(args@)),
    ensures views(r@) == asm_names(views(args@)),
{
    proof { assert(views(args@)[0] == args@[0]@); }
    let l = sub(args[0].as_slice(), 4, args[0].len());
    split_exec(l.as_slice(), 44u8)
}

fn no_reject_x(r: &Vec<u8>) -> (b: bool)
    ensures b == no_reject(r@),
{
    let ls = split_exec(r.as_slice(), 10u8);
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), views(ls@) == split(r@, 10u8),
            forall|q: int| 0 <= q < k ==> !starts(#[trigger] views(ls@)[q], b"reject "@),
        decreases ls.len() - k,
    {
        proof { assert(views(ls@)[k as int] == ls@[k as int]@); }
        if starts_pub(&ls[k], b"reject ") { return false; }
        k += 1;
    }
    true
}

/// `asm=`: `fs` is `executable, manifests.., dumps..`.
fn run_asm(args: &Vec<Vec<u8>>, fs: Vec<Vec<u8>>) -> (o: Outcome)
    requires is_asm(views(args@)),
    ensures asm_ok(views(args@), views(fs@), o),
{
    let ghost a = views(args@);
    let ghost f = views(fs@);
    let names = asm_names_x(args);
    let k = names.len();
    proof { assert(views(names@).len() == names@.len()); assert(rest_files(a).len() == args@.len() - 2); }
    if k < 1 { return failed(b"asm= needs an executable"); }
    if fs.len() < k || fs.len() - k != args.len() - 2 { return failed(b"not every file was read"); }
    let (t, ds) = cut_at(fs, k);
    let (elf, ms) = cut_at(t, 1);
    proof {
        assert(elf@[0]@ == views(elf@)[0]);
        assert(elf@[0]@ == f[0]);
        assert(views(ms@) =~= cut(f, 1, k as int));
        assert(views(ds@) =~= cut(f, k as int, f.len() as int));
    }
    match asm_pipeline(elf[0].as_slice(), &ds, &ms) {
        Ok(r) => {
            let ghost rv = r@;
            let code = if no_reject_x(&r) { 0 } else { 3 };
            proof { assert(asm_report_sound(f[0], ds@, ms@, rv)); }
            let o = report(args, r, code);
            proof { assert(wrote(a, o, rv)); }
            o
        },
        Err(e) => failed(e.as_slice()),
    }
}

/// **ct-front's command line.**
pub struct Asm;

impl Front for Asm {
    open spec fn reads_spec(args: Seq<Seq<u8>>) -> Seq<Seq<u8>> {
        if is_asm(args) { asm_names(args) + rest_files(args) } else { ctmir::front::reads_spec(args) }
    }

    open spec fn run_ok(args: Seq<Seq<u8>>, fs: Seq<Seq<u8>>, o: Outcome) -> bool {
        if is_asm(args) { asm_ok(args, fs, o) } else { ctmir::front::run_ok(args, fs, o) }
    }

    fn reads(args: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>) {
        if !is_asm_x(args) { return ctmir::front::reads(args); }
        let mut out = asm_names_x(args);
        add_rest(args, &mut out);
        out
    }

    fn run(args: &Vec<Vec<u8>>, fs: Vec<Vec<u8>>) -> (o: Outcome) {
        if is_asm_x(args) { run_asm(args, fs) } else { ctmir::front::run(args, fs) }
    }
}

} // verus!
