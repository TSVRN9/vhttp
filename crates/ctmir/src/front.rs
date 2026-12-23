//! ct-front's command line: which files a call reads (`reads`), and what it does with their bytes (`run`): the exit code,
//! the files it writes and the text it prints. `tools/ct-front`'s `main` only reads, writes, prints and exits as these say.
//!
//! ```text
//! check | cost | costrel <dump> <out> <manifest>..      one report (`pipeline`): exit 0, or 1 and no report
//! selftest=<vectors> <dump> <out> <manifest>..          the same over a vectors file
//! e9=<manifest> <dump> <out> <dump>..                   E9 over one run's dumps: exit 0 if it holds, 3 if the report holds a failure
//! taint=<taint file>,<manifest>,.. <dump> <out> <dump>..  the secret-reach check: exit codes as e9's
//! ctl <dump> <out> <rows>                               the cost of the whole program (`cost_ctl`): exit 0 if the bound holds, else 3
//! fwd=<reviewed file> <dump> <out> <dump>..             what the adapters' bodies do (`fwd`): exit 0 if the report is the reviewed file, 3 if not
//! cover=<reviewed file> <dump> <out> <manifest>..       what of the binary is outside the model (`cover`): exit codes as `fwd`'s
//! claim <repo root> <CT_OUT>                            the shipped build's CT, cost, E9 and secret-reach claims (`ctmir::claim`)
//! ```
use crate::cost_ctl::ctl_pipeline;
#[cfg(verus_keep_ghost)]
use crate::cost_ctl::ctl_claim;
#[cfg(verus_keep_ghost)]
use crate::cover::cover_ok;
use crate::cover::cover_pipeline;
use crate::e9_run::e9_pipeline;
#[cfg(verus_keep_ghost)]
use crate::e9::e9_report_sound;
#[cfg(verus_keep_ghost)]
use crate::fwd::forwards;
use crate::fwd_run::fwd_pipeline;
use crate::json::bytes_eq;
use crate::pipeline::{cat, pipeline, Mode};
#[cfg(verus_keep_ghost)]
use crate::pipeline::report_sound;
use crate::policy::{split_exec, starts_pub, sub};
#[cfg(verus_keep_ghost)]
use crate::policy::{split, starts};
#[cfg(verus_keep_ghost)]
use crate::rel::views;
#[cfg(verus_keep_ghost)]
use crate::taint::taint_sound;
use crate::taint_vd::taint_pipeline;
use crate::text::copy;
use vstd::prelude::*;

verus! {

/// What a call does.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Cmd { Check, Cost, CostRel, Selftest, E9, Taint, Fwd, Cover, Claim, Ctl, Usage }

/// The command `args` (without the program's name) names.
pub open spec fn cmd_of(args: Seq<Seq<u8>>) -> Cmd {
    if args.len() < 3 { Cmd::Usage }
    else if starts(args[0], b"e9="@) { Cmd::E9 }
    else if starts(args[0], b"taint="@) { Cmd::Taint }
    else if starts(args[0], b"fwd="@) { Cmd::Fwd }
    else if starts(args[0], b"cover="@) { Cmd::Cover }
    else if args.len() == 3 { if args[0] == b"claim"@ { Cmd::Claim } else { Cmd::Usage } }
    else if args[0] == b"check"@ { Cmd::Check }
    else if args[0] == b"cost"@ { Cmd::Cost }
    else if args[0] == b"costrel"@ { Cmd::CostRel }
    else if args[0] == b"ctl"@ { if args.len() == 4 { Cmd::Ctl } else { Cmd::Usage } }
    else if starts(args[0], b"selftest="@) { Cmd::Selftest }
    else { Cmd::Usage }
}

pub open spec fn after(a: Seq<u8>, n: int) -> Seq<u8> { a.subrange(n, a.len() as int) }

/// The dump of `args[1]`, then the files after the out-file.
pub open spec fn rest_files(args: Seq<Seq<u8>>) -> Seq<Seq<u8>> { seq![args[1]] + args.subrange(3, args.len() as int) }

/// The files a call reads, in order.
pub open spec fn reads_spec(args: Seq<Seq<u8>>) -> Seq<Seq<u8>> {
    match cmd_of(args) {
        Cmd::Check | Cmd::Cost | Cmd::CostRel | Cmd::Ctl => rest_files(args),
        Cmd::Selftest => seq![after(args[0], 9)] + rest_files(args),
        Cmd::E9 => seq![after(args[0], 3)] + rest_files(args),
        Cmd::Taint => split(after(args[0], 6), 44u8) + rest_files(args),
        Cmd::Fwd => seq![after(args[0], 4)] + rest_files(args),
        Cmd::Cover => seq![after(args[0], 6)] + rest_files(args),
        Cmd::Claim => crate::claim::reads_spec(args[1], args[2]),
        Cmd::Usage => seq![],
    }
}

/// What `main` does after reading: writes `writes` (path, bytes), prints `out` and `err`, exits with `code`.
pub struct Outcome {
    pub code: u8,
    pub writes: Vec<(Vec<u8>, Vec<u8>)>,
    pub out: Vec<u8>,
    pub err: Vec<u8>,
}

/// One report `r` was written to the out-file and nothing else.
pub open spec fn wrote(args: Seq<Seq<u8>>, o: Outcome, r: Seq<u8>) -> bool {
    o.writes@.len() == 1 && o.writes@[0].0@ == args[2] && o.writes@[0].1@ == r
}

/// `fs[a..b]`.
pub open spec fn cut(fs: Seq<Seq<u8>>, a: int, b: int) -> Seq<Seq<u8>> { fs.subrange(a, b) }

/// A report of `pipeline` over dump `d` and manifests `ms`.
pub open spec fn reported(d: Seq<u8>, ms: Seq<Seq<u8>>, r: Seq<u8>) -> bool {
    exists|v: Seq<Vec<u8>>, mode: Mode| views(v) == ms && #[trigger] report_sound(d, v, mode, r)
}

/// The number of files `taint=`'s list names.
pub open spec fn listed(args: Seq<Seq<u8>>) -> int { split(after(args[0], 6), 44u8).len() as int }

/// **What a call's outcome means**, `fs` the bytes of `reads_spec(args)` in order. The code is 0, 1 or 3. Code 1: no
/// report is written (the `claim` call writes the reports it had, for the reader). Code 0 or 3: the out-file holds one
/// report, sound for the files read; 0 for `e9=` and `taint=` only when the report holds no failure, for `fwd=` and `cover=`
/// only when it is the reviewed file, for `ctl` only when `ctl_claim` holds of the dump and the rows; 3 only for those five. Code 0 for `claim`: every claim of `claim_ok` holds, and the reports
/// written are the ones it speaks of.
pub open spec fn run_ok(args: Seq<Seq<u8>>, fs: Seq<Seq<u8>>, o: Outcome) -> bool {
    &&& o.code == 0 || o.code == 1 || o.code == 3
    &&& o.code != 1 ==> fs.len() == reads_spec(args).len()
    &&& o.code == 1 && cmd_of(args) != Cmd::Claim ==> o.writes@.len() == 0
    &&& o.code == 3 ==> cmd_of(args) == Cmd::E9 || cmd_of(args) == Cmd::Taint || cmd_of(args) == Cmd::Fwd || cmd_of(args) == Cmd::Cover || cmd_of(args) == Cmd::Ctl
    &&& o.code != 1 ==> mode_ok(cmd_of(args), args, fs, o)
}

/// What a code other than 1 says in mode `c`.
pub open spec fn mode_ok(c: Cmd, args: Seq<Seq<u8>>, fs: Seq<Seq<u8>>, o: Outcome) -> bool {
    let n = fs.len() as int;
    match c {
        Cmd::Check | Cmd::Cost | Cmd::CostRel => exists|r: Seq<u8>| #[trigger] wrote(args, o, r) && reported(fs[0], cut(fs, 1, n), r),
        Cmd::Selftest => exists|r: Seq<u8>| #[trigger] wrote(args, o, r) && reported(fs[1], cut(fs, 2, n), r),
        Cmd::E9 => exists|r: Seq<u8>| #[trigger] wrote(args, o, r) && e9_report_sound(cut(fs, 1, n), fs[0], r, o.code == 0),
        Cmd::Taint => (exists|r: Seq<u8>| #[trigger] wrote(args, o, r))
            && taint_sound(cut(fs, listed(args), n), fs[0], cut(fs, 1, listed(args)), o.code == 0),
        Cmd::Ctl => (exists|r: Seq<u8>| #[trigger] wrote(args, o, r)) && (o.code == 0 ==> ctl_claim(fs[0], fs[1])),
        Cmd::Fwd => exists|r: Seq<u8>| #[trigger] wrote(args, o, r) && forwards(cut(fs, 1, n), fs[0], r, o.code == 0),
        Cmd::Cover => exists|r: Seq<u8>| #[trigger] wrote(args, o, r) && cover_ok(fs[1], cut(fs, 2, n), fs[0], r, o.code == 0),
        Cmd::Claim => crate::claim::claimed(args[2], fs, o.writes@),
        Cmd::Usage => false,
    }
}

fn cmd(args: &Vec<Vec<u8>>) -> (r: Cmd)
    ensures r == cmd_of(views(args@)),
{
    let n = args.len();
    if n < 3 { return Cmd::Usage; }
    let a = &args[0];
    proof { assert(views(args@)[0] == a@); }
    if starts_pub(a, b"e9=") { Cmd::E9 }
    else if starts_pub(a, b"taint=") { Cmd::Taint }
    else if starts_pub(a, b"fwd=") { Cmd::Fwd }
    else if starts_pub(a, b"cover=") { Cmd::Cover }
    else if n == 3 { if bytes_eq(a.as_slice(), b"claim") { Cmd::Claim } else { Cmd::Usage } }
    else if bytes_eq(a.as_slice(), b"check") { Cmd::Check }
    else if bytes_eq(a.as_slice(), b"cost") { Cmd::Cost }
    else if bytes_eq(a.as_slice(), b"costrel") { Cmd::CostRel }
    else if bytes_eq(a.as_slice(), b"ctl") { if n == 4 { Cmd::Ctl } else { Cmd::Usage } }
    else if starts_pub(a, b"selftest=") { Cmd::Selftest }
    else { Cmd::Usage }
}

/// Appends `rest_files(args)` to `out`.
fn add_rest(args: &Vec<Vec<u8>>, out: &mut Vec<Vec<u8>>)
    requires args@.len() >= 3,
    ensures views(final(out)@) == views(old(out)@) + rest_files(views(args@)),
{
    let ghost a = views(args@);
    let ghost o = views(out@);
    out.push(copy(&args[1]));
    proof { assert(views(out@) =~= o + seq![a[1]]); }
    let mut k: usize = 3;
    while k < args.len()
        invariant 3 <= k <= args@.len(), a == views(args@), views(out@) == o + (seq![a[1]] + a.subrange(3, k as int)),
        decreases args.len() - k,
    {
        let ghost v = views(out@);
        out.push(copy(&args[k]));
        k += 1;
        proof {
            assert(views(out@) =~= v.push(a[k - 1]));
            assert(a.subrange(3, k as int) =~= a.subrange(3, k - 1).push(a[k - 1]));
        }
        proof { assert(views(out@) =~= o + (seq![a[1]] + a.subrange(3, k as int))); }
    }
}

/// The files a call reads, in order (none when the call is malformed).
pub fn reads(args: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
    ensures views(r@) == reads_spec(views(args@)),
{
    let ghost a = views(args@);
    let c = cmd(args);
    let mut out: Vec<Vec<u8>> = Vec::new();
    if args.len() < 3 { proof { assert(views(out@) =~= seq![]); } return out; }
    let w = &args[0];
    proof { assert(a[0] == w@); }
    match c {
        Cmd::Check | Cmd::Cost | Cmd::CostRel | Cmd::Ctl => {
            add_rest(args, &mut out);
            proof { assert(views(out@) =~= rest_files(a)); }
        },
        Cmd::Selftest => {
            out.push(sub(w.as_slice(), 9, w.len()));
            proof { assert(views(out@) =~= seq![after(a[0], 9)]); }
            add_rest(args, &mut out);
        },
        Cmd::E9 => {
            out.push(sub(w.as_slice(), 3, w.len()));
            proof { assert(views(out@) =~= seq![after(a[0], 3)]); }
            add_rest(args, &mut out);
        },
        Cmd::Taint => {
            let l = sub(w.as_slice(), 6, w.len());
            out = split_exec(l.as_slice(), 44u8);
            add_rest(args, &mut out);
        },
        Cmd::Fwd => {
            out.push(sub(w.as_slice(), 4, w.len()));
            proof { assert(views(out@) =~= seq![after(a[0], 4)]); }
            add_rest(args, &mut out);
        },
        Cmd::Cover => {
            out.push(sub(w.as_slice(), 6, w.len()));
            proof { assert(views(out@) =~= seq![after(a[0], 6)]); }
            add_rest(args, &mut out);
        },
        Cmd::Claim => { out = crate::claim::reads(&args[1], &args[2]); },
        Cmd::Usage => { proof { assert(views(out@) =~= seq![]); } },
    }
    out
}

fn failed(e: &[u8]) -> (o: Outcome)
    ensures o.code == 1, o.writes@.len() == 0,
{
    let mut t = cat(b"ct-front: ", e);
    t.push(10u8);
    Outcome { code: 1, writes: Vec::new(), out: Vec::new(), err: t }
}

fn report(args: &Vec<Vec<u8>>, r: Vec<u8>, code: u8) -> (o: Outcome)
    requires args@.len() >= 3,
    ensures o.code == code, wrote(views(args@), o, r@),
{
    let mut writes: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    writes.push((copy(&args[2]), r));
    Outcome { code, writes, out: Vec::new(), err: Vec::new() }
}

/// `v` cut at `n`: the first `n`, the rest.
fn cut_at(v: Vec<Vec<u8>>, n: usize) -> (r: (Vec<Vec<u8>>, Vec<Vec<u8>>))
    requires n <= v@.len(),
    ensures views(r.0@) == views(v@).subrange(0, n as int), views(r.1@) == views(v@).subrange(n as int, v@.len() as int),
        r.0@.len() == n, r.1@.len() == v@.len() - n,
{
    let mut a = v;
    let b = a.split_off(n);
    proof {
        assert(views(a@) =~= views(v@).subrange(0, n as int));
        assert(views(b@) =~= views(v@).subrange(n as int, v@.len() as int));
    }
    (a, b)
}

/// The report modes: `fs` is `[vectors,] dump, manifests..`.
fn run_pipe(args: &Vec<Vec<u8>>, fs: Vec<Vec<u8>>, c: Cmd) -> (o: Outcome)
    requires c == cmd_of(views(args@)), c is Check || c is Cost || c is CostRel || c is Selftest,
        fs@.len() == reads_spec(views(args@)).len(),
    ensures run_ok(views(args@), views(fs@), o),
{
    let ghost f = views(fs@);
    let ghost n = f.len() as int;
    let (mode, fs) = match c {
        Cmd::Cost => (Mode::Cost, fs),
        Cmd::CostRel => (Mode::CostRel, fs),
        Cmd::Selftest => {
            let (v, r) = cut_at(fs, 1);
            (Mode::Selftest(copy(&v[0])), r)
        },
        _ => (Mode::Check, fs),
    };
    let ghost s: int = if c is Selftest { 1 } else { 0 };
    proof { assert(views(fs@) =~= f.subrange(s, n)); }
    let (d, ms) = cut_at(fs, 1);
    proof {
        assert(d@[0]@ == views(d@)[0]);
        assert(d@[0]@ == f[s]);
        assert(views(ms@) =~= cut(f, s + 1, n));
    }
    match pipeline(d[0].as_slice(), &ms, &mode) {
        Ok(r) => {
            let ghost rv = r@;
            proof { assert(report_sound(f[s], ms@, mode, rv)); assert(reported(f[s], cut(f, s + 1, n), rv)); }
            let o = report(args, r, 0);
            proof { assert(wrote(views(args@), o, rv)); }
            o
        },
        Err(e) => failed(e.as_slice()),
    }
}

/// `e9=`: `fs` is `manifest, dumps..`.
fn run_e9(args: &Vec<Vec<u8>>, fs: Vec<Vec<u8>>) -> (o: Outcome)
    requires cmd_of(views(args@)) == Cmd::E9, fs@.len() == reads_spec(views(args@)).len(),
    ensures run_ok(views(args@), views(fs@), o),
{
    let ghost f = views(fs@);
    let (man, ds) = cut_at(fs, 1);
    proof { assert(man@[0]@ == views(man@)[0]); assert(man@[0]@ == f[0]); }
    match e9_pipeline(&ds, man[0].as_slice()) {
        Ok((r, all)) => {
            let ghost rv = r@;
            let o = report(args, r, if all { 0 } else { 3 });
            proof { assert(wrote(views(args@), o, rv)); }
            o
        },
        Err(e) => failed(e.as_slice()),
    }
}

/// `ctl`: `fs` is `dump, rows`.
fn run_ctl(args: &Vec<Vec<u8>>, fs: Vec<Vec<u8>>) -> (o: Outcome)
    requires cmd_of(views(args@)) == Cmd::Ctl, fs@.len() == reads_spec(views(args@)).len(),
    ensures run_ok(views(args@), views(fs@), o),
{
    let ghost f = views(fs@);
    if fs.len() < 2 { return failed(b"ctl needs a dump and a rows file"); }
    proof { assert(f[0] == fs@[0]@ && f[1] == fs@[1]@); }
    match ctl_pipeline(fs[0].as_slice(), fs[1].as_slice()) {
        Ok((r, ok)) => {
            let ghost rv = r@;
            let o = report(args, r, if ok { 0 } else { 3 });
            proof { assert(wrote(views(args@), o, rv)); }
            o
        },
        Err(e) => failed(e.as_slice()),
    }
}

/// `cover=`: `fs` is `reviewed file, dump, manifests..`.
fn run_cover(args: &Vec<Vec<u8>>, fs: Vec<Vec<u8>>) -> (o: Outcome)
    requires cmd_of(views(args@)) == Cmd::Cover, fs@.len() == reads_spec(views(args@)).len(),
    ensures run_ok(views(args@), views(fs@), o),
{
    let ghost f = views(fs@);
    let (pin, r) = cut_at(fs, 1);
    let (d, ms) = cut_at(r, 1);
    proof {
        assert(pin@[0]@ == views(pin@)[0]);
        assert(pin@[0]@ == f[0]);
        assert(d@[0]@ == views(d@)[0]);
        assert(d@[0]@ == f[1]);
        assert(views(ms@) =~= cut(f, 2, f.len() as int));
    }
    match cover_pipeline(d[0].as_slice(), &ms, pin[0].as_slice()) {
        Ok((r, ok)) => {
            let ghost rv = r@;
            let o = report(args, r, if ok { 0 } else { 3 });
            proof { assert(wrote(views(args@), o, rv)); }
            o
        },
        Err(e) => failed(e.as_slice()),
    }
}

/// `fwd=`: `fs` is `reviewed file, dumps..`.
fn run_fwd(args: &Vec<Vec<u8>>, fs: Vec<Vec<u8>>) -> (o: Outcome)
    requires cmd_of(views(args@)) == Cmd::Fwd, fs@.len() == reads_spec(views(args@)).len(),
    ensures run_ok(views(args@), views(fs@), o),
{
    let ghost f = views(fs@);
    let (pin, ds) = cut_at(fs, 1);
    proof { assert(pin@[0]@ == views(pin@)[0]); assert(pin@[0]@ == f[0]); }
    match fwd_pipeline(&ds, pin[0].as_slice()) {
        Ok((r, ok)) => {
            let ghost rv = r@;
            let o = report(args, r, if ok { 0 } else { 3 });
            proof { assert(wrote(views(args@), o, rv)); }
            o
        },
        Err(e) => failed(e.as_slice()),
    }
}

/// `taint=`: `fs` is `taint file, manifests.., dumps..`.
fn run_taint(args: &Vec<Vec<u8>>, fs: Vec<Vec<u8>>) -> (o: Outcome)
    requires cmd_of(views(args@)) == Cmd::Taint, fs@.len() == reads_spec(views(args@)).len(),
    ensures run_ok(views(args@), views(fs@), o),
{
    let ghost a = views(args@);
    let ghost f = views(fs@);
    let l = sub(args[0].as_slice(), 6, args[0].len());
    let names = split_exec(l.as_slice(), 44u8);
    let k = names.len();
    proof { assert(a[0] == args@[0]@); assert(views(names@).len() == names@.len()); }
    if k < 1 { return failed(b"taint= needs a taint file"); }
    let (t, ds) = cut_at(fs, k);
    let (tf, ms) = cut_at(t, 1);
    proof {
        assert(tf@[0]@ == views(tf@)[0]);
        assert(tf@[0]@ == f[0]);
        assert(views(ms@) =~= cut(f, 1, k as int));
    }
    match taint_pipeline(&ds, tf[0].as_slice(), &ms) {
        Ok((r, ok)) => {
            let ghost rv = r@;
            let o = report(args, r, if ok { 0 } else { 3 });
            proof { assert(wrote(a, o, rv)); }
            o
        },
        Err(e) => failed(e.as_slice()),
    }
}

proof fn lemma_claim_mode(a: Seq<Seq<u8>>, f: Seq<Seq<u8>>, o: Outcome)
    requires crate::claim::claimed(a[2], f, o.writes@),
    ensures mode_ok(Cmd::Claim, a, f, o),
{
    hide(crate::claim::claimed);
}

/// `run_ok` of the `claim` mode.
proof fn lemma_claim_ok(a: Seq<Seq<u8>>, f: Seq<Seq<u8>>, o: Outcome)
    requires cmd_of(a) == Cmd::Claim, f.len() == reads_spec(a).len(), o.code == 0 || o.code == 1,
        o.code != 1 ==> mode_ok(Cmd::Claim, a, f, o),
    ensures run_ok(a, f, o),
{
}

/// `claim`: `fs` is what `claim::reads_spec` names.
fn run_claim(args: &Vec<Vec<u8>>, fs: Vec<Vec<u8>>) -> (o: Outcome)
    requires cmd_of(views(args@)) == Cmd::Claim, fs@.len() == reads_spec(views(args@)).len(),
    ensures run_ok(views(args@), views(fs@), o),
{
    let ghost a = views(args@);
    let ghost f = views(fs@);
    let o = crate::claim::run_claim_cmd(&args[2], fs);
    proof {
        assert(a[2] == args@[2]@);
        if o.code == 0 { lemma_claim_mode(a, f, o); }
        lemma_claim_ok(a, f, o);
    }
    o
}

/// A call refused before anything is reported.
fn refuse(args: &Vec<Vec<u8>>, fs: Ghost<Seq<Seq<u8>>>, e: &[u8]) -> (o: Outcome)
    ensures run_ok(views(args@), fs@, o),
{
    failed(e)
}

/// **ct-front's decisions**: `fs` holds the bytes of the files `reads(args)` names, in order.
pub fn run(args: &Vec<Vec<u8>>, fs: Vec<Vec<u8>>) -> (o: Outcome)
    ensures run_ok(views(args@), views(fs@), o),
{
    hide(run_ok);
    let c = cmd(args);
    if matches!(c, Cmd::Usage) {
        return refuse(args, Ghost(views(fs@)), b"usage: ct-front <check | cost | costrel | selftest=<vectors>> <dump.json> <out-file> <manifest>... | e9=<manifest> <dump.json> <out-file> <dump.json>... | taint=<taint-file>,<manifest>,... <dump.json> <out-file> <dump.json>... | fwd=<reviewed file> <dump.json> <out-file> <dump.json>... | cover=<reviewed file> <dump.json> <out-file> <manifest>... | ctl <dump.json> <out-file> <rows> | claim <repo root> <CT_OUT>");
    }
    let want = reads(args);
    proof { assert(views(want@).len() == want@.len()); }
    if fs.len() != want.len() { return refuse(args, Ghost(views(fs@)), b"not every file was read"); }
    match c {
        Cmd::E9 => run_e9(args, fs),
        Cmd::Taint => run_taint(args, fs),
        Cmd::Ctl => run_ctl(args, fs),
        Cmd::Fwd => run_fwd(args, fs),
        Cmd::Cover => run_cover(args, fs),
        Cmd::Claim => run_claim(args, fs),
        _ => run_pipe(args, fs, c),
    }
}

} // verus!
