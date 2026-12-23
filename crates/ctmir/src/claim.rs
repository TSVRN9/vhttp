//! The shipped build's claims, decided in one verified call (`ct-front claim <repo root> <CT_OUT>`): which dumps are read
//! (`dump_name`), which reports are made from them and under which manifests (`dq`, `mq`), and what those reports must
//! say (`claim_ok`): every CT root of the manifests holds and has a vector that completes (the coverage join), every
//! cost root the targets file predicts is bounded and has one, the reviewed pins equal the reports, E9 holds but for the
//! pinned lines, and the secret-reach check passes. scripts/ct-check.sh builds the dumps and calls it.
//!
//! The statements of the claims stay `pipeline::report_sound`'s, `e9::e9_report_sound` and `taint::taint_sound`: a line of
//! a report is one of the lines those speak of (`lemma_line`), and names the root it is read for (`lemma_root`,
//! `lemma_pass`, `lemma_bounded`: a path that holds a space is refused, since a line could then be read two ways).
use crate::claim_text::{all_digits, full_x, has_space, pinned_total_x, texts_x, total_x};
#[cfg(verus_keep_ghost)]
use crate::claim_text::{full, nosp, pinned_total, texts, total};
pub use crate::claim_text::verdict;
use crate::e9_run::e9_pipeline;
#[cfg(verus_keep_ghost)]
use crate::e9::e9_report_sound;
#[cfg(verus_keep_ghost)]
use crate::json::{digits, print, Json};
#[cfg(verus_keep_ghost)]
use crate::json_inj::jeq;
use crate::front::Outcome;
use crate::json::bytes_eq;
#[cfg(verus_keep_ghost)]
use crate::mir::MirCrate;
use crate::pipeline::{cat, pipeline, Mode};
#[cfg(verus_keep_ghost)]
use crate::pipeline::{bounded_ok, cost_mir, decl_once, line_ok, pass_ok, pass_panic_line, pass_steps_line, report_sound, root_ok};
use crate::policy::{ents_exec, has_bytes, has_exec, parse_manifests, split_exec, starts_pub, sub, words_exec};
#[cfg(verus_keep_ghost)]
use crate::policy::{all_ents, cpol, distinct, has, paths_of, policy_of, split, split_from, starts, upto, words_from, Policy};
#[cfg(verus_keep_ghost)]
use crate::rel::{root_of, views};
#[cfg(verus_keep_ghost)]
use crate::schema::decode_crate;
#[cfg(verus_keep_ghost)]
use crate::sem::{inst_body, mir_entry, mir_run};
#[cfg(verus_keep_ghost)]
use crate::sim_entry::wt_args;
#[cfg(verus_keep_ghost)]
use crate::taint::taint_sound;
use crate::taint_vd::taint_pipeline;
use crate::text::{copy, dec, put};
#[cfg(verus_keep_ghost)]
use crate::text::{bounded_line, clean, no_nl, root_line};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the tables

/// The shipped build's dumps: os's binary, then every workspace crate of `-p shell -p os`. A crate missing here is refused
/// by E9 (`ws_ok`: every crate of the compilations is a dumped member or an external outside `crates/`).
pub open spec fn dump_name(i: int) -> Seq<u8> {
    if i == 0 { b"os-bin"@ } else if i == 1 { b"byteq"@ } else if i == 2 { b"crypto"@ } else if i == 3 { b"h3"@ }
    else if i == 4 { b"loader"@ } else if i == 5 { b"os"@ } else if i == 6 { b"quic"@ } else if i == 7 { b"quictls"@ }
    else if i == 8 { b"shell"@ } else if i == 9 { b"tls"@ } else { b"wire"@ }
}

pub const ND: usize = 11;

/// The reviewed inputs, then the run's own three: the manifests, vectors and pins under `tools/ct-driver`; E9's run
/// manifest (`e9-crates.txt` and the `vrun` records) and the `label` lines of byteq's and crypto's, of those and tls's, and of byteq's fns, under `CT_OUT`.
pub open spec fn text_name(i: int) -> Seq<u8> {
    if i == 0 { b"manifest.txt"@ } else if i == 1 { b"manifest-parsers.txt"@ } else if i == 2 { b"cost-targets.txt"@ }
    else if i == 3 { b"selftest.txt"@ } else if i == 4 { b"taint.txt"@ } else if i == 5 { b"e9-crates.txt"@ }
    else if i == 6 { b"expected-e9.txt"@ } else if i == 7 { b"expected-labels.txt"@ } else if i == 8 { b"expected-labels-glue.txt"@ }
    else if i == 9 { b"expected-cost.txt"@ } else if i == 10 { b"expected-steps.txt"@ } else if i == 11 { b"step-budget.txt"@ }
    else if i == 12 { b"shipped/e9-run.txt"@ } else if i == 13 { b"glue/labels-crypto.txt"@ } else if i == 14 { b"glue/labels-crypto-tls.txt"@ }
    else { b"crypto/labels-byteq.txt"@ }
}

pub const NT: usize = 16;
pub const CM: usize = 0;
pub const PM: usize = 1;
pub const TARGETS: usize = 2;
pub const VECTORS: usize = 3;
pub const TAINT: usize = 4;
pub const E9_CRATES: usize = 5;
pub const E9_PIN: usize = 6;
pub const LABELS: usize = 7;
pub const LABELS_GLUE: usize = 8;
pub const COST_PIN: usize = 9;
pub const STEPS: usize = 10;
pub const BUDGET: usize = 11;
pub const E9_RUN: usize = 12;
pub const LAB_CRYPTO: usize = 13;
pub const LAB_TLS: usize = 14;
pub const LAB_BYTEQ: usize = 15;

pub open spec fn read_name(root: Seq<u8>, out: Seq<u8>, i: int) -> Seq<u8> {
    if i < ND { out + b"/shipped/mir-"@ + dump_name(i) + b".json"@ }
    else if i < ND + 12 { root + b"/tools/ct-driver/"@ + text_name(i - ND) }
    else { out + b"/"@ + text_name(i - ND) }
}

/// Report `q`'s file under `CT_OUT`: 17 is E9's, 18 the secret-reach check's.
pub open spec fn out_name(q: int) -> Seq<u8> {
    if q == 0 { b"/crypto/selftest-crypto.txt"@ } else if q == 1 { b"/parsers/selftest-wire.txt"@ } else if q == 2 { b"/parsers/selftest-h3.txt"@ }
    else if q == 3 { b"/parsers/selftest-quic.txt"@ } else if q == 4 { b"/glue/selftest-tls.txt"@ } else if q == 5 { b"/glue/selftest-quictls.txt"@ }
    else if q == 6 { b"/glue/selftest-loader.txt"@ } else if q == 7 { b"/parsers/cost-wire.txt"@ } else if q == 8 { b"/parsers/cost-h3.txt"@ }
    else if q == 9 { b"/parsers/cost-quic.txt"@ } else if q == 10 { b"/crypto/report-crypto.txt"@ } else if q == 11 { b"/glue/report-tls.txt"@ }
    else if q == 12 { b"/glue/report-quictls.txt"@ } else if q == 13 { b"/glue/report-quic.txt"@ } else if q == 14 { b"/glue/report-loader.txt"@ }
    else if q == 15 { b"/glue/report-byteq.txt"@ } else if q == 16 { b"/glue/selftest-byteq.txt"@ }
    else if q == 17 { b"/shipped/e9.txt"@ } else { b"/taint.txt"@ }
}

/// The files `claim <root> <out>` writes, in order.
pub open spec fn writes_spec(out: Seq<u8>) -> Seq<Seq<u8>> { Seq::new((NR + 2) as nat, |q: int| out + out_name(q)) }

/// The files `claim <root> <out>` reads: the dumps, then the texts.
pub open spec fn reads_spec(root: Seq<u8>, out: Seq<u8>) -> Seq<Seq<u8>> { Seq::new((ND + NT) as nat, |i: int| read_name(root, out, i)) }

/// The reports: the selftests (0..7), the step bounds (7..10), the CT checks of crypto (10) and of the glue (11..16, byteq's
/// wipes last), byteq's selftest (16), E9's (17) and the secret-reach check's (18).
pub const NR: usize = 17;
pub const CHECK: usize = 10;
pub const CHECKS: usize = 16;
pub const BYTEQ_RUN: usize = 16;

/// Report `q` is a selftest's.
pub open spec fn is_run(q: int) -> bool { 0 <= q < 7 || q == BYTEQ_RUN }

/// Report `q`'s dump.
pub open spec fn dq(q: int) -> int {
    if q == 0 || q == 10 { 2 } else if q == 1 || q == 7 { 10 } else if q == 2 || q == 8 { 3 } else if q == 3 || q == 9 || q == 13 { 6 }
    else if q == 4 || q == 11 { 9 } else if q == 5 || q == 12 { 7 }
    else if q == 15 || q == 16 { 1 } else { 4 }
}

/// Report `q`'s manifests. A CT check also reads the `label` lines of the crates its crate calls.
pub open spec fn mq(t: Seq<Seq<u8>>, q: int) -> Seq<Seq<u8>> {
    if q == 0 { seq![t[CM as int]] } else if q == 10 { seq![t[CM as int], t[LAB_BYTEQ as int]] }
    else if q < 7 || q >= 15 { seq![t[CM as int], t[PM as int]] }
    else if q < 10 { seq![t[CM as int], t[PM as int], t[TARGETS as int]] }
    else if q == 12 { seq![t[CM as int], t[PM as int], t[LAB_TLS as int]] }
    else { seq![t[CM as int], t[PM as int], t[LAB_CRYPTO as int]] }
}

/// The selftest over report `q`'s dump (cost reports and glue checks).
pub open spec fn sq(q: int) -> int {
    if q == 7 { 1 } else if q == 8 { 2 } else if q == 9 || q == 13 { 3 } else if q == 11 { 4 } else if q == 12 { 5 } else if q == 14 { 6 }
    else if q == 15 { 16 } else { 0 }
}

// ------------------------------------------------------------------ the claims

/// Dump `d` decodes to `m`, the manifests say `pol`, and `out` is a report's lines `lines`, each true of them.
pub open spec fn rep(d: Seq<u8>, ms: Seq<Seq<u8>>, out: Seq<u8>, m: MirCrate, pol: Policy, lines: Seq<Seq<u8>>) -> bool {
    (exists|j: Json| #[trigger] print(j) == d && (forall|j2: Json| #[trigger] print(j2) == d ==> jeq(j2, j)) && decode_crate(j, m))
        && policy_of(ms, pol) && out == lines.flatten() && decl_once(lines)
        && forall|k: int| 0 <= k < lines.len() ==> line_ok(m, pol, #[trigger] lines[k], lines)
}

pub open spec fn report_of(d: Seq<u8>, ms: Seq<Seq<u8>>, out: Seq<u8>) -> bool {
    exists|m: MirCrate, pol: Policy, lines: Seq<Seq<u8>>| rep(d, ms, out, m, pol, lines)
}

/// Root `p` of the dump is constant time (`root_ok`), as report `out` prints it.
pub open spec fn ct_claim(d: Seq<u8>, ms: Seq<Seq<u8>>, out: Seq<u8>, p: Seq<u8>) -> bool {
    exists|m: MirCrate, pol: Policy, lines: Seq<Seq<u8>>| #[trigger] rep(d, ms, out, m, pol, lines) && root_ok(m, pol, p, lines)
}

/// A completed run of root `p` on well-typed arguments.
pub open spec fn runs_done(m: MirCrate, pol: Policy, p: Seq<u8>, i: nat, args: Seq<ctcore::sem::Val>, slots: Seq<ctcore::sem::Val>) -> bool {
    root_of(m, p, i) && wt_args(m, i, args, slots)
        && mir_run(m, cpol(pol), i, mir_entry(m, i, args, slots), crate::vectors::FUEL as nat) is Done
}

/// A run of `p` on some well-typed arguments completes.
pub open spec fn done_ok(m: MirCrate, pol: Policy, p: Seq<u8>) -> bool {
    exists|i: nat, args: Seq<ctcore::sem::Val>, slots: Seq<ctcore::sem::Val>| #[trigger] runs_done(m, pol, p, i, args, slots)
}

/// **Coverage**: `p`'s claims are not vacuous, some run of it completes.
pub open spec fn ran(d: Seq<u8>, ms: Seq<Seq<u8>>, out: Seq<u8>, p: Seq<u8>) -> bool {
    exists|m: MirCrate, pol: Policy, lines: Seq<Seq<u8>>| #[trigger] rep(d, ms, out, m, pol, lines) && done_ok(m, pol, p)
}

/// Some bound holds of `p`'s steps (`cost_mir`).
pub open spec fn has_bound(m: MirCrate, pol: Policy, p: Seq<u8>) -> bool {
    exists|i: nat, b: ctcore::cost::Poly| #![trigger root_of(m, p, i), cost_mir(m, cpol(pol), i, b)]
        root_of(m, p, i) && inst_body(m, i) is Some && cost_mir(m, cpol(pol), i, b)
}

pub open spec fn cost_claim(d: Seq<u8>, ms: Seq<Seq<u8>>, out: Seq<u8>, p: Seq<u8>) -> bool {
    exists|m: MirCrate, pol: Policy, lines: Seq<Seq<u8>>| #[trigger] rep(d, ms, out, m, pol, lines) && has_bound(m, pol, p)
}

/// The paths of `m`'s `root` lines.
pub open spec fn roots_in(m: Seq<u8>) -> Seq<Seq<u8>> { paths_of(all_ents(seq![m]), b"root"@) }

/// Line `cost-root <p> # predicted: bounded..` of the targets file.
pub open spec fn predicts(l: Seq<u8>, p: Seq<u8>) -> bool {
    let ws = words_from(l, 0);
    ws.len() >= 5 && ws[0] == b"cost-root"@ && ws[1] == p && ws[2] == b"#"@ && ws[3] == b"predicted:"@ && starts(ws[4], b"bounded"@)
}

/// Root `p` is claimed by check `q`, and a vector of the selftest over the same dump completes.
#[verifier::opaque]
pub open spec fn root_claimed(ds: Seq<Seq<u8>>, t: Seq<Seq<u8>>, os: Seq<Seq<u8>>, q: int, p: Seq<u8>) -> bool {
    ct_claim(ds[dq(q)], mq(t, q), os[q], p) && ran(ds[dq(q)], mq(t, sq(q)), os[sq(q)], p)
}

/// Cost root `p` is bounded in report `q`, and a vector of the selftest over the same dump completes.
#[verifier::opaque]
pub open spec fn cost_claimed(ds: Seq<Seq<u8>>, t: Seq<Seq<u8>>, os: Seq<Seq<u8>>, q: int, p: Seq<u8>) -> bool {
    cost_claim(ds[dq(q)], mq(t, q), os[q], p) && ran(ds[dq(q)], mq(t, sq(q)), os[sq(q)], p)
}

/// One of the glue checks claims root `p`.
#[verifier::opaque]
pub open spec fn glue_claimed(ds: Seq<Seq<u8>>, t: Seq<Seq<u8>>, os: Seq<Seq<u8>>, p: Seq<u8>) -> bool {
    exists|q: int| 11 <= q < CHECKS && #[trigger] root_claimed(ds, t, os, q, p)
}

/// One of the cost reports bounds root `p`.
#[verifier::opaque]
pub open spec fn some_cost(ds: Seq<Seq<u8>>, t: Seq<Seq<u8>>, os: Seq<Seq<u8>>, p: Seq<u8>) -> bool {
    exists|q: int| 7 <= q < 10 && #[trigger] cost_claimed(ds, t, os, q, p)
}

/// Every CT root of both manifests is claimed.
pub open spec fn roots_ok(ds: Seq<Seq<u8>>, t: Seq<Seq<u8>>, os: Seq<Seq<u8>>) -> bool {
    &&& roots_in(t[CM as int]).len() > 0 && roots_in(t[PM as int]).len() > 0
    &&& forall|k: int| 0 <= k < roots_in(t[CM as int]).len() ==> root_claimed(ds, t, os, CHECK as int, #[trigger] roots_in(t[CM as int])[k])
    &&& forall|k: int| 0 <= k < roots_in(t[PM as int]).len() ==> glue_claimed(ds, t, os, #[trigger] roots_in(t[PM as int])[k])
}

/// Manifest `m` holds only lines of kind `kind` (comments and blank lines aside).
pub open spec fn only(m: Seq<u8>, kind: Seq<u8>) -> bool { forall|k: int| 0 <= k < all_ents(seq![m]).len() ==> (#[trigger] all_ents(seq![m])[k])[0] == kind }

/// The targets file's cost roots.
pub open spec fn cost_roots(t: Seq<Seq<u8>>) -> Seq<Seq<u8>> { paths_of(all_ents(seq![t[TARGETS as int]]), b"cost-root"@) }

/// Line `l` of cost report `q` bounds a cost root of the targets file, whose bound holds and which has a completing vector.
#[verifier::opaque]
pub open spec fn line_covered(ds: Seq<Seq<u8>>, t: Seq<Seq<u8>>, os: Seq<Seq<u8>>, q: int, l: Seq<u8>) -> bool {
    exists|p: Seq<u8>| cost_roots(t).contains(p) && starts(l, bounded_pre(p)) && #[trigger] cost_claimed(ds, t, os, q, p)
}

/// **Coverage**: every `bounded` line of the cost reports is covered.
pub open spec fn bounds_covered(ds: Seq<Seq<u8>>, t: Seq<Seq<u8>>, os: Seq<Seq<u8>>) -> bool {
    forall|q: int, k: int| 7 <= q < 10 && 0 <= k < lines_of(os[q]).len() && starts(#[trigger] lines_of(os[q])[k], b"bounded "@)
        ==> line_covered(ds, t, os, q, lines_of(os[q])[k])
}

pub open spec fn none_pre(p: Seq<u8>) -> Seq<u8> { b"none "@ + p + b" "@ }

/// How many verdicts (`bounded`, `none`) of `p` reports `7..q` hold, one per report and kind.
pub open spec fn verdicts(os: Seq<Seq<u8>>, p: Seq<u8>, q: int) -> nat
    decreases q,
{
    if q <= 7 { 0 } else {
        verdicts(os, p, q - 1) + if none_starts(lines_of(os[q - 1]), bounded_pre(p)) { 0nat } else { 1 }
            + if none_starts(lines_of(os[q - 1]), none_pre(p)) { 0nat } else { 1 }
    }
}

/// The pre-registered denominator: 36, and 9b3's sort_ids_w.
pub const COST_ROOTS: usize = 37;

/// The cost claims: the targets file holds the pre-registered number of cost roots and no other line (the selftests do not
/// read it, so a policy line in it would make the coverage join compare two policies); each has one verdict; every one it
/// predicts bounded is claimed; every bounded line is covered; and the verdicts are `expected-cost.txt`'s.
pub open spec fn costs_ok(ds: Seq<Seq<u8>>, t: Seq<Seq<u8>>, os: Seq<Seq<u8>>) -> bool {
    &&& only(t[TARGETS as int], b"cost-root"@) && cost_roots(t).len() == COST_ROOTS
    &&& forall|k: int| 0 <= k < cost_roots(t).len() ==> verdicts(os, #[trigger] cost_roots(t)[k], 10) == 1
    &&& forall|k: int, p: Seq<u8>| 0 <= k < split(t[TARGETS as int], 10u8).len() && #[trigger] predicts(split(t[TARGETS as int], 10u8)[k], p)
        ==> some_cost(ds, t, os, p)
    &&& bounds_covered(ds, t, os)
    &&& cost_pinned(t, os)
}

/// The cost reports' lines, as `expected-cost.txt` writes a verdict (`claim_text::verdict_spec`), are its lines in some order.
pub open spec fn cost_pinned(t: Seq<Seq<u8>>, os: Seq<Seq<u8>>) -> bool {
    full(lines_of(t[COST_PIN as int])).to_multiset() == (texts(lines_of(os[7])) + texts(lines_of(os[8])) + texts(lines_of(os[9]))).to_multiset()
}

// ------------------------------------------------------------------ the pins

/// The lines of `ls` that start with `p`.
pub open spec fn keep(ls: Seq<Seq<u8>>, p: Seq<u8>) -> Seq<Seq<u8>>
    decreases ls.len(),
{
    if ls.len() == 0 { seq![] } else { keep(ls.drop_last(), p) + if starts(ls.last(), p) { seq![ls.last()] } else { Seq::<Seq<u8>>::empty() } }
}

/// The lines of `ls` that start with `p`, without it.
pub open spec fn strip(ls: Seq<Seq<u8>>, p: Seq<u8>) -> Seq<Seq<u8>>
    decreases ls.len(),
{
    if ls.len() == 0 { seq![] } else {
        strip(ls.drop_last(), p) + if starts(ls.last(), p) { seq![ls.last().subrange(p.len() as int, ls.last().len() as int)] } else { Seq::<Seq<u8>>::empty() }
    }
}

pub open spec fn none_starts(ls: Seq<Seq<u8>>, p: Seq<u8>) -> bool { forall|k: int| 0 <= k < ls.len() ==> !starts(#[trigger] ls[k], p) }

/// Every nonempty line of `ls` starts with `p`.
pub open spec fn all_start(ls: Seq<Seq<u8>>, p: Seq<u8>) -> bool { forall|k: int| 0 <= k < ls.len() && (#[trigger] ls[k]).len() > 0 ==> starts(ls[k], p) }

pub open spec fn lines_of(b: Seq<u8>) -> Seq<Seq<u8>> { split(b, 10u8) }

/// Selftest `q`: every vector passes, with the steps `expected-steps.txt` pins for its crate, in order; they total
/// `step-budget.txt`'s number; and there is one line per vector of the crate in `selftest.txt`.
pub open spec fn steps_pinned(t: Seq<Seq<u8>>, os: Seq<Seq<u8>>, q: int) -> bool {
    steps_ok(dump_name(dq(q)), lines_of(os[q]), t[STEPS as int], t[BUDGET as int], t[VECTORS as int])
}

pub open spec fn steps_ok(c: Seq<u8>, ls: Seq<Seq<u8>>, steps: Seq<u8>, budget: Seq<u8>, vectors: Seq<u8>) -> bool {
    let got = keep(ls, b"pass "@);
    &&& all_start(ls, b"pass "@)
    &&& got == strip(lines_of(steps), c + b" "@)
    &&& total(got) is Some && pinned_total(lines_of(budget), c, total(got)->Some_0)
    &&& got.len() == keep(lines_of(vectors), c + b"::"@).len()
}

/// Check `q`: no reject, the `checked` lines as pinned, and no declassify site that crypto's report does not hold.
pub open spec fn labels_pinned(t: Seq<Seq<u8>>, os: Seq<Seq<u8>>, q: int) -> bool {
    &&& none_starts(lines_of(os[q]), b"reject "@)
    &&& keep(lines_of(os[q]), b"checked "@) == if q == CHECK { keep(lines_of(t[LABELS as int]), b"checked "@) }
        else { strip(lines_of(t[LABELS_GLUE as int]), dump_name(dq(q)) + b" "@) }
    &&& subset(lines_of(os[q]), lines_of(os[CHECK as int]), b"declassify "@)
}

/// Every line of `a` that starts with `p` is one of `b`.
pub open spec fn subset(a: Seq<Seq<u8>>, b: Seq<Seq<u8>>, p: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < a.len() && starts(#[trigger] a[k], p) ==> b.contains(a[k])
}

pub open spec fn ends(l: Seq<u8>, p: Seq<u8>) -> bool { p.len() <= l.len() && l.subrange(l.len() - p.len(), l.len() as int) == p }

/// An E9 report line that must be pinned: not an `.. ok` line, or an entry's.
pub open spec fn culprit(l: Seq<u8>) -> bool { l.len() > 0 && (!ends(l, b" ok"@) || starts(l, b"e9-entry "@)) }

/// Crate `c` has a root of which E9 holds: `e9 <c>::.. ok` or `e9 <<c>::.. ok`.
pub open spec fn e9_covers(ls: Seq<Seq<u8>>, c: Seq<u8>) -> bool {
    exists|k: int| 0 <= k < ls.len() && ends(#[trigger] ls[k], b" ok"@)
        && (starts(ls[k], b"e9 "@ + c + b"::"@) || starts(ls[k], b"e9 <"@ + c + b"::"@))
}

/// E9 over the shipped dumps: the pinned lines are exactly the culprits, E9 is complete when only entries are pinned, and
/// it covers every verified crate (os, the adapter, is E9's one exception, design §5.5), whose dumps it still reads.
pub open spec fn e9_pinned(t: Seq<Seq<u8>>, out: Seq<u8>, all: bool) -> bool {
    let (ls, pin) = (lines_of(out), lines_of(t[E9_PIN as int]));
    &&& forall|k: int| 0 <= k < ls.len() && culprit(#[trigger] ls[k]) ==> pin.contains(ls[k])
    &&& forall|k: int| 0 <= k < pin.len() && (#[trigger] pin[k]).len() > 0 ==> ls.contains(pin[k])
    &&& all_start(pin, b"e9-entry "@) == all
    &&& forall|i: int| 1 <= i < ND && i != 5 ==> e9_covers(ls, #[trigger] dump_name(i))
    &&& os_read(ls)
}

/// `l` holds `p`.
pub open spec fn within(l: Seq<u8>, p: Seq<u8>) -> bool { exists|j: int| 0 <= j <= l.len() - p.len() && #[trigger] l.subrange(j, j + p.len()) == p }

/// E9 read os's dumps: a line about an `os::` instance, and `os::main`'s entry line.
pub open spec fn os_read(ls: Seq<Seq<u8>>) -> bool {
    (exists|k: int| 0 <= k < ls.len() && starts(#[trigger] ls[k], b"e9 "@) && within(ls[k], b"os::"@)) && !none_starts(ls, b"e9-entry os::main "@)
}

/// E9's run manifest is the reviewed one, which holds no `verus-args` line, and `verus-args` records after it.
pub open spec fn run_manifest(man: Seq<u8>, run: Seq<u8>) -> bool {
    none_starts(lines_of(man), b"verus-args"@) && starts(run, man) && all_start(lines_of(run.subrange(man.len() as int, run.len() as int)), b"verus-args "@)
}

/// The claims of reports `0..NR` (`os`).
pub open spec fn runs_claimed(ds: Seq<Seq<u8>>, t: Seq<Seq<u8>>, os: Seq<Seq<u8>>) -> bool {
    &&& forall|q: int| 0 <= q < NR ==> report_of(ds[dq(q)], mq(t, q), #[trigger] os[q])
    &&& roots_ok(ds, t, os) && costs_ok(ds, t, os)
    &&& forall|q: int| is_run(q) ==> #[trigger] steps_pinned(t, os, q)
    &&& forall|q: int| CHECK <= q < CHECKS ==> #[trigger] labels_pinned(t, os, q)
}

/// **What `claim` claims** of the dumps `ds` and texts `t`, `os` the reports it writes. The three generated label files hold
/// `label` lines only, so they can add no root, no policy and no declassify to the reviewed manifests.
pub open spec fn claim_ok(ds: Seq<Seq<u8>>, t: Seq<Seq<u8>>, os: Seq<Seq<u8>>) -> bool {
    &&& ds.len() == ND && t.len() == NT && os.len() == NR + 2
    &&& only(t[LAB_CRYPTO as int], b"label"@) && only(t[LAB_TLS as int], b"label"@) && only(t[LAB_BYTEQ as int], b"label"@)
    &&& runs_claimed(ds, t, os.subrange(0, NR as int))
    &&& run_manifest(t[E9_CRATES as int], t[E9_RUN as int])
    &&& exists|all: bool| #[trigger] e9_report_sound(ds, t[E9_RUN as int], os[NR as int], all) && e9_pinned(t, os[NR as int], all)
    &&& taint_sound(ds, t[TAINT as int], seq![t[CM as int], t[PM as int]], true)
}

/// `claim_ok` of the files read (`reads_spec`'s, in order) and the files written: report `q` goes to `out` + `out_name(q)`,
/// each to a path of its own.
pub open spec fn claimed(out: Seq<u8>, fs: Seq<Seq<u8>>, ws: Seq<(Vec<u8>, Vec<u8>)>) -> bool {
    &&& fs.len() == ND + NT
    &&& ws.map_values(|w: (Vec<u8>, Vec<u8>)| w.0@) == writes_spec(out) && distinct(writes_spec(out))
    &&& claim_ok(fs.subrange(0, ND as int), fs.subrange(ND as int, (ND + NT) as int), ws.map_values(|w: (Vec<u8>, Vec<u8>)| w.1@))
}

// ------------------------------------------------------------------ a report's lines

proof fn lemma_upto(t: Seq<u8>, i: nat, k: nat)
    requires i <= k < t.len(), t[k as int] == 10u8, forall|j: int| i <= j < k ==> t[j] != 10u8,
    ensures upto(t, 10u8, i) == k,
    decreases k - i,
{
    if i < k { lemma_upto(t, i + 1, k); }
}

/// Line `x` with its `\n`. Opaque: vstd's `(a + b).push(c)` axioms loop on the lines' texts.
#[verifier::opaque]
pub open spec fn nl(x: Seq<u8>) -> Seq<u8> { x.push(10u8) }

proof fn lemma_nl(x: Seq<u8>)
    ensures nl(x).len() == x.len() + 1, nl(x).drop_last() == x, forall|i: int| 0 <= i < x.len() ==> #[trigger] nl(x)[i] == x[i],
{
    reveal(nl);
    assert(nl(x).drop_last() =~= x);
}

/// The nonempty pieces of a report cut at `\n` are its lines.
proof fn lemma_split(t: Seq<u8>, i: nat, ls: Seq<Seq<u8>>, x: Seq<u8>)
    requires
        i <= t.len(), t.subrange(i as int, t.len() as int) == ls.flatten(),
        forall|k: int| 0 <= k < ls.len() ==> (#[trigger] ls[k]).len() > 0 && ls[k].last() == 10u8 && no_nl(ls[k].drop_last()),
        split_from(t, 10u8, i).contains(x), x.len() > 0,
    ensures ls.contains(nl(x)),
    decreases ls.len(),
{
    reveal(nl);
    let u = t.subrange(i as int, t.len() as int);
    let z = choose|z: int| 0 <= z < split_from(t, 10u8, i).len() && split_from(t, 10u8, i)[z] == x;
    if ls.len() == 0 {
        assert(u.len() == 0);
        assert(upto(t, 10u8, i) == t.len());
        assert(split_from(t, 10u8, i)[z] =~= Seq::<u8>::empty());
    } else {
        let a = ls[0];
        let r = ls.drop_first();
        assert(u == a + r.flatten());
        let k = (i + a.len() - 1) as nat;
        assert(t[k as int] == u[a.len() - 1]);
        assert forall|j: int| i <= j < k implies t[j] != 10u8 by { assert(t[j] == u[j - i]); assert(a.drop_last()[j - i] == a[j - i]); }
        lemma_upto(t, i, k);
        assert(split_from(t, 10u8, i) == seq![t.subrange(i as int, k as int)] + split_from(t, 10u8, k + 1));
        if z == 0 {
            assert(x.push(10u8) =~= a) by {
                assert forall|j: int| 0 <= j < a.len() implies x.push(10u8)[j] == a[j] by { assert(t[i + j] == u[j]); }
            }
            assert(ls[0] == x.push(10u8));
        } else {
            assert(split_from(t, 10u8, k + 1)[z - 1] == x);
            assert(t.subrange((k + 1) as int, t.len() as int) =~= r.flatten()) by {
                assert forall|j: int| 0 <= j < r.flatten().len() implies t[k + 1 + j] == r.flatten()[j] by { assert(t[k + 1 + j] == u[a.len() + j]); }
            }
            lemma_split(t, k + 1, r, x);
            let y = choose|y: int| 0 <= y < r.len() && r[y] == x.push(10u8);
            assert(ls[y + 1] == x.push(10u8));
        }
    }
}

/// A nonempty piece `x` of a report is one of its lines, so `line_ok`.
proof fn lemma_line(d: Seq<u8>, ms: Seq<Seq<u8>>, out: Seq<u8>, x: Seq<u8>) -> (w: (MirCrate, Policy, Seq<Seq<u8>>))
    requires report_of(d, ms, out), lines_of(out).contains(x), x.len() > 0,
    ensures rep(d, ms, out, w.0, w.1, w.2), line_ok(w.0, w.1, nl(x), w.2),
{
    let (m, pol, lines) = choose|m: MirCrate, pol: Policy, lines: Seq<Seq<u8>>| rep(d, ms, out, m, pol, lines);
    assert forall|k: int| 0 <= k < lines.len() implies (#[trigger] lines[k]).len() > 0 && lines[k].last() == 10u8 && no_nl(lines[k].drop_last()) by {
        assert(line_ok(m, pol, lines[k], lines));
    }
    assert(out.subrange(0, out.len() as int) =~= out);
    lemma_split(out, 0, lines, x);
    let k = choose|k: int| 0 <= k < lines.len() && lines[k] == nl(x);
    assert(line_ok(m, pol, lines[k], lines));
    (m, pol, lines)
}

/// The bytes of the literals the lemmas below read (`lits` checks them: the solver does not see a literal's bytes).
pub open spec fn lits_ok() -> bool {
    &&& b" steps="@[0] == 32u8 && b" steps="@[1] == 115u8 && nosp(b" steps="@.subrange(1, 7))
    &&& b" panic"@[0] == 32u8 && b" panic"@[1] == 112u8
    &&& b" deg="@[0] == 32u8
}

fn lits() -> (r: bool)
    ensures r ==> lits_ok(),
{
    let (s, p, d) = (b" steps=", b" panic", b" deg=");
    let r = s[0] == 32 && s[1] == 115 && s[2] != 32 && s[3] != 32 && s[4] != 32 && s[5] != 32 && s[6] != 32 && p[0] == 32 && p[1] == 112
        && d[0] == 32;
    proof {
        if r {
            assert forall|i: int| 0 <= i < 6 implies b" steps="@.subrange(1, 7)[i] != 32u8 by {
                assert(b" steps="@.subrange(1, 7)[i] == s@[i + 1]);
                assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
            }
        }
    }
    r
}

/// `root <p> ok`, as a piece of a report.
pub open spec fn root_text(p: Seq<u8>) -> Seq<u8> { b"root "@ + p + b" ok"@ }

/// The start of `p`'s step line; the rest is the count.
pub open spec fn pass_pre(p: Seq<u8>) -> Seq<u8> { b"pass "@ + p + b" steps="@ }

pub open spec fn bounded_pre(p: Seq<u8>) -> Seq<u8> { b"bounded "@ + p + b" deg="@ }

proof fn lemma_root_text(p: Seq<u8>, q: Seq<u8>)
    requires nl(root_text(p)) == root_line(q),
    ensures p == q,
{
    let l = nl(root_text(p));
    lemma_nl(root_text(p));
    assert(l.len() == 5 + p.len() + 3 + 1 && root_line(q).len() == 5 + q.len() + 3 + 1);
    assert forall|j: int| 0 <= j < p.len() implies p[j] == q[j] by { assert(l[5 + j] == root_text(p)[5 + j]); assert(root_line(q)[5 + j] == q[j]); }
    assert(p =~= q);
}

proof fn lemma_root_start(p: Seq<u8>)
    ensures starts(nl(root_text(p)), b"root "@), root_text(p).len() > 0,
{
    lemma_nl(root_text(p));
    assert(nl(root_text(p)).subrange(0, 5) =~= b"root "@);
}

proof fn lemma_root(d: Seq<u8>, ms: Seq<Seq<u8>>, out: Seq<u8>, p: Seq<u8>)
    requires report_of(d, ms, out), lines_of(out).contains(root_text(p)),
    ensures ct_claim(d, ms, out, p),
{
    let x = root_text(p);
    lemma_root_start(p);
    let (m, pol, lines) = lemma_line(d, ms, out, x);
    let q = choose|q: Seq<u8>| nl(x) == root_line(q) && #[trigger] root_ok(m, pol, q, lines);
    lemma_root_text(p, q);
}

/// A line `pass <q><tl>` (`clean`) that reads `pass <p> steps=<r>` is `p`'s: past `pass ` its only space ends the path.
proof fn lemma_pass_text(p: Seq<u8>, r: Seq<u8>, q: Seq<u8>, tl: Seq<u8>)
    requires pass_pre(p) + r == clean(b"pass "@ + q + tl), tl.len() >= 2, tl[0] == 32u8, tl[1] != 10u8, nosp(p), nosp(r), lits_ok(),
    ensures p == q, tl[1] == 115u8,
{
    let x = pass_pre(p) + r;
    let c = b"pass "@ + q + tl;
    let (np, nq) = (p.len() as int, q.len() as int);
    assert(x.len() == 12 + np + r.len() && c.len() == 5 + nq + tl.len() && x.len() == c.len());
    assert(c[5 + nq] == tl[0]);
    assert(x[5 + nq] == 32u8);
    if nq < np { assert(x[5 + nq] == p[nq]); }
    if nq > np {
        let j = nq - np;
        if j < 7 {
            assert(x[5 + nq] == b" steps="@[j]);
            assert(b" steps="@[j] == b" steps="@.subrange(1, 7)[j - 1]);
        } else {
            assert(x[5 + nq] == r[j - 7]);
        }
    }
    assert forall|j: int| 0 <= j < np implies p[j] == q[j] by { assert(x[5 + j] == p[j]); assert(c[5 + j] == q[j]); }
    assert(p =~= q);
    assert(x[6 + np] == b" steps="@[1]);
    assert(c[6 + nq] == tl[1]);
}

/// `l` can be read as no other path's step line, and as no panic line.
pub open spec fn names_done(l: Seq<u8>, p: Seq<u8>) -> bool {
    (forall|q: Seq<u8>, n: nat| l == #[trigger] pass_steps_line(q, n) ==> q == p) && forall|q: Seq<u8>| l != #[trigger] pass_panic_line(q)
}

proof fn lemma_names_done(p: Seq<u8>, r: Seq<u8>)
    requires nosp(p), nosp(r), lits_ok(),
    ensures names_done(nl(pass_pre(p) + r), p),
{
    let l = nl(pass_pre(p) + r);
    assert forall|q: Seq<u8>, n: nat| l == #[trigger] pass_steps_line(q, n) implies q == p by { lemma_steps_line(p, r, q, n); }
    assert forall|q: Seq<u8>| l != #[trigger] pass_panic_line(q) by { lemma_not_panic(p, r, q); }
}

/// Such a line's `pass_ok` is about a completed run of `p`.
proof fn lemma_done(m: MirCrate, pol: Policy, p: Seq<u8>, l: Seq<u8>)
    requires names_done(l, p), pass_ok(m, pol, l),
    ensures done_ok(m, pol, p),
{
    let (q, i, args, slots, n) = choose|q: Seq<u8>, i: nat, args: Seq<ctcore::sem::Val>, slots: Seq<ctcore::sem::Val>, n: nat|
        #![trigger root_of(m, q, i), wt_args(m, i, args, slots), pass_steps_line(q, n)]
        root_of(m, q, i) && wt_args(m, i, args, slots) && {
            let o = mir_run(m, cpol(pol), i, mir_entry(m, i, args, slots), crate::vectors::FUEL as nat);
            (l == pass_steps_line(q, n) && (o matches crate::sem::Out::Done(_, _, k) && k == n)) || (l == pass_panic_line(q) && o is Panic)
        };
    assert(l != pass_panic_line(q));
    assert(l == pass_steps_line(q, n));
    assert(q == p);
    assert(runs_done(m, pol, p, i, args, slots));
}

/// A step line of `p` in a report says a run of `p` completes.
proof fn lemma_pass(d: Seq<u8>, ms: Seq<Seq<u8>>, out: Seq<u8>, p: Seq<u8>, r: Seq<u8>)
    requires report_of(d, ms, out), lines_of(out).contains(pass_pre(p) + r), nosp(p), nosp(r), lits_ok(),
    ensures ran(d, ms, out, p),
{
    let x = pass_pre(p) + r;
    let (m, pol, lines) = lemma_line(d, ms, out, x);
    let l = nl(x);
    lemma_nl(x);
    assert(l.subrange(0, 5) =~= b"pass "@);
    assert(pass_ok(m, pol, l));
    lemma_names_done(p, r);
    lemma_done(m, pol, p, l);
}

proof fn lemma_steps_line(p: Seq<u8>, r: Seq<u8>, q: Seq<u8>, n: nat)
    requires nl(pass_pre(p) + r) == pass_steps_line(q, n), nosp(p), nosp(r), lits_ok(),
    ensures p == q,
{
    let tl = b" steps="@ + digits(n);
    lemma_nl(pass_pre(p) + r);
    assert(b"pass "@ + q + b" steps="@ + digits(n) =~= b"pass "@ + q + tl);
    assert(pass_steps_line(q, n).drop_last() =~= clean(b"pass "@ + q + tl));
    assert(tl[0] == b" steps="@[0] && tl[1] == b" steps="@[1]);
    lemma_pass_text(p, r, q, tl);
}

proof fn lemma_not_panic(p: Seq<u8>, r: Seq<u8>, q: Seq<u8>)
    requires nosp(p), nosp(r), lits_ok(),
    ensures nl(pass_pre(p) + r) != pass_panic_line(q),
{
    if nl(pass_pre(p) + r) == pass_panic_line(q) {
        let tl = b" panic"@;
        lemma_nl(pass_pre(p) + r);
        assert(pass_panic_line(q).drop_last() =~= clean(b"pass "@ + q + tl));
        lemma_pass_text(p, r, q, tl);
    }
}

/// No ` deg=` at or after `a`.
pub open spec fn no_deg(l: Seq<u8>, a: int) -> bool { forall|j: int| a <= j && j + 5 <= l.len() ==> #[trigger] l.subrange(j, j + 5) != b" deg="@ }

/// A bounded line of `p` with one ` deg=` past its path is not another path's.
proof fn lemma_bounded(d: Seq<u8>, ms: Seq<Seq<u8>>, out: Seq<u8>, p: Seq<u8>, x: Seq<u8>)
    requires report_of(d, ms, out), lines_of(out).contains(x), starts(x, bounded_pre(p)), nosp(p), lits_ok(), no_deg(x, 9 + p.len() as int),
    ensures cost_claim(d, ms, out, p),
{
    let (m, pol, lines) = lemma_line(d, ms, out, x);
    let l = nl(x);
    lemma_nl(x);
    let np = p.len() as int;
    let pre = bounded_pre(p);
    assert forall|j: int| 0 <= j < pre.len() implies l[j] == pre[j] by { assert(x.subrange(0, pre.len() as int)[j] == x[j]); }
    assert(l.subrange(0, 8) =~= b"bounded "@);
    assert(bounded_ok(m, pol, l));
    let (q, i, b) = choose|q: Seq<u8>, i: nat, b: ctcore::cost::Poly| #![trigger root_of(m, q, i), cost_mir(m, cpol(pol), i, b)]
        root_of(m, q, i) && inst_body(m, i) is Some && cost_mir(m, cpol(pol), i, b)
        && l == bounded_line(q, crate::text::deg_spec(b), crate::text::poly_text_spec(b, crate::rel::pnames(inst_body(m, i)->Some_0)));
    let nq = q.len() as int;
    assert(l.len() >= 8 + nq + 5 + 10 + 1);
    assert forall|j: int| 0 <= j < 5 implies l[8 + nq + j] == b" deg="@[j] by {}
    if nq > np {
        assert(x.subrange(8 + nq, 8 + nq + 5) =~= b" deg="@);
    } else if nq < np {
        assert(l[8 + nq] == p[nq]);
    } else {
        assert forall|j: int| 0 <= j < np implies p[j] == q[j] by { assert(l[8 + j] == p[j]); assert(l[8 + j] == q[j]); }
        assert(p =~= q);
        assert(has_bound(m, pol, p));
    }
}

// ------------------------------------------------------------------ exec: bytes and lines

fn cat3(a: &[u8], b: &[u8], c: &[u8]) -> (r: Vec<u8>)
    ensures r@ == a@ + b@ + c@,
{
    let mut e = Vec::new();
    put(&mut e, a);
    put(&mut e, b);
    put(&mut e, c);
    proof { assert(e@ =~= a@ + b@ + c@); }
    e
}

fn ends_with(l: &Vec<u8>, p: &[u8]) -> (r: bool)
    ensures r == ends(l@, p@),
{
    if p.len() > l.len() { return false; }
    let t = sub(l.as_slice(), l.len() - p.len(), l.len());
    bytes_eq(t.as_slice(), p)
}

fn holds(l: &Vec<u8>, p: &[u8]) -> (r: bool)
    ensures r ==> within(l@, p@),
{
    if p.len() > l.len() { return false; }
    let mut j: usize = 0;
    while j <= l.len() - p.len()
        invariant p@.len() <= l@.len(), j <= l@.len() - p@.len() + 1,
        decreases l.len() - p.len() + 1 - j,
    {
        let t = sub(l.as_slice(), j, j + p.len());
        if bytes_eq(t.as_slice(), p) { return true; }
        if j == l.len() - p.len() { return false; }
        j += 1;
    }
    false
}

fn no_deg_x(l: &Vec<u8>, a: usize) -> (r: bool)
    ensures r ==> no_deg(l@, a as int),
{
    let mut j = a;
    while j < l.len() && l.len() - j >= 5
        invariant a <= j, forall|k: int| a <= k < j && k + 5 <= l@.len() ==> #[trigger] l@.subrange(k, k + 5) != b" deg="@,
        decreases l.len() - j,
    {
        let t = sub(l.as_slice(), j, j + 5);
        if bytes_eq(t.as_slice(), b" deg=") { return false; }
        j += 1;
    }
    true
}

fn keep_x(ls: &Vec<Vec<u8>>, p: &[u8]) -> (r: Vec<Vec<u8>>)
    ensures views(r@) == keep(views(ls@), p@),
{
    let ghost v = views(ls@);
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), v == views(ls@), views(out@) =~= keep(v.subrange(0, k as int), p@),
        decreases ls.len() - k,
    {
        proof { assert(v.subrange(0, k + 1).drop_last() =~= v.subrange(0, k as int)); assert(v[k as int] == ls@[k as int]@); }
        let ghost o = views(out@);
        if starts_pub(&ls[k], p) { out.push(copy(&ls[k])); proof { assert(views(out@) =~= o + seq![v[k as int]]); } }
        k += 1;
    }
    proof { assert(v.subrange(0, ls@.len() as int) =~= v); }
    out
}

fn strip_x(ls: &Vec<Vec<u8>>, p: &[u8]) -> (r: Vec<Vec<u8>>)
    ensures views(r@) == strip(views(ls@), p@),
{
    let ghost v = views(ls@);
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), v == views(ls@), views(out@) =~= strip(v.subrange(0, k as int), p@),
        decreases ls.len() - k,
    {
        proof { assert(v.subrange(0, k + 1).drop_last() =~= v.subrange(0, k as int)); assert(v[k as int] == ls@[k as int]@); }
        let ghost o = views(out@);
        if starts_pub(&ls[k], p) {
            out.push(sub(ls[k].as_slice(), p.len(), ls[k].len()));
            proof { assert(views(out@) =~= o + seq![v[k as int].subrange(p@.len() as int, v[k as int].len() as int)]); }
        }
        k += 1;
    }
    proof { assert(v.subrange(0, ls@.len() as int) =~= v); }
    out
}

/// `want` and `got` line by line; `Err` names the first difference.
fn same(what: &[u8], want: &Vec<Vec<u8>>, got: &Vec<Vec<u8>>) -> (r: Result<(), Vec<u8>>)
    ensures r is Ok ==> views(want@) == views(got@),
{
    let mut k: usize = 0;
    while k < want.len() && k < got.len()
        invariant k <= want@.len(), k <= got@.len(), forall|j: int| 0 <= j < k ==> #[trigger] want@[j]@ == got@[j]@,
        decreases want.len() - k,
    {
        if !bytes_eq(want[k].as_slice(), got[k].as_slice()) {
            let e = cat3(what, b": pinned: ", want[k].as_slice());
            return Err(cat3(e.as_slice(), b"\n  this run: ", got[k].as_slice()));
        }
        k += 1;
    }
    if k < want.len() { return Err(cat3(what, b": pinned, not in this run: ", want[k].as_slice())); }
    if k < got.len() { return Err(cat3(what, b": in this run, not pinned: ", got[k].as_slice())); }
    proof { assert(views(want@) =~= views(got@)); }
    Ok(())
}

fn first_start(ls: &Vec<Vec<u8>>, p: &[u8]) -> (r: Option<usize>)
    ensures r is None <==> none_starts(views(ls@), p@), r matches Some(k) ==> k < ls@.len() && starts(ls@[k as int]@, p@),
{
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), forall|j: int| 0 <= j < k ==> !starts(#[trigger] views(ls@)[j], p@),
        decreases ls.len() - k,
    {
        if starts_pub(&ls[k], p) { proof { assert(starts(views(ls@)[k as int], p@)); } return Some(k); }
        k += 1;
    }
    None
}

fn first_other(ls: &Vec<Vec<u8>>, p: &[u8]) -> (r: Option<usize>)
    ensures r is None <==> all_start(views(ls@), p@), r matches Some(k) ==> k < ls@.len(),
{
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), forall|j: int| 0 <= j < k && (#[trigger] views(ls@)[j]).len() > 0 ==> starts(views(ls@)[j], p@),
        decreases ls.len() - k,
    {
        if ls[k].len() > 0 && !starts_pub(&ls[k], p) { proof { assert(views(ls@)[k as int] == ls@[k as int]@); } return Some(k); }
        k += 1;
    }
    None
}

/// `ls` holds line `l`.
fn has_line(ls: &Vec<Vec<u8>>, l: &[u8]) -> (r: bool)
    ensures r == views(ls@).contains(l@),
{
    let r = has_exec(ls, l);
    proof {
        if r { let i = choose|i: int| 0 <= i < ls@.len() && (#[trigger] ls@[i])@ == l@; assert(views(ls@)[i] == l@); }
        if views(ls@).contains(l@) { let i = choose|i: int| 0 <= i < views(ls@).len() && views(ls@)[i] == l@; assert(ls@[i]@ == l@); }
    }
    r
}

fn subset_x(a: &Vec<Vec<u8>>, b: &Vec<Vec<u8>>, p: &[u8]) -> (r: bool)
    ensures r ==> subset(views(a@), views(b@), p@),
{
    let mut k: usize = 0;
    while k < a.len()
        invariant k <= a@.len(), forall|j: int| 0 <= j < k && starts(#[trigger] views(a@)[j], p@) ==> views(b@).contains(views(a@)[j]),
        decreases a.len() - k,
    {
        if starts_pub(&a[k], p) && !has_line(b, a[k].as_slice()) { return false; }
        k += 1;
    }
    true
}

fn count(ls: &Vec<Vec<u8>>, p: &[u8]) -> usize {
    let mut n: usize = 0;
    let mut k: usize = 0;
    while k < ls.len()
        invariant n <= k <= ls@.len(),
        decreases ls.len() - k,
    {
        if starts_pub(&ls[k], p) { n += 1; }
        k += 1;
    }
    n
}

// ------------------------------------------------------------------ exec: the tables

pub fn dump_name_x(i: usize) -> (r: &'static [u8])
    ensures r@ == dump_name(i as int),
{
    match i {
        0 => b"os-bin", 1 => b"byteq", 2 => b"crypto", 3 => b"h3", 4 => b"loader", 5 => b"os", 6 => b"quic", 7 => b"quictls",
        8 => b"shell", 9 => b"tls", _ => b"wire",
    }
}

pub fn text_name_x(i: usize) -> (r: &'static [u8])
    ensures r@ == text_name(i as int),
{
    match i {
        0 => b"manifest.txt", 1 => b"manifest-parsers.txt", 2 => b"cost-targets.txt", 3 => b"selftest.txt", 4 => b"taint.txt",
        5 => b"e9-crates.txt", 6 => b"expected-e9.txt", 7 => b"expected-labels.txt", 8 => b"expected-labels-glue.txt",
        9 => b"expected-cost.txt", 10 => b"expected-steps.txt", 11 => b"step-budget.txt", 12 => b"shipped/e9-run.txt",
        13 => b"glue/labels-crypto.txt", 14 => b"glue/labels-crypto-tls.txt", _ => b"crypto/labels-byteq.txt",
    }
}

/// The files `claim <root> <out>` reads, in order.
pub fn reads(root: &Vec<u8>, out: &Vec<u8>) -> (r: Vec<Vec<u8>>)
    ensures views(r@) == reads_spec(root@, out@),
{
    let mut v: Vec<Vec<u8>> = Vec::new();
    let mut i: usize = 0;
    while i < ND + NT
        invariant i <= ND + NT, v@.len() == i, forall|k: int| 0 <= k < i ==> (#[trigger] v@[k])@ == read_name(root@, out@, k),
        decreases ND + NT - i,
    {
        let f = if i < ND {
            let a = cat3(out.as_slice(), b"/shipped/mir-", dump_name_x(i));
            let r = cat3(a.as_slice(), b".json", b"");
            proof { assert(r@ =~= read_name(root@, out@, i as int)); }
            r
        } else if i < ND + 12 {
            cat3(root.as_slice(), b"/tools/ct-driver/", text_name_x(i - ND))
        } else {
            cat3(out.as_slice(), b"/", text_name_x(i - ND))
        };
        v.push(f);
        i += 1;
    }
    proof { assert(views(v@) =~= reads_spec(root@, out@)); }
    v
}

fn dq_x(q: usize) -> (r: usize)
    ensures r as int == dq(q as int), r < ND,
{
    match q { 0 | 10 => 2, 1 | 7 => 10, 2 | 8 => 3, 3 | 9 | 13 => 6, 4 | 11 => 9, 5 | 12 => 7, 15 | 16 => 1, _ => 4 }
}

fn sq_x(q: usize) -> (r: usize)
    ensures r as int == sq(q as int), r < NR,
{
    match q { 7 => 1, 8 => 2, 9 | 13 => 3, 11 => 4, 12 => 5, 14 => 6, 15 => 16, _ => 0 }
}

fn mq_x(t: &Vec<Vec<u8>>, q: usize) -> (r: Vec<Vec<u8>>)
    requires t@.len() == NT,
    ensures views(r@) == mq(views(t@), q as int),
{
    let mut v: Vec<Vec<u8>> = Vec::new();
    v.push(copy(&t[CM]));
    if q == 10 {
        v.push(copy(&t[LAB_BYTEQ]));
    } else if q != 0 {
        v.push(copy(&t[PM]));
        if q >= 7 && q < 15 {
            let k = if q < 10 { TARGETS } else if q == 12 { LAB_TLS } else { LAB_CRYPTO };
            v.push(copy(&t[k]));
        }
    }
    proof { assert(views(v@) =~= mq(views(t@), q as int)); }
    v
}


pub fn out_name_x(q: usize) -> (r: &'static [u8])
    ensures r@ == out_name(q as int),
{
    match q {
        0 => b"/crypto/selftest-crypto.txt", 1 => b"/parsers/selftest-wire.txt", 2 => b"/parsers/selftest-h3.txt",
        3 => b"/parsers/selftest-quic.txt", 4 => b"/glue/selftest-tls.txt", 5 => b"/glue/selftest-quictls.txt",
        6 => b"/glue/selftest-loader.txt", 7 => b"/parsers/cost-wire.txt", 8 => b"/parsers/cost-h3.txt", 9 => b"/parsers/cost-quic.txt",
        10 => b"/crypto/report-crypto.txt", 11 => b"/glue/report-tls.txt", 12 => b"/glue/report-quictls.txt",
        13 => b"/glue/report-quic.txt", 14 => b"/glue/report-loader.txt", 15 => b"/glue/report-byteq.txt",
        16 => b"/glue/selftest-byteq.txt", 17 => b"/shipped/e9.txt", _ => b"/taint.txt",
    }
}

// ------------------------------------------------------------------ exec: the runs

/// A report and its lines.
pub struct Rep {
    pub out: Vec<u8>,
    pub ls: Vec<Vec<u8>>,
}

pub open spec fn rep_wf(r: Rep) -> bool { views(r.ls@) == lines_of(r.out@) }

pub open spec fn outs(rs: Seq<Rep>) -> Seq<Seq<u8>> { rs.map_values(|r: Rep| r.out@) }

/// Reports `rs` are the table's, over `ds` and `t`.
pub open spec fn runs_ok(ds: Seq<Seq<u8>>, t: Seq<Seq<u8>>, rs: Seq<Rep>) -> bool {
    &&& ds.len() == ND && t.len() == NT
    &&& forall|q: int| 0 <= q < rs.len() ==> rep_wf(#[trigger] rs[q])
    &&& forall|q: int| 0 <= q < rs.len() && q < NR ==> report_of(ds[dq(q)], mq(t, q), (#[trigger] rs[q]).out@)
}

pub fn rep_new(out: Vec<u8>) -> (r: Rep)
    ensures rep_wf(r), r.out@ == out@,
{
    let ls = split_exec(out.as_slice(), 10u8);
    Rep { out, ls }
}

fn mode_x(t: &Vec<Vec<u8>>, q: usize) -> Mode
    requires t@.len() == NT,
{
    if q < 7 || q == BYTEQ_RUN { Mode::Selftest(copy(&t[VECTORS])) } else if q < 10 { Mode::Cost } else { Mode::Check }
}

fn named(q: usize, e: &[u8]) -> Vec<u8> {
    let kind: &[u8] = if q < 7 || q == BYTEQ_RUN { b"selftest " } else if q < 10 { b"cost " } else { b"check " };
    let h = cat3(kind, dump_name_x(dq_x(q)), b": ");
    cat(h.as_slice(), e)
}

/// Makes the reports of the table.
fn runs(ds: &Vec<Vec<u8>>, t: &Vec<Vec<u8>>, rs: &mut Vec<Rep>) -> (r: Result<(), Vec<u8>>)
    requires ds@.len() == ND, t@.len() == NT, old(rs)@.len() == 0,
    ensures r is Ok ==> final(rs)@.len() == NR && runs_ok(views(ds@), views(t@), final(rs)@),
{
    let mut q: usize = 0;
    while q < NR
        invariant q <= NR, rs@.len() == q, ds@.len() == ND, t@.len() == NT, runs_ok(views(ds@), views(t@), rs@),
        decreases NR - q,
    {
        let ms = mq_x(t, q);
        let mode = mode_x(t, q);
        let d = dq_x(q);
        let out = match pipeline(ds[d].as_slice(), &ms, &mode) { Ok(o) => o, Err(e) => { return Err(named(q, e.as_slice())); } };
        proof { lemma_report_of(ds@[d as int]@, ms@, mode, out@); }
        let ghost o = rs@;
        rs.push(rep_new(out));
        proof { assert forall|k: int| 0 <= k < q implies rs@[k] == o[k] by {} }
        q += 1;
    }
    Ok(())
}

proof fn lemma_report_of(d: Seq<u8>, ms: Seq<Vec<u8>>, mode: Mode, out: Seq<u8>)
    requires report_sound(d, ms, mode, out),
    ensures report_of(d, views(ms), out),
{
    let (j, m, pol, lines) = choose|j: Json, m: MirCrate, pol: Policy, lines: Seq<Seq<u8>>|
        print(j) == d && (forall|j2: Json| #[trigger] print(j2) == d ==> jeq(j2, j))
        && decode_crate(j, m) && policy_of(views(ms), pol) && out == lines.flatten()
        && (forall|k: int| 0 <= k < lines.len() ==> line_ok(m, pol, #[trigger] lines[k], lines))
        && decl_once(lines);
    assert(rep(d, views(ms), out, m, pol, lines));
}

// ------------------------------------------------------------------ exec: the coverage join

/// `ls` holds a line `pass <p> steps=<digits>` (`p` with no space).
fn passes(Ghost(d): Ghost<Seq<u8>>, Ghost(ms): Ghost<Seq<Seq<u8>>>, s: &Rep, p: &Vec<u8>) -> (r: bool)
    requires rep_wf(*s), report_of(d, ms, s.out@), nosp(p@), lits_ok(),
    ensures r ==> ran(d, ms, s.out@, p@),
{
    let pre = cat3(b"pass ", p.as_slice(), b" steps=");
    let mut k: usize = 0;
    while k < s.ls.len()
        invariant rep_wf(*s), report_of(d, ms, s.out@), nosp(p@), lits_ok(), pre@ == pass_pre(p@),
        decreases s.ls.len() - k,
    {
        let l = &s.ls[k];
        if starts_pub(l, pre.as_slice()) && all_digits(l.as_slice(), pre.len()) && !has_space(l.as_slice(), pre.len()) {
            proof {
                let r = l@.subrange(pre@.len() as int, l@.len() as int);
                assert(l@ =~= pass_pre(p@) + r) by {
                    assert forall|j: int| 0 <= j < pre@.len() implies l@[j] == pre@[j] by { assert(l@.subrange(0, pre@.len() as int)[j] == l@[j]); }
                }
                assert(views(s.ls@)[k as int] == l@);
                lemma_pass(d, ms, s.out@, p@, r);
            }
            return true;
        }
        k += 1;
    }
    false
}

fn nosp_x(p: &Vec<u8>) -> (r: bool)
    ensures r ==> nosp(p@),
{
    let r = !has_space(p.as_slice(), 0);
    proof { assert(p@.subrange(0, p@.len() as int) =~= p@); }
    r
}

/// Whether check `q` claims root `p`: 0 it does and a vector completes, 1 no `root <p> ok` line, 2 no vector.
fn root_x(Ghost(ds): Ghost<Seq<Seq<u8>>>, Ghost(t): Ghost<Seq<Seq<u8>>>, rs: &Vec<Rep>, q: usize, p: &Vec<u8>) -> (r: u8)
    requires runs_ok(ds, t, rs@), rs@.len() >= NR, CHECK <= q < CHECKS, lits_ok(), nosp(p@),
    ensures r == 0 ==> root_claimed(ds, t, outs(rs@), q as int, p@),
{
    let l = cat3(b"root ", p.as_slice(), b" ok");
    if !has_line(&rs[q].ls, l.as_slice()) { return 1; }
    let s = sq_x(q);
    proof {
        assert(rep_wf(rs@[q as int]) && rep_wf(rs@[s as int]));
        lemma_root(ds[dq(q as int)], mq(t, q as int), rs@[q as int].out@, p@);
        assert(dq(s as int) == dq(q as int));
    }
    if !passes(Ghost(ds[dq(q as int)]), Ghost(mq(t, s as int)), &rs[s], p) { return 2; }
    proof {
        assert(outs(rs@)[q as int] == rs@[q as int].out@ && outs(rs@)[s as int] == rs@[s as int].out@);
        reveal(root_claimed);
        reveal(cost_claimed);
    }
    0
}

/// Whether report `q` bounds cost root `p`: 0 it does and a vector completes, 1 no `bounded <p> ..` line, 2 no vector.
fn cost_x(Ghost(ds): Ghost<Seq<Seq<u8>>>, Ghost(t): Ghost<Seq<Seq<u8>>>, rs: &Vec<Rep>, q: usize, p: &Vec<u8>) -> (r: u8)
    requires runs_ok(ds, t, rs@), rs@.len() >= NR, 7 <= q < 10, lits_ok(), nosp(p@),
    ensures r == 0 ==> cost_claimed(ds, t, outs(rs@), q as int, p@),
{
    let pre = cat3(b"bounded ", p.as_slice(), b" deg=");
    let l = match first_start(&rs[q].ls, pre.as_slice()) { Some(k) => &rs[q].ls[k], None => { return 1; } };
    if p.len() > usize::MAX - 9 || !no_deg_x(l, 9 + p.len()) { return 1; }
    let s = sq_x(q);
    proof {
        assert(rep_wf(rs@[q as int]) && rep_wf(rs@[s as int]));
        let k = choose|k: int| 0 <= k < rs@[q as int].ls@.len() && rs@[q as int].ls@[k]@ == l@;
        assert(views(rs@[q as int].ls@)[k] == l@);
        lemma_bounded(ds[dq(q as int)], mq(t, q as int), rs@[q as int].out@, p@, l@);
        assert(dq(s as int) == dq(q as int));
    }
    if !passes(Ghost(ds[dq(q as int)]), Ghost(mq(t, s as int)), &rs[s], p) { return 2; }
    proof {
        assert(outs(rs@)[q as int] == rs@[q as int].out@ && outs(rs@)[s as int] == rs@[s as int].out@);
        reveal(root_claimed);
        reveal(cost_claimed);
    }
    0
}

/// The CT roots of one manifest.
fn roots_x(m: &Vec<u8>) -> (r: Result<Vec<Vec<u8>>, Vec<u8>>)
    ensures r matches Ok(v) ==> views(v@) == roots_in(m@) && v@.len() > 0,
{
    let mut ms: Vec<Vec<u8>> = Vec::new();
    ms.push(copy(m));
    let pol = parse_manifests(&ms)?;
    proof { assert(views(ms@) =~= seq![m@]); }
    if pol.roots.len() == 0 { return Err(cat(b"coverage: a manifest names no root", b"")); }
    Ok(pol.roots)
}

fn crypto_roots(Ghost(ds): Ghost<Seq<Seq<u8>>>, Ghost(t): Ghost<Seq<Seq<u8>>>, rs: &Vec<Rep>, a: &Vec<Vec<u8>>) -> (r: Result<(), Vec<u8>>)
    requires runs_ok(ds, t, rs@), rs@.len() >= NR, lits_ok(),
    ensures r is Ok ==> forall|j: int| 0 <= j < a@.len() ==> root_claimed(ds, t, outs(rs@), CHECK as int, #[trigger] views(a@)[j]),
{
    let mut k: usize = 0;
    while k < a.len()
        invariant k <= a@.len(), runs_ok(ds, t, rs@), rs@.len() >= NR, lits_ok(),
            forall|j: int| 0 <= j < k ==> root_claimed(ds, t, outs(rs@), CHECK as int, #[trigger] views(a@)[j]),
        decreases a.len() - k,
    {
        if !nosp_x(&a[k]) { return Err(cat(b"coverage: a root's path holds a space: ", a[k].as_slice())); }
        let c = root_x(Ghost(ds), Ghost(t), rs, CHECK, &a[k]);
        if c == 1 { return Err(cat(b"check crypto: no ok line for root ", a[k].as_slice())); }
        if c != 0 { return Err(cat(b"coverage crypto: no vector completes for root ", a[k].as_slice())); }
        k += 1;
    }
    Ok(())
}

fn glue_root(Ghost(ds): Ghost<Seq<Seq<u8>>>, Ghost(t): Ghost<Seq<Seq<u8>>>, rs: &Vec<Rep>, p: &Vec<u8>) -> (r: Result<(), Vec<u8>>)
    requires runs_ok(ds, t, rs@), rs@.len() >= NR, lits_ok(),
    ensures r is Ok ==> glue_claimed(ds, t, outs(rs@), p@),
{
    if !nosp_x(p) { return Err(cat(b"coverage: a root's path holds a space: ", p.as_slice())); }
    let mut q: usize = 11;
    while q < CHECKS
        invariant 11 <= q <= CHECKS, runs_ok(ds, t, rs@), rs@.len() >= NR, lits_ok(), nosp(p@),
        decreases CHECKS - q,
    {
        let c = root_x(Ghost(ds), Ghost(t), rs, q, p);
        if c == 0 { proof { reveal(glue_claimed); } return Ok(()); }
        if c == 2 { return Err(cat(b"coverage glue: no vector completes for root ", p.as_slice())); }
        q += 1;
    }
    Err(cat(b"glue: no ok line of any glue check for root ", p.as_slice()))
}

fn glue_roots(Ghost(ds): Ghost<Seq<Seq<u8>>>, Ghost(t): Ghost<Seq<Seq<u8>>>, rs: &Vec<Rep>, b: &Vec<Vec<u8>>) -> (r: Result<(), Vec<u8>>)
    requires runs_ok(ds, t, rs@), rs@.len() >= NR, lits_ok(),
    ensures r is Ok ==> forall|j: int| 0 <= j < b@.len() ==> glue_claimed(ds, t, outs(rs@), #[trigger] views(b@)[j]),
{
    let mut k: usize = 0;
    while k < b.len()
        invariant k <= b@.len(), runs_ok(ds, t, rs@), rs@.len() >= NR, lits_ok(),
            forall|j: int| 0 <= j < k ==> glue_claimed(ds, t, outs(rs@), #[trigger] views(b@)[j]),
        decreases b.len() - k,
    {
        glue_root(Ghost(ds), Ghost(t), rs, &b[k])?;
        k += 1;
    }
    Ok(())
}

/// Every CT root is claimed and covered. The counts: crypto's roots, the glue's.
fn cover_roots(ds: Ghost<Seq<Seq<u8>>>, t: &Vec<Vec<u8>>, rs: &Vec<Rep>) -> (r: Result<(usize, usize), Vec<u8>>)
    requires runs_ok(ds@, views(t@), rs@), rs@.len() >= NR, lits_ok(),
    ensures r is Ok ==> roots_ok(ds@, views(t@), outs(rs@)),
{
    let ghost tv = views(t@);
    proof { assert(tv[CM as int] == t@[CM as int]@ && tv[PM as int] == t@[PM as int]@ && t@.len() == NT); }
    let a = roots_x(&t[CM])?;
    let b = roots_x(&t[PM])?;
    crypto_roots(ds, Ghost(tv), rs, &a)?;
    glue_roots(ds, Ghost(tv), rs, &b)?;
    Ok((a.len(), b.len()))
}

/// The paths the targets file predicts bounded.
fn predicted_x(ls: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
    ensures forall|k: int, p: Seq<u8>| 0 <= k < ls@.len() && #[trigger] predicts(views(ls@)[k], p) ==> has(r@, p),
{
    let ghost v = views(ls@);
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), v == views(ls@), forall|j: int, p: Seq<u8>| 0 <= j < k && #[trigger] predicts(v[j], p) ==> has(out@, p),
        decreases ls.len() - k,
    {
        let ws = words_exec(ls[k].as_slice());
        let ghost o = out@;
        proof { assert(v[k as int] == ls@[k as int]@); assert(forall|z: int| 0 <= z < ws@.len() ==> views(ws@)[z] == ws@[z]@); }
        if ws.len() >= 5 && bytes_eq(ws[0].as_slice(), b"cost-root") && bytes_eq(ws[2].as_slice(), b"#")
            && bytes_eq(ws[3].as_slice(), b"predicted:") && starts_pub(&ws[4], b"bounded") {
            out.push(copy(&ws[1]));
            proof { assert(out@.last()@ == ws@[1]@); assert(has(out@, ws@[1]@)); }
        }
        proof {
            assert forall|p: Seq<u8>| has(o, p) implies has(out@, p) by {
                let z = choose|z: int| 0 <= z < o.len() && (#[trigger] o[z])@ == p;
                assert(out@[z]@ == p);
            }
        }
        k += 1;
    }
    out
}

/// Whether a cost report bounds `p` and a vector of it completes.
fn some_cost_x(Ghost(ds): Ghost<Seq<Seq<u8>>>, Ghost(t): Ghost<Seq<Seq<u8>>>, rs: &Vec<Rep>, p: &Vec<u8>) -> (r: bool)
    requires runs_ok(ds, t, rs@), rs@.len() >= NR, lits_ok(),
    ensures r ==> some_cost(ds, t, outs(rs@), p@),
{
    if !nosp_x(p) { return false; }
    let mut q: usize = 7;
    while q < 10
        invariant 7 <= q <= 10, runs_ok(ds, t, rs@), rs@.len() >= NR, lits_ok(), nosp(p@),
        decreases 10 - q,
    {
        if cost_x(Ghost(ds), Ghost(t), rs, q, p) == 0 { proof { reveal(some_cost); } return true; }
        q += 1;
    }
    false
}

/// Whether manifest `m` holds only lines of kind `kind`.
pub fn only_x(m: &Vec<u8>, kind: &[u8]) -> (r: bool)
    ensures r ==> only(m@, kind@),
{
    let mut ms: Vec<Vec<u8>> = Vec::new();
    ms.push(copy(m));
    let (es, _) = ents_exec(&ms);
    let ghost ev = es@.map_values(|e: Vec<Vec<u8>>| views(e@));
    proof { assert(views(ms@) =~= seq![m@]); assert(ev == all_ents(seq![m@])); }
    let mut k: usize = 0;
    while k < es.len()
        invariant k <= es@.len(), ev == es@.map_values(|e: Vec<Vec<u8>>| views(e@)), forall|i: int| 0 <= i < es@.len() ==> (#[trigger] es@[i])@.len() > 0,
            forall|j: int| 0 <= j < k ==> (#[trigger] ev[j])[0] == kind@,
        decreases es.len() - k,
    {
        proof { assert(es@[k as int]@.len() > 0); assert(ev[k as int] == views(es@[k as int]@)); }
        if !bytes_eq(es[k][0].as_slice(), kind) { return false; }
        k += 1;
    }
    true
}

/// The cost roots of the targets file.
fn targets_x(m: &Vec<u8>) -> (r: Result<Vec<Vec<u8>>, Vec<u8>>)
    ensures r matches Ok(v) ==> views(v@) == paths_of(all_ents(seq![m@]), b"cost-root"@) && v@.len() == COST_ROOTS && only(m@, b"cost-root"@),
{
    if !only_x(m, b"cost-root") { return Err(cat(b"cost-targets.txt holds a line that is not a cost-root line", b"")); }
    let mut ms: Vec<Vec<u8>> = Vec::new();
    ms.push(copy(m));
    let pol = parse_manifests(&ms)?;
    proof { assert(views(ms@) =~= seq![m@]); }
    if pol.cost_roots.len() != COST_ROOTS { return Err(cat(b"cost targets: the pre-registered denominator is 37 roots", b"")); }
    Ok(pol.cost_roots)
}

/// Whether one verdict of the cost reports is `p`'s, and whether it is `bounded`.
fn verdicts_x(rs: &Vec<Rep>, p: &Vec<u8>) -> (r: (bool, bool))
    requires rs@.len() >= NR, forall|q: int| 0 <= q < rs@.len() ==> rep_wf(#[trigger] rs@[q]),
    ensures r.0 ==> verdicts(outs(rs@), p@, 10) == 1,
{
    let (none, bounded) = (cat3(b"none ", p.as_slice(), b" "), cat3(b"bounded ", p.as_slice(), b" deg="));
    let ghost os = outs(rs@);
    let mut q: usize = 7;
    let mut seen: usize = 0;
    let mut hit = false;
    while q < 10
        invariant 7 <= q <= 10, seen <= 2 * (q - 7), rs@.len() >= NR, forall|z: int| 0 <= z < rs@.len() ==> rep_wf(#[trigger] rs@[z]),
            os == outs(rs@), none@ == none_pre(p@), bounded@ == bounded_pre(p@), seen == verdicts(os, p@, q as int),
        decreases 10 - q,
    {
        proof { assert(rep_wf(rs@[q as int])); assert(os[q as int] == rs@[q as int].out@); }
        if first_start(&rs[q].ls, bounded.as_slice()).is_some() { hit = true; seen += 1; }
        if first_start(&rs[q].ls, none.as_slice()).is_some() { seen += 1; }
        q += 1;
    }
    (seen == 1, hit)
}

/// Every one of `roots` has one verdict. The number bounded.
fn one_each(rs: &Vec<Rep>, roots: &Vec<Vec<u8>>) -> (r: Result<usize, Vec<u8>>)
    requires rs@.len() >= NR, forall|q: int| 0 <= q < rs@.len() ==> rep_wf(#[trigger] rs@[q]),
    ensures r is Ok ==> forall|k: int| 0 <= k < roots@.len() ==> verdicts(outs(rs@), #[trigger] views(roots@)[k], 10) == 1,
{
    let mut n: usize = 0;
    let mut k: usize = 0;
    while k < roots.len()
        invariant n <= k <= roots@.len(), rs@.len() >= NR, forall|q: int| 0 <= q < rs@.len() ==> rep_wf(#[trigger] rs@[q]),
            forall|j: int| 0 <= j < k ==> verdicts(outs(rs@), #[trigger] views(roots@)[j], 10) == 1,
        decreases roots.len() - k,
    {
        let (one, hit) = verdicts_x(rs, &roots[k]);
        if !one { return Err(cat(b"cost-root without exactly one verdict: ", roots[k].as_slice())); }
        if hit { n += 1; }
        k += 1;
    }
    Ok(n)
}

/// `bounded` line `l` of cost report `q` is covered.
fn cover_line(Ghost(ds): Ghost<Seq<Seq<u8>>>, Ghost(t): Ghost<Seq<Seq<u8>>>, rs: &Vec<Rep>, roots: &Vec<Vec<u8>>, q: usize, l: &Vec<u8>) -> (r: Result<(), Vec<u8>>)
    requires runs_ok(ds, t, rs@), rs@.len() >= NR, lits_ok(), 7 <= q < 10, views(roots@) == cost_roots(t),
    ensures r is Ok ==> line_covered(ds, t, outs(rs@), q as int, l@),
{
    let ws = words_exec(l.as_slice());
    if ws.len() < 2 { return Err(cat(b"coverage: a bounded line names no path: ", l.as_slice())); }
    let p = &ws[1];
    let pre = cat3(b"bounded ", p.as_slice(), b" deg=");
    if !has_line(roots, p.as_slice()) || !nosp_x(p) || !starts_pub(l, pre.as_slice()) {
        return Err(cat(b"coverage: a bounded line names no cost root of cost-targets.txt: ", l.as_slice()));
    }
    if cost_x(Ghost(ds), Ghost(t), rs, q, p) != 0 { return Err(cat(b"coverage parsers: no vector completes for cost root ", p.as_slice())); }
    proof {
        reveal(line_covered);
        assert(cost_claimed(ds, t, outs(rs@), q as int, p@));
        assert(cost_roots(t).contains(p@) && starts(l@, bounded_pre(p@)));
    }
    Ok(())
}

/// Every `bounded` line of cost report `q` is covered.
fn cover_report(Ghost(ds): Ghost<Seq<Seq<u8>>>, Ghost(t): Ghost<Seq<Seq<u8>>>, rs: &Vec<Rep>, roots: &Vec<Vec<u8>>, q: usize) -> (r: Result<(), Vec<u8>>)
    requires runs_ok(ds, t, rs@), rs@.len() >= NR, lits_ok(), 7 <= q < 10, views(roots@) == cost_roots(t),
    ensures r is Ok ==> forall|k: int| 0 <= k < lines_of(outs(rs@)[q as int]).len() && starts(#[trigger] lines_of(outs(rs@)[q as int])[k], b"bounded "@)
        ==> line_covered(ds, t, outs(rs@), q as int, lines_of(outs(rs@)[q as int])[k]),
{
    let ls = &rs[q].ls;
    let ghost lv = lines_of(outs(rs@)[q as int]);
    proof { assert(rep_wf(rs@[q as int])); assert(outs(rs@)[q as int] == rs@[q as int].out@); assert(lv == views(ls@)); }
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), lv == views(ls@), runs_ok(ds, t, rs@), rs@.len() >= NR, lits_ok(), 7 <= q < 10, views(roots@) == cost_roots(t),
            forall|j: int| 0 <= j < k && starts(#[trigger] lv[j], b"bounded "@) ==> line_covered(ds, t, outs(rs@), q as int, lv[j]),
        decreases ls.len() - k,
    {
        proof { assert(lv[k as int] == ls@[k as int]@); }
        if starts_pub(&ls[k], b"bounded ") { cover_line(Ghost(ds), Ghost(t), rs, roots, q, &ls[k])?; }
        k += 1;
    }
    Ok(())
}

/// The verdicts equal `expected-cost.txt`'s.
fn cost_pins(t: &Vec<Vec<u8>>, rs: &Vec<Rep>) -> (r: Result<(), Vec<u8>>)
    requires t@.len() == NT, rs@.len() >= NR, forall|q: int| 0 <= q < rs@.len() ==> rep_wf(#[trigger] rs@[q]),
    ensures r is Ok ==> cost_pinned(views(t@), outs(rs@)),
{
    let ghost os = outs(rs@);
    proof {
        assert(rep_wf(rs@[7]) && rep_wf(rs@[8]) && rep_wf(rs@[9]));
        assert(os[7] == rs@[7].out@ && os[8] == rs@[8].out@ && os[9] == rs@[9].out@);
        assert(views(t@)[COST_PIN as int] == t@[COST_PIN as int]@);
    }
    let got = texts_x(&rs[7].ls, &rs[8].ls, &rs[9].ls);
    let want = full_x(&split_exec(t[COST_PIN].as_slice(), 10u8));
    same(b"cost verdicts, tools/ct-driver/expected-cost.txt", &want, &got)
}

fn predicted_ok(Ghost(ds): Ghost<Seq<Seq<u8>>>, Ghost(t): Ghost<Seq<Seq<u8>>>, rs: &Vec<Rep>, ps: &Vec<Vec<u8>>) -> (r: Result<(), Vec<u8>>)
    requires runs_ok(ds, t, rs@), rs@.len() >= NR, lits_ok(),
    ensures r is Ok ==> forall|j: int| 0 <= j < ps@.len() ==> some_cost(ds, t, outs(rs@), (#[trigger] ps@[j])@),
{
    let mut k: usize = 0;
    while k < ps.len()
        invariant k <= ps@.len(), runs_ok(ds, t, rs@), rs@.len() >= NR, lits_ok(),
            forall|j: int| 0 <= j < k ==> some_cost(ds, t, outs(rs@), (#[trigger] ps@[j])@),
        decreases ps.len() - k,
    {
        if !some_cost_x(Ghost(ds), Ghost(t), rs, &ps[k]) { return Err(cat(b"lost a bound the targets file predicts: ", ps[k].as_slice())); }
        k += 1;
    }
    Ok(())
}

/// Every cost root has a verdict; a bounded one has a vector that completes; every one the targets file predicts is
/// bounded; the verdicts equal `expected-cost.txt`. The counts: bounded, all.
fn cover_costs(ds: Ghost<Seq<Seq<u8>>>, t: &Vec<Vec<u8>>, rs: &Vec<Rep>) -> (r: Result<(usize, usize), Vec<u8>>)
    requires runs_ok(ds@, views(t@), rs@), rs@.len() >= NR, lits_ok(),
    ensures r is Ok ==> costs_ok(ds@, views(t@), outs(rs@)),
{
    let ghost tv = views(t@);
    proof { assert(tv[TARGETS as int] == t@[TARGETS as int]@ && t@.len() == NT); }
    let roots = targets_x(&t[TARGETS])?;
    let n = one_each(rs, &roots)?;
    cover_report(ds, Ghost(tv), rs, &roots, 7)?;
    cover_report(ds, Ghost(tv), rs, &roots, 8)?;
    cover_report(ds, Ghost(tv), rs, &roots, 9)?;
    cost_pins(t, rs)?;
    let tl = split_exec(t[TARGETS].as_slice(), 10u8);
    let ps = predicted_x(&tl);
    predicted_ok(ds, Ghost(tv), rs, &ps)?;
    proof {
        let sl = split(tv[TARGETS as int], 10u8);
        assert(views(tl@) == sl && tl@.len() == sl.len());
        assert forall|k: int, p: Seq<u8>| 0 <= k < sl.len() && #[trigger] predicts(sl[k], p) implies some_cost(ds@, tv, outs(rs@), p) by {
            assert(has(ps@, p));
            let j = choose|j: int| 0 <= j < ps@.len() && (#[trigger] ps@[j])@ == p;
            assert(ps@[j]@ == p);
        }
    }
    Ok((n, roots.len()))
}

// ------------------------------------------------------------------ exec: the pins

/// Selftest `ls` of run `c` against its pins (`steps_ok`). The number of vectors.
pub fn steps_x(c: &[u8], ls: &Vec<Vec<u8>>, steps: &Vec<u8>, budget: &Vec<u8>, vectors: &Vec<u8>) -> (r: Result<usize, Vec<u8>>)
    ensures r is Ok ==> steps_ok(c@, views(ls@), steps@, budget@, vectors@),
{
    let what = cat(b"selftest ", c);
    if let Some(k) = first_other(ls, b"pass ") { return Err(cat3(what.as_slice(), b": a vector failed: ", ls[k].as_slice())); }
    let (pre, vp) = (cat3(c, b" ", b""), cat3(c, b"::", b""));
    let want = strip_x(&split_exec(steps.as_slice(), 10u8), pre.as_slice());
    if want.len() == 0 { return Err(cat(what.as_slice(), b": expected-steps.txt has no line of this run")); }
    let got = keep_x(ls, b"pass ");
    let w = cat(what.as_slice(), b", tools/ct-driver/expected-steps.txt");
    same(w.as_slice(), &want, &got)?;
    let sum = match total_x(&got) { Ok(n) => n, Err(l) => { return Err(cat3(what.as_slice(), b": malformed pass line, or the steps overflow: ", l.as_slice())); } };
    if !pinned_total_x(&split_exec(budget.as_slice(), 10u8), c, sum) {
        let d = dec(sum);
        return Err(cat3(what.as_slice(), b": step-budget.txt does not pin this run's total, which is ", d.as_slice()));
    }
    let vs = keep_x(&split_exec(vectors.as_slice(), 10u8), vp.as_slice());
    proof {
        assert(views(vs@).len() == vs@.len() && views(got@).len() == got@.len());
        assert(pre@ =~= c@ + b" "@ && vp@ =~= c@ + b"::"@);
        assert(views(got@) == keep(views(ls@), b"pass "@));
        assert(views(got@) == strip(lines_of(steps@), c@ + b" "@));
        assert(pinned_total(lines_of(budget@), c@, sum as nat));
        assert(views(vs@) == keep(lines_of(vectors@), c@ + b"::"@));
    }
    if vs.len() != got.len() { return Err(cat(what.as_slice(), b": not one pass line per vector of selftest.txt")); }
    Ok(got.len())
}

/// A CT check's lines `ls` against its pin `want`: no reject, the `checked` lines as pinned, and no declassify site that
/// crypto's report `cr` does not hold.
pub fn labels_x(c: &[u8], ls: &Vec<Vec<u8>>, want: &Vec<Vec<u8>>, cr: &Vec<Vec<u8>>) -> (r: Result<(), Vec<u8>>)
    ensures r is Ok ==> none_starts(views(ls@), b"reject "@) && keep(views(ls@), b"checked "@) == views(want@)
        && subset(views(ls@), views(cr@), b"declassify "@),
{
    let what = cat(b"check ", c);
    if let Some(k) = first_start(ls, b"reject ") { return Err(cat3(what.as_slice(), b": ", ls[k].as_slice())); }
    let got = keep_x(ls, b"checked ");
    let w = cat(what.as_slice(), b", the pinned labels");
    same(w.as_slice(), want, &got)?;
    if !subset_x(ls, cr, b"declassify ") { return Err(cat(what.as_slice(), b": a declassify site crypto's report does not hold")); }
    Ok(())
}

/// Selftest `q` against its pins, and its summary line.
fn steps_q(Ghost(ds): Ghost<Seq<Seq<u8>>>, t: &Vec<Vec<u8>>, rs: &Vec<Rep>, q: usize, say: &mut Vec<u8>) -> (r: Result<(), Vec<u8>>)
    requires runs_ok(ds, views(t@), rs@), rs@.len() >= NR, q < NR,
    ensures r is Ok ==> steps_pinned(views(t@), outs(rs@), q as int),
{
    let ghost (tv, os) = (views(t@), outs(rs@));
    proof { assert(t@.len() == NT); assert(forall|i: int| 0 <= i < NT ==> tv[i] == t@[i]@); }
    let c = dump_name_x(dq_x(q));
    proof { assert(rep_wf(rs@[q as int])); assert(os[q as int] == rs@[q as int].out@); }
    let n = steps_x(c, &rs[q].ls, &t[STEPS], &t[BUDGET], &t[VECTORS])?;
    let m = dec(n as u64);
    put(say, b"ct-check: selftest "); put(say, c); put(say, b" "); put(say, m.as_slice()); put(say, b"/"); put(say, m.as_slice()); put(say, b"\n");
    Ok(())
}

fn pins(Ghost(ds): Ghost<Seq<Seq<u8>>>, t: &Vec<Vec<u8>>, rs: &Vec<Rep>, say: &mut Vec<u8>) -> (r: Result<(), Vec<u8>>)
    requires runs_ok(ds, views(t@), rs@), rs@.len() >= NR,
    ensures r is Ok ==> (forall|q: int| is_run(q) ==> #[trigger] steps_pinned(views(t@), outs(rs@), q))
        && (forall|q: int| CHECK <= q < CHECKS ==> #[trigger] labels_pinned(views(t@), outs(rs@), q)),
{
    let ghost (tv, os) = (views(t@), outs(rs@));
    proof { assert(t@.len() == NT); assert(forall|i: int| 0 <= i < NT ==> tv[i] == t@[i]@); }
    let mut q: usize = 0;
    while q < 7
        invariant q <= 7, runs_ok(ds, tv, rs@), rs@.len() >= NR, os == outs(rs@), tv == views(t@),
            forall|z: int| 0 <= z < q ==> #[trigger] steps_pinned(tv, os, z),
        decreases 7 - q,
    {
        steps_q(Ghost(ds), t, rs, q, say)?;
        q += 1;
    }
    steps_q(Ghost(ds), t, rs, BYTEQ_RUN, say)?;
    let mut q: usize = CHECK;
    while q < CHECKS
        invariant CHECK <= q <= CHECKS, runs_ok(ds, tv, rs@), rs@.len() >= NR, os == outs(rs@), t@.len() == NT, tv == views(t@),
            forall|z: int| is_run(z) ==> #[trigger] steps_pinned(tv, os, z),
            forall|z: int| CHECK <= z < q ==> #[trigger] labels_pinned(tv, os, z),
        decreases CHECKS - q,
    {
        let c = dump_name_x(dq_x(q));
        let want = if q == CHECK { keep_x(&split_exec(t[LABELS].as_slice(), 10u8), b"checked ") } else {
            let pre = cat3(c, b" ", b"");
            proof { assert(pre@ =~= c@ + b" "@); }
            strip_x(&split_exec(t[LABELS_GLUE].as_slice(), 10u8), pre.as_slice())
        };
        proof {
            assert(rep_wf(rs@[q as int]) && rep_wf(rs@[CHECK as int]));
            assert(os[q as int] == rs@[q as int].out@ && os[CHECK as int] == rs@[CHECK as int].out@);
        }
        labels_x(c, &rs[q].ls, &want, &rs[CHECK].ls)?;
        proof { assert(labels_pinned(tv, os, q as int)); }
        q += 1;
    }
    Ok(())
}

// ------------------------------------------------------------------ exec: E9 and the secret-reach check

fn culprit_x(l: &Vec<u8>) -> (r: bool)
    ensures r == culprit(l@),
{
    l.len() > 0 && (!ends_with(l, b" ok") || starts_pub(l, b"e9-entry "))
}

fn covers_x(ls: &Vec<Vec<u8>>, c: &[u8]) -> (r: bool)
    ensures r ==> e9_covers(views(ls@), c@),
{
    let (a, b) = (cat3(b"e9 ", c, b"::"), cat3(b"e9 <", c, b"::"));
    let mut k: usize = 0;
    while k < ls.len()
        invariant a@ == b"e9 "@ + c@ + b"::"@, b@ == b"e9 <"@ + c@ + b"::"@,
        decreases ls.len() - k,
    {
        if ends_with(&ls[k], b" ok") && (starts_pub(&ls[k], a.as_slice()) || starts_pub(&ls[k], b.as_slice())) {
            proof { assert(views(ls@)[k as int] == ls@[k as int]@); }
            return true;
        }
        k += 1;
    }
    false
}

/// E9's report `ls` against its pin `pin`.
pub fn e9_pins_x(ls: &Vec<Vec<u8>>, pin: &Vec<Vec<u8>>, all: bool) -> (r: Result<(), Vec<u8>>)
    ensures r is Ok ==> {
        let (l, p) = (views(ls@), views(pin@));
        &&& forall|k: int| 0 <= k < l.len() && culprit(#[trigger] l[k]) ==> p.contains(l[k])
        &&& forall|k: int| 0 <= k < p.len() && (#[trigger] p[k]).len() > 0 ==> l.contains(p[k])
        &&& all_start(p, b"e9-entry "@) == all
        &&& forall|i: int| 1 <= i < ND && i != 5 ==> e9_covers(l, #[trigger] dump_name(i))
    },
{
    let ghost (l, p) = (views(ls@), views(pin@));
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), l == views(ls@), p == views(pin@), forall|j: int| 0 <= j < k && culprit(#[trigger] l[j]) ==> p.contains(l[j]),
        decreases ls.len() - k,
    {
        if culprit_x(&ls[k]) && !has_line(pin, ls[k].as_slice()) { return Err(cat(b"e9: a line expected-e9.txt does not pin: ", ls[k].as_slice())); }
        k += 1;
    }
    let mut k: usize = 0;
    while k < pin.len()
        invariant k <= pin@.len(), l == views(ls@), p == views(pin@), forall|j: int| 0 <= j < k && (#[trigger] p[j]).len() > 0 ==> l.contains(p[j]),
        decreases pin.len() - k,
    {
        if pin[k].len() > 0 && !(culprit_x(&pin[k]) && has_line(ls, pin[k].as_slice())) {
            return Err(cat(b"e9: expected-e9.txt pins a line that is no culprit of this run: ", pin[k].as_slice()));
        }
        k += 1;
    }
    let entries = first_other(pin, b"e9-entry ").is_none();
    if entries != all { return Err(cat(b"e9: the report's verdict is not the one expected-e9.txt pins", b"")); }
    let mut i: usize = 1;
    while i < ND
        invariant 1 <= i <= ND, l == views(ls@), forall|z: int| 1 <= z < i && z != 5 ==> e9_covers(l, #[trigger] dump_name(z)),
        decreases ND - i,
    {
        if i != 5 && !covers_x(ls, dump_name_x(i)) { return Err(cat(b"e9: no ok root in crate ", dump_name_x(i))); }
        i += 1;
    }
    Ok(())
}

pub fn os_seen(ls: &Vec<Vec<u8>>) -> (r: bool)
    ensures r ==> os_read(views(ls@)),
{
    let mut k: usize = 0;
    let mut a = false;
    while k < ls.len()
        invariant a ==> exists|j: int| 0 <= j < views(ls@).len() && starts(#[trigger] views(ls@)[j], b"e9 "@) && within(views(ls@)[j], b"os::"@),
        decreases ls.len() - k,
    {
        if starts_pub(&ls[k], b"e9 ") && holds(&ls[k], b"os::") { proof { assert(views(ls@)[k as int] == ls@[k as int]@); } a = true; }
        k += 1;
    }
    a && first_start(ls, b"e9-entry os::main ").is_some()
}

/// The `e9 .. ok` lines.
fn count_ok(ls: &Vec<Vec<u8>>) -> usize {
    let mut n: usize = 0;
    let mut k: usize = 0;
    while k < ls.len()
        invariant n <= k <= ls@.len(),
        decreases ls.len() - k,
    {
        if starts_pub(&ls[k], b"e9 ") && ends_with(&ls[k], b" ok") { n += 1; }
        k += 1;
    }
    n
}

pub fn e9_man(man: &Vec<u8>, run: &Vec<u8>) -> (r: Result<(), Vec<u8>>)
    ensures r is Ok ==> run_manifest(man@, run@),
{
    if first_start(&split_exec(man.as_slice(), 10u8), b"verus-args").is_some() { return Err(cat(b"e9: tools/ct-driver/e9-crates.txt holds a verus-args line", b"")); }
    if !starts_pub(run, man.as_slice()) { return Err(cat(b"e9: the run manifest does not start with tools/ct-driver/e9-crates.txt", b"")); }
    let rest = sub(run.as_slice(), man.len(), run.len());
    if first_other(&split_exec(rest.as_slice(), 10u8), b"verus-args ").is_some() {
        return Err(cat(b"e9: the run manifest adds a line that is no verus-args record", b""));
    }
    Ok(())
}

fn e9_x(ds: &Vec<Vec<u8>>, t: &Vec<Vec<u8>>, rs: &mut Vec<Rep>, say: &mut Vec<u8>) -> (r: Result<(), Vec<u8>>)
    requires ds@.len() == ND, t@.len() == NT, runs_ok(views(ds@), views(t@), old(rs)@), old(rs)@.len() == NR,
    ensures r is Ok ==> runs_ok(views(ds@), views(t@), final(rs)@) && final(rs)@.len() == NR + 1
        && outs(final(rs)@).subrange(0, NR as int) == outs(old(rs)@)
        && exists|all: bool| #[trigger] e9_report_sound(views(ds@), t@[E9_RUN as int]@, final(rs)@[NR as int].out@, all)
            && e9_pinned(views(t@), final(rs)@[NR as int].out@, all),
        r is Ok ==> run_manifest(t@[E9_CRATES as int]@, t@[E9_RUN as int]@),
{
    e9_man(&t[E9_CRATES], &t[E9_RUN])?;
    let (out, all) = e9_pipeline(ds, t[E9_RUN].as_slice())?;
    let ghost o = rs@;
    rs.push(rep_new(out));
    proof {
        assert forall|k: int| 0 <= k < NR implies rs@[k] == o[k] by {}
        assert(outs(rs@).subrange(0, NR as int) =~= outs(o));
    }
    let pin = split_exec(t[E9_PIN].as_slice(), 10u8);
    e9_pins_x(&rs[NR].ls, &pin, all)?;
    if !os_seen(&rs[NR].ls) { return Err(cat(b"e9: no os line or no e9-entry line for os::main", b"")); }
    proof {
        assert(rep_wf(rs@[NR as int]));
        assert(views(t@)[E9_PIN as int] == t@[E9_PIN as int]@);
        assert(e9_pinned(views(t@), rs@[NR as int].out@, all));
    }
    let n = dec(count_ok(&rs[NR].ls) as u64);
    let c = dec(full_x(&pin).len() as u64);
    put(say, b"ct-check: e9 real tree "); put(say, n.as_slice()); put(say, b" roots ok, "); put(say, c.as_slice()); put(say, b" culprit lines (pinned)\n");
    Ok(())
}

fn taint_x(ds: &Vec<Vec<u8>>, t: &Vec<Vec<u8>>, rs: &mut Vec<Rep>, say: &mut Vec<u8>) -> (r: Result<(), Vec<u8>>)
    requires ds@.len() == ND, t@.len() == NT, runs_ok(views(ds@), views(t@), old(rs)@), old(rs)@.len() == NR + 1,
    ensures r is Ok ==> final(rs)@.len() == NR + 2 && outs(final(rs)@).subrange(0, NR + 1) == outs(old(rs)@)
        && taint_sound(views(ds@), t@[TAINT as int]@, seq![t@[CM as int]@, t@[PM as int]@], true),
{
    let ms = mq_x(t, 1);
    proof { assert(views(ms@) =~= seq![t@[CM as int]@, t@[PM as int]@]); }
    let (out, ok) = taint_pipeline(ds, t[TAINT].as_slice(), &ms)?;
    let ghost o = rs@;
    rs.push(rep_new(out));
    proof { assert(outs(rs@).subrange(0, NR + 1) =~= outs(o)); }
    let ls = &rs[NR + 1].ls;
    if !ok {
        let mut e = cat(b"taint: the secret reaches fns that are neither roots nor excluded, or taint.txt is stale:", b"");
        let mut k: usize = 0;
        while k < ls.len()
            decreases ls.len() - k,
        {
            if ls[k].len() > 0 && !starts_pub(&ls[k], b"reach ") { put(&mut e, b"\n  "); put(&mut e, ls[k].as_slice()); }
            k += 1;
        }
        return Err(e);
    }
    let full = full_x(ls);
    if full.len() > 0 {
        let l = &full[full.len() - 1];
        let s = if starts_pub(l, b"taint: ") && l.len() >= 7 { sub(l.as_slice(), 7, l.len()) } else { copy(l) };
        put(say, b"ct-check: taint ok ("); put(say, s.as_slice()); put(say, b")\n");
    }
    Ok(())
}

// ------------------------------------------------------------------ the call

fn say_n(say: &mut Vec<u8>, a: &[u8], n: usize, b: &[u8]) {
    let d = dec(n as u64);
    put(say, a); put(say, d.as_slice()); put(say, b);
}

/// Makes reports `0..NR` and decides their claims.
fn claim_runs(ds: &Vec<Vec<u8>>, t: &Vec<Vec<u8>>, rs: &mut Vec<Rep>, say: &mut Vec<u8>) -> (r: Result<(), Vec<u8>>)
    requires ds@.len() == ND, t@.len() == NT, old(rs)@.len() == 0, lits_ok(),
    ensures r is Ok ==> final(rs)@.len() == NR && runs_ok(views(ds@), views(t@), final(rs)@) && runs_claimed(views(ds@), views(t@), outs(final(rs)@)),
{
    let ghost (dv, tv) = (views(ds@), views(t@));
    runs(ds, t, rs)?;
    pins(Ghost(dv), t, rs, say)?;
    let (a, g) = cover_roots(Ghost(dv), t, rs)?;
    let (n, nt) = cover_costs(Ghost(dv), t, rs)?;
    say_runs(rs, say, a, g, n, nt);
    proof {
        let os = outs(rs@);
        assert forall|q: int| 0 <= q < NR implies report_of(dv[dq(q)], mq(tv, q), #[trigger] os[q]) by { assert(os[q] == rs@[q].out@); }
        assert(runs_claimed(dv, tv, os));
    }
    Ok(())
}

/// The summary lines of reports `0..NR`.
fn say_runs(rs: &Vec<Rep>, say: &mut Vec<u8>, a: usize, g: usize, n: usize, nt: usize)
    requires rs@.len() >= NR,
{
    say_n(say, b"ct-check: cost ", n, b"/"); say_n(say, b"", nt, b" bounded\n");
    say_n(say, b"ct-check: crypto ok (", count(&rs[CHECK].ls, b"checked "), b" fns, ");
    say_n(say, b"", a, b" roots, "); say_n(say, b"", count(&rs[CHECK].ls, b"declassify "), b" declassify)\n");
    say_n(say, b"ct-check: glue ok (", g, b" roots: tls, quictls, quic, loader, byteq)\n");
    say_n(say, b"ct-check: done roots ", a, b"/"); say_n(say, b"", a, b", bounded "); say_n(say, b"", n, b"/"); say_n(say, b"", n, b", glue ");
    say_n(say, b"", g, b"/"); say_n(say, b"", g, b"\n");
}

/// The parts of `claim_ok`: `o0`, `o1`, `os` the reports after the runs, after E9 and at the end.
proof fn lemma_claim(ds: Seq<Seq<u8>>, t: Seq<Seq<u8>>, o0: Seq<Seq<u8>>, o1: Seq<Seq<u8>>, os: Seq<Seq<u8>>)
    requires ds.len() == ND, t.len() == NT, o0.len() == NR, o1.len() == NR + 1, os.len() == NR + 2,
        o1.subrange(0, NR as int) == o0, os.subrange(0, NR + 1) == o1, runs_claimed(ds, t, o0),
        only(t[LAB_CRYPTO as int], b"label"@) && only(t[LAB_TLS as int], b"label"@) && only(t[LAB_BYTEQ as int], b"label"@),
        run_manifest(t[E9_CRATES as int], t[E9_RUN as int]),
        exists|all: bool| #[trigger] e9_report_sound(ds, t[E9_RUN as int], o1[NR as int], all) && e9_pinned(t, o1[NR as int], all),
        taint_sound(ds, t[TAINT as int], seq![t[CM as int], t[PM as int]], true),
    ensures claim_ok(ds, t, os),
{
    assert(os.subrange(0, NR as int) =~= os.subrange(0, NR + 1).subrange(0, NR as int));
    assert(os[NR as int] == os.subrange(0, NR + 1)[NR as int]);
}

/// Decides every claim over dumps `ds` and texts `t`; `rs` takes the reports, `say` the summary.
fn claim(ds: &Vec<Vec<u8>>, t: &Vec<Vec<u8>>, rs: &mut Vec<Rep>, say: &mut Vec<u8>) -> (r: Result<(), Vec<u8>>)
    requires ds@.len() == ND, t@.len() == NT, old(rs)@.len() == 0,
    ensures r is Ok ==> claim_ok(views(ds@), views(t@), outs(final(rs)@)),
{
    if !lits() { return Err(cat(b"claim: literals", b"")); }
    if !only_x(&t[LAB_CRYPTO], b"label") || !only_x(&t[LAB_TLS], b"label") || !only_x(&t[LAB_BYTEQ], b"label") {
        return Err(cat(b"claim: a generated label file holds a line that is not a label line", b""));
    }
    claim_runs(ds, t, rs, say)?;
    let ghost o0 = outs(rs@);
    e9_x(ds, t, rs, say)?;
    let ghost o1 = outs(rs@);
    proof { assert(o1[NR as int] == rs@[NR as int].out@); }
    taint_x(ds, t, rs, say)?;
    proof {
        let tv = views(t@);
        assert(tv.len() == NT && forall|i: int| 0 <= i < NT ==> tv[i] == t@[i]@);
        lemma_claim(views(ds@), tv, o0, o1, outs(rs@));
    }
    Ok(())
}

/// The paths of the reports under `out`, `None` if two are one.
fn paths_x(out: &Vec<u8>) -> (r: Option<Vec<Vec<u8>>>)
    ensures r matches Some(v) ==> views(v@) == writes_spec(out@) && distinct(writes_spec(out@)),
{
    let mut v: Vec<Vec<u8>> = Vec::new();
    let mut q: usize = 0;
    while q < NR + 2
        invariant q <= NR + 2, v@.len() == q, forall|k: int| 0 <= k < q ==> (#[trigger] v@[k])@ == out@ + out_name(k),
            forall|i: int, j: int| 0 <= i < j < q ==> v@[i]@ != v@[j]@,
        decreases NR + 2 - q,
    {
        let p = cat3(out.as_slice(), out_name_x(q), b"");
        proof { assert(p@ =~= out@ + out_name(q as int)); }
        if has_bytes(&v, &p) { return None; }
        let ghost o = v@;
        v.push(p);
        proof {
            assert forall|k: int| 0 <= k < q + 1 implies (#[trigger] v@[k])@ == out@ + out_name(k) by { if k < q { assert(v@[k] == o[k]); } }
            assert forall|i: int, j: int| 0 <= i < j < q + 1 implies v@[i]@ != v@[j]@ by { assert(v@[i] == o[i]); if j == q { assert(o[i]@ != p@); } }
        }
        q += 1;
    }
    proof {
        assert(views(v@) =~= writes_spec(out@));
        assert forall|i: int, j: int| 0 <= i < j < writes_spec(out@).len() implies writes_spec(out@)[i] != writes_spec(out@)[j] by {
            assert(views(v@)[i] == v@[i]@ && views(v@)[j] == v@[j]@);
        }
    }
    Some(v)
}

proof fn lemma_len(ds: Seq<Seq<u8>>, t: Seq<Seq<u8>>, os: Seq<Seq<u8>>)
    requires claim_ok(ds, t, os),
    ensures os.len() == NR + 2,
{
}

proof fn lemma_claimed(out: Seq<u8>, fs: Seq<Seq<u8>>, ds: Seq<Seq<u8>>, t: Seq<Seq<u8>>, os: Seq<Seq<u8>>, ws: Seq<(Vec<u8>, Vec<u8>)>)
    requires fs.len() == ND + NT, ds == fs.subrange(0, ND as int), t == fs.subrange(ND as int, (ND + NT) as int), claim_ok(ds, t, os),
        ws.map_values(|w: (Vec<u8>, Vec<u8>)| w.1@) == os, ws.map_values(|w: (Vec<u8>, Vec<u8>)| w.0@) == writes_spec(out),
        distinct(writes_spec(out)),
    ensures claimed(out, fs, ws),
{
}

/// Report `q` at path `q`, as far as both go.
fn files_x(paths: &Vec<Vec<u8>>, rs: &Vec<Rep>) -> (r: Vec<(Vec<u8>, Vec<u8>)>)
    ensures paths@.len() == rs@.len() ==> r@.map_values(|w: (Vec<u8>, Vec<u8>)| w.0@) == views(paths@)
        && r@.map_values(|w: (Vec<u8>, Vec<u8>)| w.1@) == outs(rs@),
{
    let mut writes: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let mut q: usize = 0;
    while q < rs.len() && q < paths.len()
        invariant q <= rs@.len(), q <= paths@.len(), writes@.len() == q,
            forall|k: int| 0 <= k < q ==> (#[trigger] writes@[k]).1@ == rs@[k].out@ && writes@[k].0@ == paths@[k]@,
        decreases rs.len() - q,
    {
        writes.push((copy(&paths[q]), copy(&rs[q].out)));
        q += 1;
    }
    proof {
        if paths@.len() == rs@.len() {
            assert(writes@.map_values(|w: (Vec<u8>, Vec<u8>)| w.0@) =~= views(paths@));
            assert(writes@.map_values(|w: (Vec<u8>, Vec<u8>)| w.1@) =~= outs(rs@));
        }
    }
    writes
}

/// **`ct-front claim <root> <out>`**: `fs` holds the files `reads` names. Exit 0 only when `claimed`; the reports made are
/// written either way.
pub fn run_claim_cmd(out: &Vec<u8>, fs: Vec<Vec<u8>>) -> (o: Outcome)
    ensures o.code == 0 || o.code == 1, o.code == 0 ==> claimed(out@, views(fs@), o.writes@),
{
    let ghost f = views(fs@);
    let mut rs: Vec<Rep> = Vec::new();
    let mut say: Vec<u8> = Vec::new();
    let mut ds = fs;
    if ds.len() != ND + NT { return Outcome { code: 1, writes: Vec::new(), out: Vec::new(), err: cat(b"ct-front: claim: not every file was read\n", b"") }; }
    let paths = match paths_x(out) {
        Some(v) => v,
        None => { return Outcome { code: 1, writes: Vec::new(), out: Vec::new(), err: cat(b"ct-front: claim: two reports have one path\n", b"") }; },
    };
    let t = ds.split_off(ND);
    proof {
        assert(views(ds@) =~= f.subrange(0, ND as int));
        assert(views(t@) =~= f.subrange(ND as int, (ND + NT) as int));
    }
    let r = claim(&ds, &t, &mut rs, &mut say);
    proof { if r is Ok { lemma_len(views(ds@), views(t@), outs(rs@)); } }
    let ghost os = outs(rs@);
    let writes = files_x(&paths, &rs);
    proof {
        assert(views(paths@).len() == paths@.len() && os.len() == rs@.len() && writes_spec(out@).len() == NR + 2);
        if r is Ok {
            lemma_claimed(out@, f, views(ds@), views(t@), os, writes@);
        }
    }
    match r {
        Ok(()) => Outcome { code: 0, writes, out: say, err: Vec::new() },
        Err(e) => Outcome { code: 1, writes, out: Vec::new(), err: cat3(b"ct-front: ", e.as_slice(), b"\n") },
    }
}

} // verus!
