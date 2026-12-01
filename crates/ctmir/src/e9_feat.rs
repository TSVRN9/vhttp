//! E9's feature check: the `feature` cfg key is on `e9_lex`'s allow-list because each
//! member's feature set is the same in the shipped build and in Verus's runs, which this module checks run-wide
//! (`feats_ok`, a conjunct of `ws_ok`; a failure is a hard error, no report).
//!
//! - **The shipped side**: each dump's compiler arguments (`E9Rec::args`, raw): its `--cfg` values with key `feature`.
//! - **Verus's side**: the run manifest's `verus-args <crate>` lines, then `\t<arg>` per argument, one per rustc
//!   invocation of the Verus configuration: the cargo command cargo-verus runs for `cargo verus verify`/`focus` in a
//!   crate's directory (`cargo check`, the same cargo feature flags, as `cargo verus verify -v` prints it), with ct-driver recording each compile's arguments
//!   (`CT_VARGS`, scripts/ct-lib.sh `vrun`). Verus's own driver is cargo's `RUSTC_WRAPPER` and accepts no workspace
//!   wrapper, so its compile cannot be recorded in place.
//! - **Equal**: every dump's crate has at least one such line, and every line of it passes exactly the dump's feature
//!   values (`same_feats`), else `Features`; so a `cfg(feature = ..)` predicate holds in the shipped build exactly when
//!   it holds in every Verus-configuration compile of that crate.
//! - **Canonical `--cfg` values** (`canon`, review of this module, C1): every shipped and recorded `--cfg` value is
//!   `name` or `name="<s>"` without escapes, so a spaced spelling (`feature = "x"`, which rustc reads as `feature`)
//!   cannot hide a feature from the byte comparison, and no record holds an `@file` (else `CfgArg`).
//! - **No dev feature**: no dump passes `feature="test-support"` (the workspace's test-only feature, enabled only by
//!   dev-dependencies), else `DevFeature`: a shipped build with it would ship test code.
#[allow(unused_imports)]
use crate::e9::Dump9;
#[cfg(verus_keep_ghost)]
use crate::e9_lex::{cfg_arg, id_byte, id_start, key_from};
#[cfg(verus_keep_ghost)]
use crate::policy::starts;
use crate::json::bytes_eq;
use crate::pipeline::cat;
#[cfg(verus_keep_ghost)]
use crate::policy::split;
#[cfg(verus_keep_ghost)]
use crate::rel::views;
use crate::text::put;
use vstd::prelude::*;

verus! {

/// `a` passes `--cfg v` (or `--cfg=v`) at some position.
pub open spec fn has_cfg(a: Seq<Seq<u8>>, v: Seq<u8>) -> bool { exists|j: int| 0 <= j < a.len() && #[trigger] cfg_arg(a, j) == Some(v) }

/// Every `--cfg` value of `a` whose key is `feature` is passed by `b` too.
pub open spec fn feats_in(a: Seq<Seq<u8>>, b: Seq<Seq<u8>>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> match #[trigger] cfg_arg(a, i) {
        Some(v) => key_from(v, 0) == b"feature"@ ==> has_cfg(b, v),
        None => true,
    }
}

/// The same feature values.
pub open spec fn same_feats(a: Seq<Seq<u8>>, b: Seq<Seq<u8>>) -> bool { feats_in(a, b) && feats_in(b, a) }

/// The workspace's dev-only feature, as cargo passes it.
pub open spec fn dev_feature() -> Seq<u8> { b"feature=\"test-support\""@ }

/// Manifest line `l` is a Verus-configuration record of crate `cn`.
pub open spec fn vrec_of(l: Seq<u8>, cn: Seq<u8>) -> bool { split(l, 9u8).len() > 0 && split(l, 9u8)[0] == b"verus-args "@ + cn }

/// A cfg name: an identifier of `[A-Za-z0-9_]`, not starting with a digit (no `r#`, no whitespace, no comment).
pub open spec fn cid(k: Seq<u8>) -> bool { k.len() > 0 && id_start(k[0]) && forall|i: int| 0 <= i < k.len() ==> id_byte(#[trigger] k[i]) }

/// From byte `n` on, `v` is `="<s>"` with no `"` or `\` in `<s>`.
pub open spec fn cstr(v: Seq<u8>, n: int) -> bool {
    v.len() >= n + 3 && v[n] == 61u8 && v[n + 1] == 34u8 && v[v.len() - 1] == 34u8
        && forall|i: int| n + 2 <= i < v.len() - 1 ==> #[trigger] v[i] != 34u8 && v[i] != 92u8
}

/// A `--cfg` value in canonical form, `name` or `name="<s>"` (no escapes): rustc reads it as exactly that name and
/// string, so equal bytes are equal cfgs and different bytes different ones. rustc also accepts spaced or commented
/// spellings (`feature = "x"`, ` feature="x"`) that a byte comparison would not recognize as `feature`.
pub open spec fn canon(v: Seq<u8>) -> bool {
    exists|n: int| 0 < n <= v.len() && #[trigger] cid(v.subrange(0, n)) && (n == v.len() || cstr(v, n))
}

/// Every `--cfg` value of `a` is `canon`.
pub open spec fn cfgs_canon(a: Seq<Seq<u8>>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> match #[trigger] cfg_arg(a, i) { Some(v) => canon(v), None => true }
}

/// A record's arguments: `cfgs_canon`, and no `@file` (rustc would read further arguments from it, unrecorded).
pub open spec fn rec_ok(b: Seq<Seq<u8>>) -> bool {
    cfgs_canon(b) && forall|i: int| 0 <= i < b.len() ==> !starts(#[trigger] b[i], b"@"@)
}

/// Crate `cn`, shipped with arguments `a`: canonical cfgs and no dev feature; a record in `ls`; every record of it
/// `rec_ok` and with `a`'s features.
pub open spec fn feats_x(cn: Seq<u8>, a: Seq<Seq<u8>>, ls: Seq<Seq<u8>>) -> bool {
    &&& cfgs_canon(a)
    &&& !has_cfg(a, dev_feature())
    &&& exists|q: int| 0 <= q < ls.len() && #[trigger] vrec_of(ls[q], cn)
    &&& forall|q: int| 0 <= q < ls.len() && #[trigger] vrec_of(ls[q], cn) ==>
        rec_ok(split(ls[q], 9u8).drop_first()) && same_feats(a, split(ls[q], 9u8).drop_first())
}

/// Every dump's crate passes `feats_x` against the manifest's lines `ls`.
pub open spec fn feats_ok(ds: Seq<Dump9>, ls: Seq<Seq<u8>>) -> bool {
    forall|x: int| 0 <= x < ds.len() ==> feats_x((#[trigger] ds[x]).m.crate_name@, views(ds[x].e.args@), ls)
}

/// The `--cfg` value at position `i`, as `cfg_arg`.
fn x_cfg_at(a: &Vec<Vec<u8>>, i: usize) -> (r: Option<Vec<u8>>)
    requires i < a@.len(),
    ensures match r { Some(v) => cfg_arg(views(a@), i as int) == Some(v@), None => cfg_arg(views(a@), i as int) is None },
{
    proof { assert(views(a@)[i as int] == a@[i as int]@); }
    let n = a.len();
    if bytes_eq(a[i].as_slice(), b"--cfg") && i + 1 < n {
        proof { assert(views(a@)[i + 1] == a@[i + 1]@); }
        let mut w: Vec<u8> = Vec::new();
        put(&mut w, a[i + 1].as_slice());
        proof { assert(w@ =~= a@[i + 1]@); }
        Some(w)
    } else if crate::policy::starts_pub(&a[i], b"--cfg=") {
        Some(crate::e9_lex::x_sub_pub(&a[i], 6, a[i].len()))
    } else {
        None
    }
}

fn x_has_cfg(b: &Vec<Vec<u8>>, v: &[u8]) -> (r: bool)
    ensures r == has_cfg(views(b@), v@),
{
    let mut j: usize = 0;
    while j < b.len()
        invariant j <= b@.len(), forall|z: int| 0 <= z < j ==> #[trigger] cfg_arg(views(b@), z) != Some(v@),
        decreases b.len() - j,
    {
        if let Some(w) = x_cfg_at(b, j) {
            if bytes_eq(w.as_slice(), v) { return true; }
        }
        j += 1;
    }
    proof { assert(views(b@).len() == b@.len()); }
    false
}

fn x_feats_in(a: &Vec<Vec<u8>>, b: &Vec<Vec<u8>>) -> (r: bool)
    ensures r == feats_in(views(a@), views(b@)),
{
    let mut i: usize = 0;
    while i < a.len()
        invariant i <= a@.len(), forall|z: int| 0 <= z < i ==> match #[trigger] cfg_arg(views(a@), z) {
            Some(v) => key_from(v, 0) == b"feature"@ ==> has_cfg(views(b@), v),
            None => true,
        },
        decreases a.len() - i,
    {
        if let Some(w) = x_cfg_at(a, i) {
            let k = crate::e9_lex::x_key_from_pub(&w);
            if bytes_eq(k.as_slice(), b"feature") && !x_has_cfg(b, w.as_slice()) { return false; }
        }
        i += 1;
    }
    proof { assert(views(a@).len() == a@.len()); }
    true
}

fn x_canon(v: &Vec<u8>) -> (r: bool)
    ensures r ==> canon(v@),
{
    let len = v.len();
    let mut n: usize = 0;
    while n < len && ((48 <= v[n] && v[n] <= 57) || (65 <= v[n] && v[n] <= 90) || (97 <= v[n] && v[n] <= 122) || v[n] == 95)
        invariant n <= len, len == v@.len(), forall|i: int| 0 <= i < n ==> id_byte(#[trigger] v@[i]),
        decreases len - n,
    {
        n += 1;
    }
    if n == 0 || !((65 <= v[0] && v[0] <= 90) || (97 <= v[0] && v[0] <= 122) || v[0] == 95) { return false; }
    proof {
        let k = v@.subrange(0, n as int);
        assert forall|i: int| 0 <= i < k.len() implies id_byte(#[trigger] k[i]) by { assert(k[i] == v@[i]); }
        assert(k[0] == v@[0]);
        assert(cid(k));
    }
    if n == len { return true; }
    if len - n < 3 || v[n] != 61u8 || v[n + 1] != 34u8 || v[len - 1] != 34u8 { return false; }
    let mut i = n + 2;
    while i < len - 1
        invariant n + 2 <= i <= len - 1, len == v@.len(), len >= n + 3,
            forall|z: int| n + 2 <= z < i ==> #[trigger] v@[z] != 34u8 && v@[z] != 92u8,
        decreases len - 1 - i,
    {
        if v[i] == 34u8 || v[i] == 92u8 { return false; }
        i += 1;
    }
    proof { assert(cstr(v@, n as int)); assert(cid(v@.subrange(0, n as int))); }
    true
}

fn x_cfgs_canon(a: &Vec<Vec<u8>>) -> (r: bool)
    ensures r ==> cfgs_canon(views(a@)),
{
    let mut i: usize = 0;
    while i < a.len()
        invariant i <= a@.len(), forall|z: int| 0 <= z < i ==> match #[trigger] cfg_arg(views(a@), z) { Some(v) => canon(v), None => true },
        decreases a.len() - i,
    {
        if let Some(w) = x_cfg_at(a, i) {
            if !x_canon(&w) { return false; }
        }
        i += 1;
    }
    proof { assert(views(a@).len() == a@.len()); }
    true
}

fn x_rec_ok(b: &Vec<Vec<u8>>) -> (r: bool)
    ensures r ==> rec_ok(views(b@)),
{
    if !x_cfgs_canon(b) { return false; }
    let mut i: usize = 0;
    while i < b.len()
        invariant i <= b@.len(), forall|z: int| 0 <= z < i ==> !starts(#[trigger] views(b@)[z], b"@"@),
        decreases b.len() - i,
    {
        proof { assert(views(b@)[i as int] == b@[i as int]@); }
        if crate::policy::starts_pub(&b[i], b"@") { return false; }
        i += 1;
    }
    proof { assert(views(b@).len() == b@.len()); }
    true
}

/// `s` without its first element.
fn x_rest(s: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
    requires s@.len() > 0,
    ensures views(r@) == views(s@).drop_first(),
{
    let mut r: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 1;
    while k < s.len()
        invariant 1 <= k <= s@.len(), r@.len() == k - 1, forall|z: int| 0 <= z < k - 1 ==> (#[trigger] r@[z])@ == s@[z + 1]@,
        decreases s.len() - k,
    {
        let mut w: Vec<u8> = Vec::new();
        put(&mut w, s[k].as_slice());
        r.push(w);
        k += 1;
    }
    proof { assert(views(r@) =~= views(s@).drop_first()); }
    r
}

/// The records of crate `cn` among `sp` (the manifest's lines split at `\t`): one exists, and each has `a`'s features.
fn x_recs(cn: &Vec<u8>, a: &Vec<Vec<u8>>, sp: &Vec<Vec<Vec<u8>>>, Ghost(ls): Ghost<Seq<Seq<u8>>>) -> (r: Result<(), Vec<u8>>)
    requires sp@.len() == ls.len(), forall|q: int| 0 <= q < ls.len() ==> views((#[trigger] sp@[q])@) == split(ls[q], 9u8),
    ensures r is Ok ==> (exists|q: int| 0 <= q < ls.len() && #[trigger] vrec_of(ls[q], cn@))
        && forall|q: int| 0 <= q < ls.len() && #[trigger] vrec_of(ls[q], cn@) ==>
            rec_ok(split(ls[q], 9u8).drop_first()) && same_feats(views(a@), split(ls[q], 9u8).drop_first()),
{
    let mut head: Vec<u8> = Vec::new();
    put(&mut head, b"verus-args ");
    put(&mut head, cn.as_slice());
    proof { assert(head@ =~= b"verus-args "@ + cn@); }
    let mut found = false;
    let mut q: usize = 0;
    while q < sp.len()
        invariant q <= sp@.len(), sp@.len() == ls.len(), head@ == b"verus-args "@ + cn@,
            forall|z: int| 0 <= z < ls.len() ==> views((#[trigger] sp@[z])@) == split(ls[z], 9u8),
            forall|z: int| 0 <= z < q && #[trigger] vrec_of(ls[z], cn@) ==>
                rec_ok(split(ls[z], 9u8).drop_first()) && same_feats(views(a@), split(ls[z], 9u8).drop_first()),
            found ==> exists|z: int| 0 <= z < ls.len() && #[trigger] vrec_of(ls[z], cn@),
        decreases sp.len() - q,
    {
        let p = &sp[q];
        proof { assert(views(p@) == split(ls[q as int], 9u8)); assert(views(p@).len() == p@.len()); }
        if p.len() > 0 && bytes_eq(p[0].as_slice(), head.as_slice()) {
            proof { assert(views(p@)[0] == p@[0]@); assert(vrec_of(ls[q as int], cn@)); }
            let rest = x_rest(p);
            if !x_rec_ok(&rest) {
                return Err(cat(b"e9: CfgArg: a Verus-configuration record holds an @file argument or a --cfg value not in canonical form (name or name=\"..\"): ", cn.as_slice()));
            }
            if !(x_feats_in(a, &rest) && x_feats_in(&rest, a)) {
                return Err(cat(b"e9: Features: a Verus-configuration compile and the shipped compile of this crate pass different feature values: ", cn.as_slice()));
            }
            found = true;
        } else {
            proof { if p@.len() > 0 { assert(views(p@)[0] == p@[0]@); } }
        }
        q += 1;
    }
    if !found { return Err(cat(b"e9: Features: no Verus-configuration record (verus-args line) of member ", cn.as_slice())); }
    Ok(())
}

/// `feats_ok` against the manifest's lines `ls`, or why not.
pub fn x_feats_ok(ds: &Vec<Dump9>, ls: &Vec<Vec<u8>>) -> (r: Result<(), Vec<u8>>)
    ensures r is Ok ==> feats_ok(ds@, views(ls@)),
{
    let ghost lv = views(ls@);
    let mut sp: Vec<Vec<Vec<u8>>> = Vec::new();
    let mut q: usize = 0;
    while q < ls.len()
        invariant q <= ls@.len(), lv == views(ls@), sp@.len() == q, forall|z: int| 0 <= z < q ==> views((#[trigger] sp@[z])@) == split(lv[z], 9u8),
        decreases ls.len() - q,
    {
        proof { assert(lv[q as int] == ls@[q as int]@); }
        sp.push(crate::policy::split_exec(ls[q].as_slice(), 9u8));
        q += 1;
    }
    proof { assert(lv.len() == ls@.len()); }
    let mut x: usize = 0;
    while x < ds.len()
        invariant x <= ds@.len(), lv == views(ls@), sp@.len() == lv.len(), forall|z: int| 0 <= z < lv.len() ==> views((#[trigger] sp@[z])@) == split(lv[z], 9u8),
            forall|z: int| 0 <= z < x ==> feats_x((#[trigger] ds@[z]).m.crate_name@, views(ds@[z].e.args@), lv),
        decreases ds.len() - x,
    {
        let cn = &ds[x].m.crate_name;
        if !x_cfgs_canon(&ds[x].e.args) {
            return Err(cat(b"e9: CfgArg: the shipped compile passes a --cfg value not in canonical form (name or name=\"..\") in crate ", cn.as_slice()));
        }
        if x_has_cfg(&ds[x].e.args, b"feature=\"test-support\"") {
            return Err(cat(b"e9: DevFeature: the shipped compile enables the dev-only feature test-support in crate ", cn.as_slice()));
        }
        x_recs(cn, &ds[x].e.args, &sp, Ghost(lv))?;
        proof { assert(b"feature=\"test-support\""@ == dev_feature()); }
        x += 1;
    }
    Ok(())
}

} // verus!
