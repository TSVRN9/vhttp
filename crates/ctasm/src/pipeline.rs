//! The pipeline (docs/design/ct-asm.md §4, §10, CTASM-R15): the executable's bytes, the MIR dumps and the CT
//! manifests in, the report out, with `asm_report_sound` in its ensures. The dumps and manifests are read with
//! ctmir's verified parser, schema decoder and policy parser, so a root and its declared labels here are exactly
//! ct-check's (`ctmir::pipeline::declared`, CTASM-R12). `ct-front asm=<elf>` (the existing I/O shell) runs
//! `ctasm::front`, whose verified main calls it.
//!
//! Report lines:
//! ```text
//! asm-root <path> ok stack=<d>     ct_asm holds for the root's symbol, seed and stack depth d (root_ok)
//! asm-root <path> absent           #[inline(never)] in the dump and no symbol of its name or a clone (root_absent)
//! reject <path> <why>              informational: no claim (the gate fails on any)
//! ```
#[cfg(verus_keep_ghost)]
use crate::elf::elf_image;
#[cfg(verus_keep_ghost)]
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::seed::{abi_of, seed_of};
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use ctmir::json::{print, Json};
use ctmir::mir::MirCrate;
use crate::elf::read_elf;
#[cfg(verus_keep_ghost)]
use crate::elf::covers;
use crate::pipeline_x::{img_ret_x, root_line, sort_join};
#[cfg(verus_keep_ghost)]
use crate::seed_wit::img_low;
use ctmir::json::parse;
use ctmir::pipeline::cat;
use ctmir::policy::parse_manifests;
use ctmir::schema::decode;
#[cfg(verus_keep_ghost)]
use ctmir::policy::has;
#[cfg(verus_keep_ghost)]
use ctmir::policy::{policy_of, starts, Policy};
#[cfg(verus_keep_ghost)]
use ctmir::rel::{root_of, trim_spec, views};
#[cfg(verus_keep_ghost)]
use ctmir::schema::decode_crate;
#[cfg(verus_keep_ghost)]
use ctmir::text::no_nl;
use vstd::prelude::*;

verus! {

pub open spec fn ok_line(path: Seq<u8>, d: nat) -> Seq<u8> {
    b"asm-root "@ + path + b" ok stack="@ + ctmir::json::digits(d) + seq![10u8]
}

pub open spec fn absent_line(path: Seq<u8>) -> Seq<u8> { b"asm-root "@ + path + b" absent"@ + seq![10u8] }

/// `insts[i]`'s item carries `#[inline(never)]` among its dumped attributes (CTASM-R11; replaces ct-inline-lint).
pub open spec fn inline_never(m: MirCrate, i: nat) -> bool {
    exists|k: int, a: int| #![trigger m.items@[k].attrs@[a]]
        0 <= k < m.items@.len() && m.items@[k].def == m.insts@[i as int].def && 0 <= a < m.items@[k].attrs@.len()
        && trim_spec(m.items@[k].attrs@[a]@) == b"#[inline(never)]"@
}

/// What `asm-root <path> ok stack=<d>` claims for root `insts[i]` of `m`: `#[inline(never)]` (so no inlined copy of
/// it ships, rustc correct), rustc's FnAbi and symbol, the seed from the declared labels, a root symbol in the
/// image, a satisfiable entry, and `ct_asm`.
pub open spec fn root_ok(img: Image, m: MirCrate, pol: Policy, i: nat, d: nat) -> bool {
    &&& inline_never(m, i)
    &&& abi_of(m, i) is Some
    &&& seed_of(m, pol, i, abi_of(m, i)->Some_0) is Some
    &&& exists|sym: u64| #![trigger root_symbol(img, abi_of(m, i)->Some_0.symbol@, sym)]
        root_symbol(img, abi_of(m, i)->Some_0.symbol@, sym) && {
            let seed = seed_of(m, pol, i, abi_of(m, i)->Some_0)->Some_0;
            entry_sat(img, sym, seed, d) && ct_asm(img, sym, seed, d)
        }
}

/// What `asm-root <path> absent` claims: the root is `#[inline(never)]`, so it was not inlined (rustc correct), and
/// no symbol of its name or a clone of it is in the image: no code of it ships.
pub open spec fn root_absent(img: Image, m: MirCrate, i: nat) -> bool {
    inline_never(m, i) && abi_of(m, i) is Some && no_symbol(img, abi_of(m, i)->Some_0.symbol@)
}

/// One report line: text without `\n`, then `\n`; an `asm-root` line is an ok or absent line whose claim holds for
/// a manifest root of one of the dumps.
pub open spec fn line_ok(img: Image, ms: Seq<MirCrate>, pol: Policy, l: Seq<u8>) -> bool {
    &&& l.len() > 0 && l.last() == 10u8 && no_nl(l.drop_last())
    &&& starts(l, b"asm-root "@) ==> exists|path: Seq<u8>, k: int, i: nat, d: nat|
        #![trigger root_of(ms[k], path, i), ok_line(path, d)]
        0 <= k < ms.len() && root_of(ms[k], path, i) && ctmir::policy::has(pol.roots@, path) && (
            (l == ok_line(path, d) && root_ok(img, ms[k], pol, i, d))
            || (l == absent_line(path) && root_absent(img, ms[k], i)))
}

/// **The report is sound**: the file is one image; each dump is the print of a JSON value that decodes to a crate
/// (ctmir's statements); the manifests give the policy; every declassify call is bound to the dumps' MIR
/// (`decl_bind::decl_bound`); every line is `line_ok`.
pub open spec fn asm_report_sound(elf: Seq<u8>, dumps: Seq<Vec<u8>>, manifests: Seq<Vec<u8>>, out: Seq<u8>) -> bool {
    exists|img: Image, js: Seq<Json>, ms: Seq<MirCrate>, pol: Policy, lines: Seq<Seq<u8>>|
        elf_image(elf, img) && js.len() == dumps.len() && ms.len() == dumps.len()
        && (forall|k: int| 0 <= k < dumps.len() ==> print(#[trigger] js[k]) == dumps[k]@ && decode_crate(js[k], ms[k]))
        && policy_of(views(manifests), pol) && crate::decl_bind::decl_bound(img, ms, pol) && out == lines.flatten()
        && forall|k: int| 0 <= k < lines.len() ==> line_ok(img, ms, pol, #[trigger] lines[k])
}

/// Spec sanity (plan B5 step 1): an image without symbols, no dumps and a manifest without roots gives the empty
/// report, so `asm_report_sound` is met by `Ok("")` and is not vacuous.
pub proof fn witness_empty_report(elf: Seq<u8>, img: Image, manifests: Seq<Vec<u8>>, pol: Policy)
    requires elf_image(elf, img), policy_of(views(manifests), pol), img.syms@.len() == 0,
    ensures asm_report_sound(elf, Seq::<Vec<u8>>::empty(), manifests, Seq::<u8>::empty()),
{
    crate::decl_bind::witness_decl_bound(img, pol);
    let lines = Seq::<Seq<u8>>::empty();
    assert(lines.flatten() =~= Seq::<u8>::empty());
    assert(elf_image(elf, img) && Seq::<Json>::empty().len() == 0 && Seq::<MirCrate>::empty().len() == 0
        && policy_of(views(manifests), pol) && crate::decl_bind::decl_bound(img, Seq::<MirCrate>::empty(), pol)
        && Seq::<u8>::empty() == lines.flatten());
}

/// The pipeline: one line per manifest root, sorted bytewise and distinct (the ensures does not state the order).
pub fn asm_pipeline(elf: &[u8], dumps: &Vec<Vec<u8>>, manifests: &Vec<Vec<u8>>) -> (r: Result<Vec<u8>, Vec<u8>>)
    ensures r is Ok ==> asm_report_sound(elf@, dumps@, manifests@, r->Ok_0@),
{
    let img = match read_elf(elf) { Some(i) => i, None => return Err(cat(b"ctasm: not an executable in the ELF subset", b"")) };
    let ret = match img_ret_x(&img) {
        Some(a) => a,
        None => return Err(cat(b"ctasm: an image segment above 2^45, or no image address", b"")),
    };
    let mut ms: Vec<MirCrate> = Vec::new();
    let ghost mut js: Seq<Json> = Seq::empty();
    let mut k: usize = 0;
    while k < dumps.len()
        invariant
            k <= dumps@.len(), ms@.len() == k, js.len() == k,
            forall|q: int| 0 <= q < k ==> print(#[trigger] js[q]) == dumps@[q]@ && decode_crate(js[q], ms@[q]),
        decreases dumps.len() - k,
    {
        let j = match parse(dumps[k].as_slice()) { Some(j) => j, None => return Err(cat(b"dump: not JSON in the dump's subset", b"")) };
        let ghost jj = j;
        let m = match decode(j) { Some(m) => m, None => return Err(cat(b"dump: does not decode as a MIR crate", b"")) };
        ms.push(m);
        proof { js = js.push(jj); }
        k += 1;
    }
    let pol = parse_manifests(manifests)?;
    if !crate::decl_bind::decl_bound_x(&img, &ms, &pol) {
        return Err(cat(b"ctasm: a declassify call the dumps do not bind (decl_bind::decl_bound: a call outside a reviewed fn's one symbol, or a reviewed fn without #[inline(never)] or with a clone)", b""));
    }
    let mut acc: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 0;
    while k < pol.roots.len()
        invariant
            k <= pol.roots@.len(), img_low(img, 0), covers(img, 0, ret as int), crate::decl_bind::decl_bound(img, ms@, pol),
            forall|q: int| 0 <= q < acc@.len() ==> line_ok(img, ms@, pol, #[trigger] acc@[q]@),
        decreases pol.roots.len() - k,
    {
        proof { assert(has(pol.roots@, pol.roots@[k as int]@)); }
        let l = root_line(&img, &ms, &pol, &pol.roots[k], ret);
        acc.push(l);
        k += 1;
    }
    let (out, Ghost(lines)) = sort_join(&acc);
    proof {
        assert forall|q: int| 0 <= q < lines.len() implies line_ok(img, ms@, pol, #[trigger] lines[q]) by {
            let a = choose|a: int| 0 <= a < views(acc@).len() && views(acc@)[a] == lines[q];
            assert(line_ok(img, ms@, pol, acc@[a]@));
        }
        assert(asm_report_sound(elf@, dumps@, manifests@, out@));
    }
    Ok(out)
}

} // verus!
