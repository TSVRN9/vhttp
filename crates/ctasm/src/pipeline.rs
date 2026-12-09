//! The pipeline (docs/design/ct-asm.md §4, §10, CTASM-R15): the executable's bytes, the MIR dumps and the CT
//! manifests in, the report out, with `asm_report_sound` in its ensures. The dumps and manifests are read with
//! ctmir's verified parser, schema decoder and policy parser, so a root and its declared labels here are exactly
//! ct-check's (`ctmir::pipeline::declared`, CTASM-R12). `ct-front asm=<elf>` (the existing I/O shell) calls it.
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
#[cfg(verus_keep_ghost)]
use ctmir::mir::MirCrate;
use ctmir::pipeline::cat;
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

/// What `asm-root <path> ok stack=<d>` claims for root `insts[i]` of `m`: rustc's FnAbi and symbol, the seed from
/// the declared labels, a root symbol in the image, a satisfiable entry, and `ct_asm`.
pub open spec fn root_ok(img: Image, m: MirCrate, pol: Policy, i: nat, d: nat) -> bool {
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
/// (ctmir's statements); the manifests give the policy; every line is `line_ok`.
pub open spec fn asm_report_sound(elf: Seq<u8>, dumps: Seq<Vec<u8>>, manifests: Seq<Vec<u8>>, out: Seq<u8>) -> bool {
    exists|img: Image, js: Seq<Json>, ms: Seq<MirCrate>, pol: Policy, lines: Seq<Seq<u8>>|
        elf_image(elf, img) && js.len() == dumps.len() && ms.len() == dumps.len()
        && (forall|k: int| 0 <= k < dumps.len() ==> print(#[trigger] js[k]) == dumps[k]@ && decode_crate(js[k], ms[k]))
        && policy_of(views(manifests), pol) && out == lines.flatten()
        && forall|k: int| 0 <= k < lines.len() ==> line_ok(img, ms, pol, #[trigger] lines[k])
}

/// The pipeline.
// SC-STUB: sc-ct-asm
pub fn asm_pipeline(elf: &[u8], dumps: &Vec<Vec<u8>>, manifests: &Vec<Vec<u8>>) -> (r: Result<Vec<u8>, Vec<u8>>)
    ensures r is Ok ==> asm_report_sound(elf@, dumps@, manifests@, r->Ok_0@),
{
    Err(cat(b"ctasm: pipeline not implemented (sc-ct-asm)", b""))
}

} // verus!
