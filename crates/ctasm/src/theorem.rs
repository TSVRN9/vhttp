//! The statement (docs/design/ct-asm.md §10, CTASM-R14): for every load base, return address and pair of entry
//! states that satisfy H1-H6 and agree on the root's public inputs, the two root runs never fault and leak the same
//! trace in lockstep, ending the same way, unless their traces first differ at two different declassified values
//! (ctmir's `diverge`). `cert_ok ==> ct_asm` is `judge`'s soundness obligation (the judgement task).
#[cfg(verus_keep_ghost)]
use crate::elf::{v0_path, Image, Rel, Sym};
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::seed::*;
#[cfg(verus_keep_ghost)]
use crate::elf_v0::{chain, dec_run};
#[cfg(verus_keep_ghost)]
use crate::isa::Width;
use vstd::prelude::*;

verus! {

/// The std entry points whose call ends a run (CTASM-R10), as v0 paths: each is `-> !` in std 1.98.1.
pub open spec fn terminal_paths() -> Set<Seq<Seq<u8>>> {
    set![
        seq![b"core"@, b"panicking"@, b"panic"@],
        seq![b"core"@, b"panicking"@, b"panic_fmt"@],
        seq![b"core"@, b"panicking"@, b"panic_bounds_check"@],
        seq![b"core"@, b"panicking"@, b"panic_nounwind"@],
        seq![b"core"@, b"panicking"@, b"panic_cannot_unwind"@],
        seq![b"core"@, b"panicking"@, b"panic_in_cleanup"@],
        seq![b"core"@, b"slice"@, b"index"@, b"slice_index_fail"@],
        seq![b"core"@, b"option"@, b"unwrap_failed"@],
        seq![b"core"@, b"result"@, b"unwrap_failed"@],
        seq![b"alloc"@, b"raw_vec"@, b"handle_error"@],
        seq![b"alloc"@, b"alloc"@, b"handle_alloc_error"@]
    ]
}

/// A declassify shim's path: `<crate>::ct::declassify`, any instance (CTASM-R13).
pub open spec fn is_declassify(p: Seq<Seq<u8>>) -> bool { p.len() == 3 && p[1] == b"ct"@ && p[2] == b"declassify"@ }

/// A v0 basic-type letter of `ct::Declassifiable` (`u8 h`, `i8 a`, `bool b`, `u16 t`, `i16 s`, `u32 m`, `i32 l`,
/// `u64 y`, `i64 x`, `usize j`, `isize i`) and its byte width on x86-64.
pub open spec fn basic_w(c: u8) -> Option<Width> {
    if c == 104 || c == 97 || c == 98 { Some(Width::W1) }
    else if c == 116 || c == 115 { Some(Width::W2) }
    else if c == 109 || c == 108 { Some(Width::W4) }
    else if c == 121 || c == 120 || c == 106 || c == 105 { Some(Width::W8) }
    else { None }
}

/// The argument width of a declassify instance, from its v0 name: `<c>::ct::declassify::<T>` mangles as
/// `_R I <path> T E ..` with `T` a basic-type letter (CTASM-R13). `None` for any other name: the psABI leaves the bits
/// of `rdi` above `T` undefined, so only an instance whose `T` is known declassifies anything.
pub open spec fn declass_arg_w(sym: Seq<u8>) -> Option<Width> {
    if sym.len() >= 3 && sym[0] == 95 && sym[1] == 82 {
        let p = dec_run(sym, 2, 0).0;
        if 0 <= p < sym.len() && sym[p] == 73 {
            match chain(sym, p + 1) {
                Some((q, _)) => if 0 <= q && q + 1 < sym.len() && sym[q + 1] == 69 { basic_w(sym[q]) } else { None },
                None => None,
            }
        } else { None }
    } else { None }
}

/// Symbol `k` is a declassify instance of argument width `w` at image offset `x`.
pub open spec fn shim_at(img: Image, k: int, x: u64, w: Width) -> bool {
    &&& 0 <= k < img.syms@.len() && img.syms@[k].value == x
    &&& v0_path(img.syms@[k].name@) matches Some(p) && is_declassify(p)
    &&& declass_arg_w(img.syms@[k].name@) == Some(w)
}

pub open spec fn shim_w(img: Image, x: u64, w: Width) -> bool { exists|k: int| #[trigger] shim_at(img, k, x, w) }

/// The width a call to image offset `x` declassifies: the narrowest instance there (instances folded to one address
/// release only the narrowest's bits); `None` if no declassify instance of known width is there.
pub open spec fn decl_w(img: Image, x: u64) -> Option<Width> {
    if shim_w(img, x, Width::W1) { Some(Width::W1) }
    else if shim_w(img, x, Width::W2) { Some(Width::W2) }
    else if shim_w(img, x, Width::W4) { Some(Width::W4) }
    else if shim_w(img, x, Width::W8) { Some(Width::W8) }
    else { None }
}

/// The seed's terminal-arity rows, as views: (a dumped instance's mangled name, its argument words).
pub open spec fn ar_rows(seed: Seed) -> Seq<(Seq<u8>, nat)> {
    seed.term_ar@.map_values(|r: (Vec<u8>, u64)| (r.0@, r.1 as nat))
}

/// The most argument words any of the first `j` rows of name `name` gives, capped at 6; `None` if no row has it.
pub open spec fn row_n(rows: Seq<(Seq<u8>, nat)>, name: Seq<u8>, j: nat) -> Option<nat>
    decreases j,
{
    if j == 0 || j > rows.len() { None } else {
        let r = row_n(rows, name, (j - 1) as nat);
        let v = if rows[j - 1].1 > 6 { 6 } else { rows[j - 1].1 };
        if rows[j - 1].0 == name { match r { Some(u) => Some(if u > v { u } else { v }), None => Some(v) } } else { r }
    }
}

/// The argument registers a call to symbol `name` hands over: its dumped FnAbi's argument words (`seed_core::inst_n`,
/// rustc's answer), or all six psABI registers if no dump has the symbol.
pub open spec fn sym_n(rows: Seq<(Seq<u8>, nat)>, name: Seq<u8>) -> nat {
    match row_n(rows, name, rows.len()) { Some(v) => v, None => 6 }
}

/// The argument registers a terminal call to image offset `x` hands over: the most `sym_n` of the first `k`
/// terminal symbols there gives (symbols folded to one address share its code).
#[verifier::opaque]
pub open spec fn term_n(img: Image, rows: Seq<(Seq<u8>, nat)>, x: u64, k: nat) -> nat
    decreases k,
{
    if k == 0 || k > img.syms@.len() { 0 } else {
        let s = img.syms@[k - 1];
        let r = term_n(img, rows, x, (k - 1) as nat);
        if s.value == x && (v0_path(s.name@) matches Some(p) && terminal_paths().contains(p)) {
            let v = sym_n(rows, s.name@);
            if v > r { v } else { r }
        } else { r }
    }
}

/// The terminal symbols' addresses at base `b`, each with the argument registers a call there hands over (opaque:
/// only a call step reads it, through `sound_ctl::lemma_term_ctl` and `lemma_term_conv_ctl`).
#[verifier::opaque]
pub open spec fn term_map(img: Image, rows: Seq<(Seq<u8>, nat)>, b: u64) -> Map<u64, nat> {
    Map::new(img.syms@.filter(|s: Sym| v0_path(s.name@) matches Some(p) && terminal_paths().contains(p))
        .map_values(|s: Sym| wrap(b as int + s.value as int)).to_set(),
        |a: u64| term_n(img, rows, wrap(a as int - b as int), img.syms@.len()))
}

/// The run context at base `b` for `seed`: the terminal addresses with their argument registers (`term_map`), the
/// declassify symbols' addresses with their widths, and the import slots.
pub open spec fn ctx_of(img: Image, seed: Seed, b: u64) -> Ctx {
    let at = |s: Sym| wrap(b as int + s.value as int);
    Ctx {
        term: term_map(img, ar_rows(seed), b),
        declass: Map::new(img.syms@.filter(|s: Sym| v0_path(s.name@) matches Some(p) && is_declassify(p)
            && declass_arg_w(s.name@) is Some).map_values(at).to_set(), |a: u64| decl_w(img, wrap(a as int - b as int))->Some_0),
        import_slots: img.rels@.filter(|r: Rel| r.kind is GlobDat || r.kind is JumpSlot)
            .map_values(|r: Rel| wrap(b as int + r.off as int)).to_set(),
    }
}

/// The traces first differ at two different declassified values.
pub open spec fn parts_at_declass(t1: Seq<Leak>, t2: Seq<Leak>) -> bool {
    exists|k: int| #![trigger t1[k], t2[k]] 0 <= k < t1.len() && k < t2.len() && t1.subrange(0, k) == t2.subrange(0, k)
        && t1[k] is Declass && t2[k] is Declass && t1[k] != t2[k]
}

pub open spec fn same_end(x: Outcome, y: Outcome) -> bool {
    match (x, y) {
        (Outcome::Running(_), Outcome::Running(_)) | (Outcome::Returned(_), Outcome::Returned(_))
            | (Outcome::Halted, Outcome::Halted) | (Outcome::Faulted, Outcome::Faulted) => true,
        _ => false,
    }
}

pub open spec fn same_obs(x: RunOut, y: RunOut) -> bool {
    (x.trace == y.trace && same_end(x.outcome, y.outcome)) || parts_at_declass(x.trace, y.trace)
}

/// **CT over the machine code** of the root at symbol value `sym` with seed `seed` and stack depth `d`.
pub open spec fn ct_asm(img: Image, sym: u64, seed: Seed, d: nat) -> bool {
    forall|b: u64, ret: u64, s1: MState, s2: MState, n: nat|
        #![trigger run_root(ctx_of(img, seed, b), s1, ret, rsp(s1), n), run_root(ctx_of(img, seed, b), s2, ret, rsp(s2), n)]
        entry_ok(img, b, sym, ret, seed, d, s1) && entry_ok(img, b, sym, ret, seed, d, s2) && pub_eq(img, b, seed, s1, s2) ==> {
            let r1 = run_root(ctx_of(img, seed, b), s1, ret, rsp(s1), n);
            let r2 = run_root(ctx_of(img, seed, b), s2, ret, rsp(s2), n);
            !(r1.outcome is Faulted) && !(r2.outcome is Faulted) && same_obs(r1, r2)
        }
}

/// Non-vacuity: some entry state satisfies H1-H6 (a placeholder spec that no state meets cannot pass for `ok`).
pub open spec fn entry_sat(img: Image, sym: u64, seed: Seed, d: nat) -> bool {
    exists|b: u64, ret: u64, s: MState| entry_ok(img, b, sym, ret, seed, d, s)
}

/// `name` names one `STT_FUNC` symbol, `STB_GLOBAL` and `STV_DEFAULT`, of value `sym` (CTASM-R11).
pub open spec fn root_symbol(img: Image, name: Seq<u8>, sym: u64) -> bool {
    exists|k: int| 0 <= k < img.syms@.len() && #[trigger] img.syms@[k].name@ == name && img.syms@[k].value == sym
        && img.syms@[k].global && img.syms@[k].default_vis
        && forall|j: int| 0 <= j < img.syms@.len() && j != k ==> !same_root_name(#[trigger] img.syms@[j].name@, name)
}

/// `a` is `name` or one of LLVM's clones of it (`name.llvm.N`, `name.specialized.N`, ...: `name` then `.`).
pub open spec fn same_root_name(a: Seq<u8>, name: Seq<u8>) -> bool {
    a == name || (a.len() > name.len() && a.subrange(0, name.len() as int) == name && a[name.len() as int] == 46u8)
}

/// No symbol of the image is `name` or a clone of it.
pub open spec fn no_symbol(img: Image, name: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < img.syms@.len() ==> !same_root_name(#[trigger] img.syms@[k].name@, name)
}

} // verus!
