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

/// The run context at base `b`: the addresses of terminal and declassify symbols, and the import slots.
pub open spec fn ctx_of(img: Image, b: u64) -> Ctx {
    let at = |s: Sym| wrap(b as int + s.value as int);
    Ctx {
        term: img.syms@.filter(|s: Sym| v0_path(s.name@) matches Some(p) && terminal_paths().contains(p)).map_values(at).to_set(),
        declass: img.syms@.filter(|s: Sym| v0_path(s.name@) matches Some(p) && is_declassify(p)).map_values(at).to_set(),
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
        #![trigger run_root(ctx_of(img, b), s1, ret, rsp(s1), n), run_root(ctx_of(img, b), s2, ret, rsp(s2), n)]
        entry_ok(img, b, sym, ret, seed, d, s1) && entry_ok(img, b, sym, ret, seed, d, s2) && pub_eq(img, b, seed, s1, s2) ==> {
            let r1 = run_root(ctx_of(img, b), s1, ret, rsp(s1), n);
            let r2 = run_root(ctx_of(img, b), s2, ret, rsp(s2), n);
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
