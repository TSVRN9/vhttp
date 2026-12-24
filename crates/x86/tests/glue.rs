//! The rows of the runtime's calls into the assembly (docs/x86/runtime.md §6), on the static executable that `X86_STATIC` names.
use std::collections::BTreeMap;
use x86::alloc::AllocTab;
use x86::elf::{read_elf, Image};
use x86::rt_al::{check_alloc, check_dealloc};
use x86::rt_boot::Boot;
use x86::rt_boot_main::check_main;
use x86::rt_glue::check_tails;
use x86::rt_glue6::check_sys6;
use x86::rt_glue_end::{check_gone, check_start};
use x86::rt_re::{check_realloc, check_zeroed, ReTab};

fn image() -> Option<(Image, BTreeMap<String, u64>)> {
    let Some(path) = std::env::var_os("X86_STATIC") else {
        eprintln!("skipped: X86_STATIC is not set");
        return None;
    };
    let img = read_elf(&std::fs::read(&path).unwrap()).expect("read_elf refuses the executable");
    let out = std::process::Command::new("nm").arg(&path).output().expect("nm");
    let syms = String::from_utf8(out.stdout).unwrap().lines().filter_map(|l| {
        let mut f = l.split_whitespace();
        let v = u64::from_str_radix(f.next()?, 16).ok()?;
        Some((f.nth(1)?.to_string(), v))
    }).collect();
    Some((img, syms))
}

/// The one symbol whose mangled name has all of `parts`.
fn named(s: &BTreeMap<String, u64>, parts: &[&str]) -> u64 {
    let v: Vec<_> = s.iter().filter(|(n, _)| parts.iter().all(|p| n.contains(p))).collect();
    assert_eq!(v.len(), 1, "{parts:?}: {v:?}");
    *v[0].1
}

#[test]
fn the_runtimes_calls_are_rows() {
    let Some((img, s)) = image() else { return };
    let tab = AllocTab { alloc: s["rt_alloc"], free: s["rt_free"] };
    let (alloc, free) = (named(&s, &["___rustc12___rust_alloc"]), named(&s, &["___rust_dealloc"]));
    assert!(check_tails(&img, &tab, s["rt_recs"], alloc, free), "__rust_alloc, __rust_dealloc");
    assert!(check_gone(&img, s["rt_exit"], named(&s, &["glue", "Asm", "4exit"])), "Asm::exit");
    assert!(check_start(&img, named(&s, &["2rt5start4main"]), s["rt_start"]), "rt_start");
    let sys6 = named(&s, &["glue", "Asm", "4sys6"]);
    assert!(check_sys6(&img, s["rt_sys6"], sys6), "Asm::sys6");
    let (boot, main) = (Boot { start: s["_start"], main: s["rt_start"], recs: s["rt_recs"] }, named(&s, &["2rt5start4main"]));
    assert!(check_main(&img, &boot, main), "from _start to main");
    assert!(!check_main(&img, &boot, main + 1));
    // nothing else passes for them
    assert!(!check_tails(&img, &tab, s["rt_recs"] + 8, alloc, free));
    assert!(!check_tails(&img, &tab, s["rt_recs"], free, alloc));
    assert!(!check_gone(&img, s["rt_exit"], s["rt_start"]));
    assert!(!check_sys6(&img, s["rt_exit"], sys6));
    assert!(!check_sys6(&img, s["rt_sys6"], s["rt_start"]));
    assert!(!check_start(&img, s["rt_exit"], s["rt_start"]));
}

/// `__rust_realloc` and `__rust_alloc_zeroed`; not with a routine in another's place, and not from another address.
#[test]
fn the_alloc_crates_calls_are_rows() {
    let Some((mut img, s)) = image() else { return };
    let (re, ze) = (named(&s, &["14___rust_realloc"]), named(&s, &["19___rust_alloc_zeroed"]));
    let t = ReTab { alloc: s["rt_alloc"], free: s["rt_free"], cpy: s["memcpy"], set: s["memset"], recs: s["rt_recs"] };
    assert!(check_realloc(&img, &t, re).is_some(), "__rust_realloc");
    assert!(check_zeroed(&img, &t, ze).is_some(), "__rust_alloc_zeroed");
    assert!(!check_realloc(&img, &t, ze).is_some() && !check_zeroed(&img, &t, re).is_some());
    assert!(!check_realloc(&img, &ReTab { recs: t.recs + 8, ..t }, re).is_some() && !check_zeroed(&img, &ReTab { recs: t.recs + 8, ..t }, ze).is_some());
    assert!(!check_realloc(&img, &ReTab { free: t.alloc, alloc: t.free, ..t }, re).is_some());
    assert!(!check_zeroed(&img, &ReTab { set: t.cpy, cpy: t.set, ..t }, ze).is_some());
    for (sym, n) in [(re, 0x67usize), (ze, 0x2d)] {
        let k = img.segs.iter().position(|g| g.x && g.vaddr <= sym && sym - g.vaddr < g.data.len() as u64).unwrap();
        let at = (sym - img.segs[k].vaddr) as usize;
        let mut passed = Vec::new();
        for o in 0..n {
            for x in [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80] {
                img.segs[k].data[at + o] ^= x;
                if if sym == re { check_realloc(&img, &t, sym).is_some() } else { check_zeroed(&img, &t, sym).is_some() } { passed.push((o, x)); }
                img.segs[k].data[at + o] ^= x;
            }
        }
        // Changes without a meaning: in a REX prefix (a bit the instruction has no use for, and W where the word loaded is below 2^32), which register the
        // slot that aligns the stack is filled from, XOR esi, esi written the other way round, and JE as JBE
        // after TEST, which clears CF.
        passed.retain(|(o, x)| {
            let b = img.segs[k].data[at + o];
            !(b & 0xf0 == 0x40 || b == 0x50 && *o == 7 || b == 0x31 && *x == 2 || b == 0x74 && *x == 2)
        });
        assert_eq!(passed, []);
    }
}

/// `__rust_alloc` and `__rust_dealloc` are jumps into our own routines: each is its row, not the other's, and a changed byte is refused.
#[test]
fn the_alloc_crates_jumps_are_rows() {
    let Some((mut img, s)) = image() else { return };
    let (al, de) = (named(&s, &["___rustc12___rust_alloc"]), named(&s, &["14___rust_dealloc"]));
    let t = ReTab { alloc: s["rt_alloc"], free: s["rt_free"], cpy: s["memcpy"], set: s["memset"], recs: s["rt_recs"] };
    assert!(check_alloc(&img, &t, al), "__rust_alloc");
    assert!(check_dealloc(&img, &t, de), "__rust_dealloc");
    assert!(!check_alloc(&img, &t, de) && !check_dealloc(&img, &t, al));
    let off = ReTab { recs: t.recs + 8, ..t };
    assert!(!check_alloc(&img, &off, al) && !check_dealloc(&img, &off, de));
    let swapped = ReTab { alloc: t.free, free: t.alloc, ..t };
    assert!(!check_alloc(&img, &swapped, al) && !check_dealloc(&img, &swapped, de));
    for (sym, dealloc) in [(al, false), (de, true)] {
        let k = img.segs.iter().position(|g| g.x && g.vaddr <= sym && sym - g.vaddr < g.data.len() as u64).unwrap();
        let at = (sym - img.segs[k].vaddr) as usize;
        let n = (1..64).find(|&n| img.segs[k].data[at + n..at + n + 2] == [0xff, 0x25]).unwrap() + 6;
        let mut passed = Vec::new();
        for o in 0..n {
            for x in [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80] {
                img.segs[k].data[at + o] ^= x;
                if if dealloc { check_dealloc(&img, &t, sym) } else { check_alloc(&img, &t, sym) } { passed.push((o, x, img.segs[k].data[at + o])); }
                img.segs[k].data[at + o] ^= x;
            }
        }
        // Changes without a meaning: a REX prefix's X and B where the instruction has no index and no base, and W where the word loaded is below 2^32.
        passed.retain(|(_, x, b)| !(b & 0xf0 == 0x40 && matches!(x, 1 | 2 | 8)));
        assert_eq!(passed, []);
    }
}

/// `Asm::sys6` with a byte changed.
#[test]
fn a_changed_wrapper_is_refused() {
    let Some((mut img, s)) = image() else { return };
    let (sys6, to) = (named(&s, &["glue", "Asm", "4sys6"]), s["rt_sys6"]);
    let k = img.segs.iter().position(|g| g.x && g.vaddr <= sys6 && sys6 - g.vaddr < g.data.len() as u64).unwrap();
    let at = (sys6 - img.segs[k].vaddr) as usize;
    assert!(check_sys6(&img, to, sys6));
    let mut passed = Vec::new();
    for o in 0..0x73 {
        for x in [0x01, 0x08, 0x80] {
            img.segs[k].data[at + o] ^= x;
            if check_sys6(&img, to, sys6) { passed.push((o, x)); }
            img.segs[k].data[at + o] ^= x;
        }
    }
    // The compiler left the enums' tags read and compared for nothing: a change there makes another function that keeps the contract.
    // Every change of what the contract is about is refused: the reads of the six words and of the stack argument, its store, the call and the return.
    let kept = [(0x0b, 0x0f), (0x1b, 0x1f), (0x2b, 0x2f), (0x3b, 0x3f), (0x40, 0x45), (0x52, 0x56), (0x63, 0x73)];
    passed.retain(|(o, _)| kept.iter().any(|(a, b)| a <= o && o < b));
    // these two are the scale of a SIB byte without an index
    assert_eq!(passed, [(0x43, 0x80), (0x6a, 0x80)]);
}
