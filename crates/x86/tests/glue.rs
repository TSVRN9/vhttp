//! The rows of the runtime's calls into the assembly (docs/x86/runtime.md §6), on the static executable that `X86_STATIC` names.
use std::collections::BTreeMap;
use x86::alloc::AllocTab;
use x86::elf::{read_elf, Image};
use x86::rt_glue::check_tails;
use x86::rt_glue_end::{check_gone, check_start};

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
    // nothing else passes for them
    assert!(!check_tails(&img, &tab, s["rt_recs"] + 8, alloc, free));
    assert!(!check_tails(&img, &tab, s["rt_recs"], free, alloc));
    assert!(!check_gone(&img, s["rt_exit"], s["rt_start"]));
    assert!(!check_start(&img, s["rt_exit"], s["rt_start"]));
}
