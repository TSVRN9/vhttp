//! The proved checks on the static executable without libc (docs/x86/runtime.md): `X86_STATIC` names it, as
//! `scripts/static-build.sh` leaves it. Skipped when it is not set. The addresses come from the symbol table; each check
//! compares the bytes there, so a wrong address fails and is not believed.

use std::collections::BTreeMap;
use x86::alloc::{check_alloc, AllocTab};
use x86::decode::decode;
use x86::ef_begin::check_begin;
use x86::elf::{read_elf, Image, Rel, RelKind};
use x86::isa::Instr;
use x86::mem::{check_mem, MemTab};
use x86::rt_boot::Boot;
use x86::rt_boot_x::check_boot;
use x86::rt_row::{check_rust4, Asms, Rust4};
use x86::whole::check_start;
use x86::ef_die::check_dies;
use x86::rt_sys::check_sys;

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

fn boot(s: &BTreeMap<String, u64>) -> Boot {
    Boot { start: s["_start"], main: s["rt_start"], recs: s["rt_recs"] }
}

#[test]
fn the_static_executable_passes_the_proved_checks() {
    let Some((img, s)) = image() else { return };
    assert!(check_mem(&img, &MemTab { memcpy: s["memcpy"], memmove: s["memmove"], memset: s["memset"], bcmp: s["bcmp"] }), "byte routines");
    assert!(check_alloc(&img, &AllocTab { alloc: s["rt_alloc"], free: s["rt_free"] }), "allocator");
    assert!(check_sys(&img, s["rt_sys6"], s["rt_exit"]), "system-call wrappers");
    // start-up, and so the whole program once `rt_start` has its row
    assert!(check_start(&img, &boot(&s)), "start-up");
    // linked for fixed addresses, one segment per permission: code, constants (those that hold addresses too), and data
    assert!(img.fixed && img.segs.iter().map(|g| (g.r, g.w, g.x)).eq([(true, false, false), (true, false, true), (true, true, false)]));
}

/// The MIR body of `rt_start` in the dump of the build can begin the simulation (`TV_STATIC`: `target/static`, from `scripts/static-build.sh dump`).
/// No other body of two parameters is taken for it unless it has the same signature, and a records' address of 0 is refused.
#[test]
fn the_body_of_rt_start_can_begin() {
    let (Some((_, s)), Ok(d)) = (image(), std::env::var("TV_STATIC")) else { return };
    std::thread::Builder::new().stack_size(1 << 30).spawn(move || {
        let m = ctmir::schema::decode(ctmir::json::parse(&std::fs::read(format!("{d}/mir/mir-os_static-bin.json")).unwrap()).expect("parse")).expect("decode");
        let c = ctmir::sem_eff_xt::x_cx(&m, ctmir::sem_eff_xm::XEnv { globs: vec![], base: 0, lim: 0, script: vec![], strict: false }).expect("tables");
        let i = m.insts.iter().position(|x| x.name == b"os_static::rt_start").expect("rt_start");
        assert!(check_begin(&c, &boot(&s), i), "rt_start");
        assert!(!check_begin(&c, &Boot { recs: 0, ..boot(&s) }, i) && !check_begin(&c, &boot(&s), m.insts.len()));
        let n = (0..m.insts.len()).filter(|&j| check_begin(&c, &boot(&s), j)).count();
        eprintln!("bodies of this form: {n} of {}", m.insts.len());
        assert!(n < 100);
    }).unwrap().join().unwrap();
}

/// One wrong byte or address, and each check says no.
#[test]
fn the_checks_refuse_a_changed_image() {
    let Some((mut img, s)) = image() else { return };
    let at = |img: &Image, a: u64| {
        let k = img.segs.iter().position(|g| g.vaddr <= a && a - g.vaddr < g.data.len() as u64).unwrap();
        (k, (a - img.segs[k].vaddr) as usize)
    };
    // the UD2 after exit_group, `_start`'s LEA, the records' address, its SETDOITM, its XOR and the UD2 after its CALL
    for (name, o) in [("rt_exit", 7), ("_start", 1), ("_start", 3), ("_start", 10), ("_start", 0xc), ("_start", 0x1b)] {
        let (k, i) = at(&img, s[name] + o);
        img.segs[k].data[i] ^= 1;
        assert!(!(check_sys(&img, s["rt_sys6"], s["rt_exit"]) && check_boot(&img, &boot(&s))), "{name}+{o:#x}");
        img.segs[k].data[i] ^= 1;
    }
    assert!(!check_boot(&img, &Boot { main: s["rt_exit"], ..boot(&s) }));
    assert!(!check_boot(&img, &Boot { recs: s["rt_recs"] + 8, ..boot(&s) }));
    img.relro_hi += 4096;
    assert!(!check_boot(&img, &boot(&s)));
    img.relro_hi -= 4096;
    img.rels.push(Rel { off: s["rt_start"], kind: RelKind::Relative, sym: vec![], addend: 0 });
    assert!(!check_boot(&img, &boot(&s)));
}

/// SYSCALL is an instruction of the code twice: in `rt_sys6`, and in `rt_exit` with a UD2 behind it. The
/// bytes 0F 05 anywhere else must lie inside an instruction of the function there, decoded from its start.
#[test]
fn only_the_wrappers_enter_the_kernel() {
    let Some((img, s)) = image() else { return };
    let mut found = Vec::new();
    for g in img.segs.iter().filter(|g| g.x) {
        for i in 0..g.data.len().saturating_sub(1) {
            if g.data[i..i + 2] == [0x0f, 0x05] {
                let here = g.vaddr + i as u64;
                let (f, a) = s.iter().filter(|(_, &a)| a <= here).max_by_key(|(_, &a)| a).unwrap();
                let mut at = i - (here - a) as usize;
                while at < i {
                    at += decode(&g.data[at..], 0).unwrap_or_else(|| panic!("{f}: undecoded at {:#x}", g.vaddr + at as u64)).1;
                }
                if at > i {
                    continue;
                }
                found.push((f.clone(), here - a));
                if f == "rt_exit" {
                    assert!(matches!(decode(&g.data[i + 2..], 0), Some((Instr::Ud2, 2))));
                }
            }
        }
    }
    found.sort();
    let names: Vec<_> = found.iter().map(|f| f.0.as_str()).collect();
    assert_eq!(names, ["rt_exit", "rt_sys6"], "{found:x?}");
}

/// The entries of the panic code below only writes to stderr and exits with 101 (`ef_die`): the handler first, whose pass ends the others' runs.
#[test]
fn a_panic_only_reports_and_exits() {
    let Some((img, s)) = image() else { return };
    let heads = ["rust_begin_unwind", "9panicking9panic_fmt", "handle_alloc_error", "13unwrap_failed", "18panic_bounds_check", "18panic_nounwind_fmt", "9panicking5panic",
        "16slice_index_fail", "24panic_const_add_overflow", "24panic_const_shl_overflow", "17capacity_overflow", "12handle_error"];
    let mut es = Vec::new();
    for h in heads {
        let v: Vec<u64> = s.iter().filter(|(n, _)| n.ends_with(h)).map(|(_, a)| *a).collect();
        assert_eq!(v.len(), 1, "{h}: {v:x?}");
        es.push(v[0]);
    }
    let bad: Vec<&str> = (0..es.len()).filter(|&j| !check_dies(&img, &es[..=j].to_vec(), 200_000)).map(|j| heads[j]).collect();
    assert!(bad.is_empty(), "{bad:?}");
    // the program's own entry is no such place
    assert!(!check_dies(&img, &vec![s["_start"]], 200_000));
}

/// The four allocator functions of the compiled code do what the allocator's rows say (`rt_row`), and with a bit of their code changed they do not, but
/// for the changes that mean the same.
#[test]
fn the_allocator_functions_have_their_rows() {
    let Some((mut img, s)) = image() else { return };
    let t = Asms {
        heap: AllocTab { alloc: s["rt_alloc"], free: s["rt_free"] },
        mem: MemTab { memcpy: s["memcpy"], memmove: s["memmove"], memset: s["memset"], bcmp: s["bcmp"] },
        recs: s["rt_recs"],
    };
    let f = |n: &str| *s.iter().find(|(k, _)| k.ends_with(n)).unwrap_or_else(|| panic!("{n}")).1;
    let r = Rust4 { alloc: f("___rust_alloc"), dealloc: f("___rust_dealloc"), zeroed: f("___rust_alloc_zeroed"), realloc: f("___rust_realloc") };
    assert!(check_rust4(&img, &t, &r));
    assert!(!check_rust4(&img, &Asms { recs: t.recs + 8, ..t }, &r) && !check_rust4(&img, &t, &Rust4 { zeroed: r.alloc, ..r }) && !check_rust4(&img, &t, &Rust4 { realloc: r.zeroed, ..r }));
    assert!(!check_rust4(&img, &t, &Rust4 { alloc: r.dealloc, ..r }) && !check_rust4(&img, &t, &Rust4 { dealloc: r.alloc, ..r }));
    let k = img.segs.iter().position(|g| g.x).unwrap();
    // the same meaning: a bit of REX that the instruction does not use (X, R of a push, pop or `/0`, B of a load at `rip`); the load of the records'
    // address, below 4 GB, without REX.W; `je` as `jbe` after TEST, which clears CF; the other form of `xor esi, esi`; another register for the push that
    // only aligns the stack
    for (at, n, same) in [(r.zeroed, 0x2d, vec![(1, 1), (4, 1), (7, 0), (7, 1), (7, 3), (14, 1), (23, 1), (26, 1), (28, 1), (31, 1), (33, 1)]), (r.realloc, 0x67, vec![(0, 1), (0, 2), (2, 1), (2, 2), (4, 1), (4, 2), (7, 0), (7, 1), (7, 2), (8, 1), (11, 1), (14, 1), (17, 1), (20, 0), (20, 1), (20, 3), (27, 1), (36, 1),
            (39, 1), (41, 1), (44, 1), (48, 1), (51, 1), (54, 1), (57, 1), (66, 0), (66, 1), (66, 3), (73, 1), (76, 1), (79, 1), (88, 1), (91, 1), (91, 2), (96, 1), (96, 2), (98, 1),
            (98, 2), (100, 1), (100, 2)])] {
        let o = (at - img.segs[k].vaddr) as usize;
        let mut got: Vec<(usize, u32)> = vec![];
        for i in 0..n {
            for b in 0..8 {
                img.segs[k].data[o + i] ^= 1 << b;
                if check_rust4(&img, &t, &r) { got.push((i, b)); }
                img.segs[k].data[o + i] ^= 1 << b;
            }
        }
        assert_eq!(got, same, "{at:#x}: changes accepted");
    }
}
