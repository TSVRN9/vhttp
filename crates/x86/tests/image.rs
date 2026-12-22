//! The proved checks on the static executable without libc (docs/x86/runtime.md): `X86_STATIC` names it, as
//! `scripts/static-build.sh` leaves it. Skipped when it is not set. The addresses come from the symbol table; each check
//! compares the bytes there, so a wrong address fails and is not believed.

use std::collections::BTreeMap;
use x86::alloc::{check_alloc, AllocTab};
use x86::decode::decode;
use x86::ef_begin::check_begin;
use x86::ef_known::{check_known, KTab};
use x86::elf::{read_elf, Image, Rel, RelKind, Seg};
use x86::isa::Instr;
use x86::mem::{check_mem, MemTab};
use x86::rt_boot::Boot;
use x86::rt_boot_x::check_boot;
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
        let c = ctmir::sem_eff_xt::x_cx(&m, ctmir::sem_eff_xm::XEnv { globs: vec![], base: 0, lim: 0, script: vec![], strict: false, whole: true }).expect("tables");
        let i = m.insts.iter().position(|x| x.name == b"os_static::rt_start").expect("rt_start");
        assert!(check_begin(&c, &boot(&s), i), "rt_start");
        assert!(!check_begin(&c, &Boot { recs: 0, ..boot(&s) }, i) && !check_begin(&c, &boot(&s), m.insts.len()));
        let n = (0..m.insts.len()).filter(|&j| check_begin(&c, &boot(&s), j)).count();
        eprintln!("bodies of this form: {n} of {}", m.insts.len());
        assert!(n < 100);
    }).unwrap().join().unwrap();
}

/// Where the file has global `k` at `a`, with what it points to: `None` if it has not.
fn placed(m: &ctmir::mir::MirCrate, img: &Image, k: usize, a: u64, out: &mut Vec<(usize, u64)>, code: &mut Vec<(usize, u64)>) -> bool {
    use ctmir::mir::GlobalAlloc::*;
    if out.contains(&(k, a)) { return true; }
    let Memory(g) = &m.allocs[k].alloc else { return false };
    let Some(d) = img.segs.iter().find(|s| !s.w && s.vaddr <= a && a - s.vaddr < s.data.len() as u64).and_then(|s| s.data[(a - s.vaddr) as usize..].get(..g.bytes.len())) else { return false };
    let ptr = |i: usize| g.provenance.ptrs.iter().any(|p| p.0 <= i && i < p.0 + 8);
    if a % g.align != 0 || !g.bytes.iter().zip(d).enumerate().all(|(i, (b, v))| ptr(i) || b.is_none_or(|b| b == *v)) { return false; }
    out.push((k, a));
    g.provenance.ptrs.iter().all(|&(o, id)| {
        let x = u64::from_le_bytes(d[o..o + 8].try_into().unwrap());
        let off = (0..8).fold(0, |n, i| n | (g.bytes[o + i].unwrap() as u64) << (8 * i));
        let t = m.allocs.iter().position(|r| r.id == id).unwrap();
        match &m.allocs[t].alloc {
            Memory(_) => placed(m, img, t, x.wrapping_sub(off), out, code),
            VTable(..) => placed(m, img, t + 1, x.wrapping_sub(off), out, code),
            Function(j) => { code.push((ctmir::sem_eff_xe::x_fn_alloc(j).unwrap(), x)); true }
            _ => false,
        }
    })
}

/// An address past the file's segments.
const FREE: u64 = 0x4000_0000;

fn at(img: &Image, a: u64) -> (usize, usize) {
    let k = img.segs.iter().position(|g| g.vaddr <= a && a - g.vaddr < g.data.len() as u64).unwrap();
    (k, (a - img.segs[k].vaddr) as usize)
}

/// Global `k` with its targets laid in `d`, which is at `FREE`; a function is at an address of its own.
fn lay(m: &ctmir::mir::MirCrate, k: usize, d: &mut Vec<u8>, t: &mut KTab) -> u64 {
    use ctmir::mir::GlobalAlloc::*;
    if let Some(c) = t.copy.iter().find(|c| c.0 == k) { return c.1; }
    let Memory(g) = &m.allocs[k].alloc else { panic!("global {k}") };
    let mut b: Vec<u8> = g.bytes.iter().map(|b| b.unwrap_or(0xaa)).collect();
    for &(o, id) in &g.provenance.ptrs {
        let r = m.allocs.iter().position(|r| r.id == id).unwrap();
        let to = match &m.allocs[r].alloc {
            Function(j) => { let i = ctmir::sem_eff_xe::x_fn_alloc(j).unwrap(); t.code.push((i, 0x20_5000 + 16 * i as u64)); 0x20_5000 + 16 * i as u64 }
            VTable(..) => lay(m, r + 1, d, t),
            _ => lay(m, r, d, t),
        };
        let x = to + u64::from_le_bytes(b[o..o + 8].try_into().unwrap());
        b[o..o + 8].copy_from_slice(&x.to_le_bytes());
    }
    d.resize(d.len().next_multiple_of(g.align as usize), 0);
    let a = FREE + d.len() as u64;
    d.append(&mut b);
    t.copy.push((k, a));
    a
}

/// The constants of the MIR are in the file, byte for byte and pointer for pointer: the table is found by search, and the proved check takes it.
/// It refuses a changed byte, a changed pointer, and an address that is not the global's.
#[test]
fn the_constants_are_in_the_image() {
    let (Some((mut img, s)), Ok(d)) = (image(), std::env::var("TV_STATIC")) else { return };
    std::thread::Builder::new().stack_size(1 << 30).spawn(move || {
        let m = ctmir::schema::decode(ctmir::json::parse(&std::fs::read(format!("{d}/mir/mir-os_static-bin.json")).unwrap()).expect("parse")).expect("decode");
        let sz = |k: usize| match &m.allocs[k].alloc { ctmir::mir::GlobalAlloc::Memory(a) => Some((a.bytes.len(), a.provenance.ptrs.len())), _ => None };
        let (mut copy, mut code, mut none) = (vec![], vec![], vec![]);
        // those with pointers first: they say which copy of a string they mean
        for ptrs in [true, false] {
            for k in 0..m.allocs.len() {
                let Some((n, p)) = sz(k) else { continue };
                if n == 0 || (p > 0) != ptrs || copy.iter().any(|c: &(usize, u64)| c.0 == k) { continue; }
                let hit = img.segs.iter().filter(|g| !g.w && !g.x).flat_map(|g| g.vaddr..g.vaddr + g.data.len() as u64).find_map(|a| {
                    let (mut o, mut c) = (copy.clone(), code.clone());
                    placed(&m, &img, k, a, &mut o, &mut c).then_some((o, c))
                });
                match hit { Some((o, c)) => (copy, code) = (o, c), None => none.push((k, n, p)) }
            }
        }
        code.sort(); code.dedup();
        let globs = (0..m.allocs.len()).map(|k| 0x200_0000_0000_0000 + ((k as u64) << 32) + copy.iter().find(|c| c.0 == k).map_or(0, |c| c.1 % 4096)).collect();
        eprintln!("{} globals in the image, {} functions; not there: {none:?}", copy.len(), code.len());
        let c = ctmir::sem_eff_xt::x_cx(&m, ctmir::sem_eff_xm::XEnv { globs, base: 0, lim: 0, script: vec![], strict: false, whole: true }).expect("tables");
        let one = |k: (usize, u64)| KTab { copy: vec![k], code: code.clone() };
        for &(k, a) in &copy {
            if sz(k).unwrap().1 == 0 { assert!(check_known(&img, &c, &boot(&s), &one((k, a))), "global {k} at {a:#x}"); }
        }
        let tab = KTab { copy: copy.clone(), code: code.clone() };
        assert!(check_known(&img, &c, &boot(&s), &tab), "the table");
        let &(_, a) = &copy[0];
        let (j, o) = at(&img, a);
        img.segs[j].data[o] ^= 1;
        assert!(!check_known(&img, &c, &boot(&s), &tab));
        img.segs[j].data[o] ^= 1;

        // The code keeps none of the globals that hold pointers, so each is laid in a segment of its own, with all it points to.
        for k in (0..m.allocs.len()).filter(|&k| sz(k).is_some_and(|s| s.1 > 0)) {
            let (mut d, mut t) = (vec![], KTab { copy: vec![], code: vec![] });
            let a = lay(&m, k, &mut d, &mut t);
            img.segs.push(Seg { vaddr: FREE, memsz: d.len() as u64, data: d, r: true, w: false, x: false });
            let globs = (0..m.allocs.len()).map(|k| 0x200_0000_0000_0000 + ((k as u64) << 32) + t.copy.iter().find(|c| c.0 == k).map_or(0, |c| c.1 % 4096)).collect();
            let c = ctmir::sem_eff_xt::x_cx(&m, ctmir::sem_eff_xm::XEnv { globs, base: 0, lim: 0, script: vec![], strict: false, whole: true }).expect("tables");
            assert!(check_known(&img, &c, &boot(&s), &t), "global {k}");
            // the table without the targets, then a pointer to the byte after
            assert!(!check_known(&img, &c, &boot(&s), &KTab { copy: vec![(k, a)], code: vec![] }));
            let ctmir::mir::GlobalAlloc::Memory(g) = &m.allocs[k].alloc else { unreachable!() };
            let o = (a - FREE) as usize + g.provenance.ptrs[0].0;
            let g = img.segs.last_mut().unwrap();
            g.data[o] ^= 1;
            assert!(!check_known(&img, &c, &boot(&s), &t), "global {k}, changed");
            let g = img.segs.last_mut().unwrap();
            g.data[o] ^= 1;
            g.w = true;
            assert!(!check_known(&img, &c, &boot(&s), &t), "global {k}, writable");
            img.segs.pop();
        }
    }).unwrap().join().unwrap();
}

/// One wrong byte or address, and each check says no.
#[test]
fn the_checks_refuse_a_changed_image() {
    let Some((mut img, s)) = image() else { return };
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
