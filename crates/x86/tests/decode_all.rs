//! `decode` against `objdump -d` on every instruction of a real binary's `.text` (docs/x86/tasks.md, cl-x86-diff): the
//! binary named by `X86_ELF`, else this test's own executable. A decoded instruction must have objdump's length; the
//! refused ones are counted by mnemonic. Skipped when there is no `objdump`.

use std::collections::BTreeMap;
use std::process::Command;
use x86::decode::decode;

/// One line of `objdump -d --insn-width=16`: address, bytes, text.
fn parse(line: &str) -> Option<(u64, Vec<u8>, &str)> {
    let mut f = line.split('\t');
    let at = u64::from_str_radix(f.next()?.trim().strip_suffix(':')?, 16).ok()?;
    let bytes = f.next()?.split_whitespace().map(|b| u8::from_str_radix(b, 16)).collect::<Result<Vec<_>, _>>().ok()?;
    Some((at, bytes, f.next()?))
}

/// The mnemonic, past the prefixes objdump prints as words.
fn mnemonic(text: &str) -> String {
    let words: Vec<_> = text.split_whitespace().collect();
    let prefix = |w: &&&str| ["lock", "rep", "repz", "repnz", "data16", "cs", "ds", "notrack", "bnd", "addr32"].contains(*w)
        || w.starts_with("rex");
    let n = words.iter().take_while(prefix).count();
    words[..words.len().min(n + 1)].join(" ")
}

#[test]
fn text_decodes_with_objdumps_lengths() {
    let path = std::env::var_os("X86_ELF").map(Into::into).unwrap_or_else(|| std::env::current_exe().unwrap());
    let out = match Command::new("objdump").args(["-d", "-j", ".text", "--insn-width=16"]).arg(&path).output() {
        Ok(o) if o.status.success() => o,
        r => {
            eprintln!("skipped: objdump did not run on {}: {:?}", path.display(), r.map(|o| o.status));
            return;
        },
    };
    let text = String::from_utf8_lossy(&out.stdout);
    let (mut total, mut decoded) = (0u64, 0u64);
    let mut refused: BTreeMap<String, (u64, Vec<u8>)> = BTreeMap::new();
    let mut wrong = Vec::new();
    for (at, bytes, asm) in text.lines().filter_map(parse) {
        if asm.contains("(bad)") {
            continue;
        }
        total += 1;
        // NOPs after the instruction, so that a decoder reading too far is seen
        let mut b = bytes.clone();
        b.resize(bytes.len().max(16) + 8, 0x90);
        match decode(&b, at) {
            Some((_, l)) if l == bytes.len() => decoded += 1,
            Some((_, l)) => wrong.push((at, bytes, l, asm.to_string())),
            None => {
                let e = refused.entry(mnemonic(asm)).or_insert((0, bytes));
                e.0 += 1;
            },
        }
    }
    assert!(total > 1000, "{}: objdump's output was not read ({total} instructions)", path.display());
    eprintln!("{}: {total} instructions, {decoded} decoded, {} refused", path.display(), total - decoded - wrong.len() as u64);
    let mut by_count: Vec<_> = refused.iter().collect();
    by_count.sort_by_key(|(_, (n, _))| std::cmp::Reverse(*n));
    for (m, (n, b)) in by_count {
        eprintln!("  {n:7} {m:20} e.g. {b:02x?}");
    }
    for (at, b, l, asm) in wrong.iter().take(40) {
        eprintln!("WRONG LENGTH at {at:#x}: {b:02x?} decodes {l} bytes, objdump: {asm}");
    }
    assert!(wrong.is_empty(), "{} instructions decode with another length", wrong.len());
}
