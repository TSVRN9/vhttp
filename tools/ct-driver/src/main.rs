//! ct-dump (TRUSTED, unverified, decision-free; `tools/ct-driver`): the MIR dumper of the
//! verified front end. It runs as `RUSTC_WORKSPACE_WRAPPER` of the shipped build. A crate named in `CT_CRATES`
//! (comma-separated) compiles in-process under rustc_public with exactly the flags cargo gives it (the driver adds
//! none: every flag that shapes what is compiled or analysed is in `.cargo/shipped.toml`) and is dumped to
//! `$CT_OUT/mir-<crate>.json` (`dump.rs`; `CT_OUT` is created if missing); every other invocation
//! passes through to rustc unchanged. Every check, verdict and report is `ctmir::pipeline`'s, run by `tools/ct-front`.
//! With `--cfg ct_refs_may_alias` among rustc's arguments (`.cargo/static.toml`), every crate compiles in-process with one change (`alias.rs`).
//! With `CT_VARGS` set (the Verus-configuration record, scripts/ct-lib.sh `vrun`), nothing is dumped: each invocation
//! with a `--crate-name` first writes its arguments as one line `verus-args <crate>` + `\t<arg>`.. to a new file in that
//! directory (`ctmir::e9_feat` reads them), then passes through to rustc.
#![feature(rustc_private)]
extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_interface;
extern crate rustc_lexer;
extern crate rustc_metadata;
extern crate rustc_ast_pretty;
extern crate rustc_hir;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_target;
extern crate rustc_span;
extern crate rustc_symbol_mangling;
#[macro_use]
extern crate rustc_public;
extern crate rustc_public_bridge;
extern crate serde_json;

mod alias;
mod dump;
mod raw;

use rustc_public::mir::mono::Instance;
use rustc_public::CompilerError;
use std::path::PathBuf;
use std::process::{exit, Command};

/// The key of a dumped instance (`insts[].key`): the resolved instance's name with every `::<…>`
/// generic-argument list removed. `::<impl …>` segments stay, so
/// `std::array::<impl [u8; 16]>::as_slice` keeps its N and `core::num::<impl u32>` its width.
pub fn ct_key(inst: &Instance) -> String {
    strip_generic_args(&inst.name())
}

/// `s` with every `::<…>` generic-argument list removed; `::<impl …>` segments are kept. The `>`
/// of `->` does not close a list. An unbalanced list is kept verbatim.
pub fn strip_generic_args(s: &str) -> String {
    let b = s.as_bytes();
    let (mut out, mut i, mut kept) = (String::new(), 0, 0);
    while i < b.len() {
        if b[i..].starts_with(b"::<") && !b[i..].starts_with(b"::<impl ") {
            let (mut depth, mut j, mut end) = (0usize, i + 2, None);
            while j < b.len() {
                match b[j] {
                    b'<' => depth += 1,
                    b'>' if b[j - 1] != b'-' => {
                        depth -= 1;
                        if depth == 0 {
                            end = Some(j);
                            break;
                        }
                    }
                    _ => {}
                }
                j += 1;
            }
            let Some(e) = end else { break };
            out.push_str(&s[kept..i]);
            i = e + 1;
            kept = i;
        } else {
            i += 1;
        }
    }
    out.push_str(&s[kept..]);
    out
}

fn env_list(var: &str) -> Vec<String> {
    std::env::var(var).unwrap_or_default().split(',').filter(|s| !s.is_empty()).map(String::from).collect()
}

fn die(msg: &str) -> ! {
    eprintln!("ct-driver: {msg}");
    exit(1)
}

/// Writes `verus-args <krate>` + `\t<arg>` per argument + `\n` to a file of `dir` no other invocation wrote (a new name,
/// never an overwrite). An argument holding a tab or a newline fails: the line could not be split back into arguments.
fn vargs(dir: &str, krate: &str, args: &[String]) {
    let mut line = format!("verus-args {krate}");
    for a in args {
        if a.contains(['\t', '\n']) {
            die(&format!("CT_VARGS: crate {krate}: an argument holds a tab or a newline: {a:?}"));
        }
        line.push('\t');
        line.push_str(a);
    }
    line.push('\n');
    for n in 0u64.. {
        let p = PathBuf::from(dir).join(format!("{krate}.{}.{n}.txt", std::process::id()));
        match std::fs::OpenOptions::new().write(true).create_new(true).open(&p) {
            Ok(mut f) => {
                use std::io::Write;
                f.write_all(line.as_bytes()).unwrap_or_else(|e| die(&format!("{}: {e}", p.display())));
                return;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => die(&format!("{}: {e}", p.display())),
        }
    }
}

/// A compile in which a `&T` may have an alias, and what to do after its analysis.
struct May<'a> {
    then: Option<Box<dyn FnOnce(rustc_middle::ty::TyCtxt<'_>) -> Result<(), String> + Send + 'a>>,
    res: Option<Result<(), String>>,
}

impl rustc_driver::Callbacks for May<'_> {
    fn config(&mut self, c: &mut rustc_interface::interface::Config) {
        c.override_queries = Some(alias::queries);
    }

    fn after_analysis<'t>(&mut self, _: &rustc_interface::interface::Compiler, tcx: rustc_middle::ty::TyCtxt<'t>) -> rustc_driver::Compilation {
        if let Some(f) = self.then.take() {
            let mut r = None;
            let run = rustc_public::rustc_internal::run(tcx, || r = Some(f(tcx)));
            self.res = Some(run.map_err(|e| format!("{e:?}")).and(r.unwrap_or(Ok(()))));
            if !matches!(self.res, Some(Ok(()))) {
                return rustc_driver::Compilation::Stop;
            }
        }
        rustc_driver::Compilation::Continue
    }
}

fn main() {
    // argv[1] is the real rustc (RUSTC_WORKSPACE_WRAPPER protocol), the rest its arguments.
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        die("usage: ct-driver <rustc> <args..> (run as RUSTC_WORKSPACE_WRAPPER)");
    }
    let krate = args.iter().position(|a| a == "--crate-name").and_then(|i| args.get(i + 1)).cloned();
    if let Ok(dir) = std::env::var("CT_VARGS") {
        if let Some(k) = &krate {
            vargs(&dir, k, &args[1..]);
        }
        let st = Command::new(&args[0]).args(&args[1..]).status().unwrap_or_else(|e| die(&format!("{}: {e}", args[0])));
        exit(st.code().unwrap_or(1));
    }
    let alias = alias::asked(&args);
    let named = krate.as_ref().is_some_and(|k| k != "___");
    let Some(krate) = krate.filter(|k| env_list("CT_CRATES").contains(k)) else {
        if alias && named {
            let mut cb = May { then: None, res: None };
            let code = rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&args, &mut cb));
            exit(if code == std::process::ExitCode::SUCCESS { 0 } else { 1 });
        }
        let st = Command::new(&args[0]).args(&args[1..]).status().unwrap_or_else(|e| die(&format!("{}: {e}", args[0])));
        exit(st.code().unwrap_or(1));
    };
    let out = PathBuf::from(std::env::var("CT_OUT").unwrap_or_else(|_| die("CT_OUT is not set")));
    std::fs::create_dir_all(&out).unwrap_or_else(|e| die(&format!("{}: {e}", out.display())));
    // `--crate-type T` / `--crate-type=T`, each a comma-separated list: a bin dumps to `<crate>-bin`; one invocation of
    // a bin and another type has no single dump name, so it is refused.
    let mut types: Vec<String> = Vec::new();
    for (k, a) in args.iter().enumerate() {
        let v = if a == "--crate-type" { args.get(k + 1).cloned() } else { a.strip_prefix("--crate-type=").map(String::from) };
        types.extend(v.iter().flat_map(|v| v.split(',').map(String::from)));
    }
    let bin = types.iter().any(|t| t == "bin");
    if bin && types.iter().any(|t| t != "bin") {
        die(&format!("crate {krate}: a bin compiled with other crate types ({})", types.join(",")));
    }
    let file = if bin { format!("{krate}-bin") } else { krate.clone() };
    let rargs = args[1..].to_vec();
    if alias {
        let mut cb = May { then: Some(Box::new(|tcx| dump::dump(tcx, &krate, &file, &out, &rargs))), res: None };
        let code = rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&args, &mut cb));
        match cb.res.take() {
            Some(Err(e)) => die(&e),
            None if code == std::process::ExitCode::SUCCESS => die(&format!("rustc ran no analysis for crate {krate}")),
            _ => exit(if code == std::process::ExitCode::SUCCESS { 0 } else { 1 }),
        }
    }
    let res = run_with_tcx!(&args, |tcx| match dump::dump(tcx, &krate, &file, &out, &rargs) {
        Ok(()) => ControlFlow::Continue(()),
        Err(e) => ControlFlow::Break(e),
    });
    match res {
        Ok(()) => {}
        Err(CompilerError::Skipped) => die(&format!("rustc ran no analysis for crate {krate}")),
        Err(CompilerError::Interrupted(e)) => die(&e),
        Err(CompilerError::Failed) => exit(1),
    }
}

#[cfg(test)]
mod tests {
    use super::strip_generic_args as k;

    #[test]
    fn ct_key_strips_generic_args_only() {
        assert_eq!(k("std::vec::Vec::<u8>::push"), "std::vec::Vec::push");
        assert_eq!(k("std::vec::Vec::<u8, std::alloc::Global>::with_capacity"), "std::vec::Vec::with_capacity");
        assert_eq!(k("std::vec::from_elem::<u8>"), "std::vec::from_elem");
        assert_eq!(k("std::vec::Vec::<u8>::truncate"), "std::vec::Vec::truncate");
        assert_eq!(k("vstd::prelude::Ghost::<vstd::seq::Seq<u8>>::assume_new_fallback"), "vstd::prelude::Ghost::assume_new_fallback");
        assert_eq!(k("vstd::slice::slice_subrange::<u8>"), "vstd::slice::slice_subrange");
        assert_eq!(k("core::num::<impl u32>::wrapping_add"), "core::num::<impl u32>::wrapping_add");
        assert_eq!(k("std::array::<impl [u8; 16]>::as_slice"), "std::array::<impl [u8; 16]>::as_slice");
        assert_eq!(k("<std::vec::Vec<u8> as vstd::pervasive::VecAdditionalExecFns<u8>>::set"),
                   "<std::vec::Vec<u8> as vstd::pervasive::VecAdditionalExecFns<u8>>::set");
        assert_eq!(k("a::f::<fn() -> u8, u8>::g"), "a::f::g");
        assert_eq!(k("crypto::aes::encrypt_rk::{closure#0}"), "crypto::aes::encrypt_rk::{closure#0}");
        assert_eq!(k("crypto::é::<u8>"), "crypto::é");
    }

    #[test]
    fn ct_key_keeps_unbalanced_input() {
        assert_eq!(k("a::<b"), "a::<b");
        assert_eq!(k("a::<b<c>"), "a::<b<c>");
        assert_eq!(k("a::<"), "a::<");
    }
}
