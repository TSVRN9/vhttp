//! `eff DUMP LIST`: every program of `LIST` run through the verified twin of `sem_eff` on its MIR in `DUMP`, for
//! `scripts/eff-check.sh`. A line of `LIST` is `ok FN DIGEST` (the value, in each mode), `ub FN KIND` (the kind of
//! undefined behaviour, in each mode), `strict FN KIND` or `whole FN KIND` (that kind in this mode, a value in the others) or
//! `gap FN unsup` or `gap FN KIND` (what the semantics gives a program with a value, in each mode). The modes are the flags of `EEnv`: `plain`, `strict`,
//! `whole`. Exits 1 unless all agree. `eff DUMP FN MODE` runs one and says where it stopped.
use ctmir::json::parse;
use ctmir::mir::*;
use ctmir::schema::decode;
use ctmir::sem_eff::{Er, Uk};
use ctmir::sem_eff_xb::XB;
use ctmir::sem_eff_xm::{XEnv, XRet};
use ctmir::sem_eff_xr::{x_prog_run, XCfg, XOut};
use ctmir::sem_eff_xt::{x_cx, Cx};

const STEPS: u64 = 50_000_000;

/// Addresses for the globals, each at an odd multiple of its alignment and past the last.
fn globs(m: &MirCrate) -> Vec<u64> {
    let mut at: u64 = 0x1000_0000;
    m.allocs.iter().map(|r| match &r.alloc {
        GlobalAlloc::Memory(a) => {
            let al = a.align.max(1);
            let mut q = at.div_ceil(al);
            if q % 2 == 0 { q += 1; }
            at = q * al + a.bytes.len() as u64 + 1;
            q * al
        },
        _ => 0,
    }).collect()
}

const MODES: [&str; 3] = ["plain", "strict", "whole"];

fn env(m: &MirCrate, mode: &str) -> XEnv {
    XEnv { globs: globs(m), base: 0x7000_0000_0000, lim: 1 << 32, script: Vec::<XRet>::new(), strict: mode == "strict", whole: mode == "whole" }
}

fn uk(k: &Uk) -> &'static str {
    match k {
        Uk::Pointer => "Pointer", Uk::Align => "Align", Uk::ReadOnly => "ReadOnly", Uk::Invalid => "Invalid", Uk::Arith => "Arith", Uk::Index => "Index",
        Uk::Unreachable => "Unreachable", Uk::Alloc => "Alloc", Uk::Abi => "Abi", Uk::Sys => "Sys", Uk::Alias => "Alias", Uk::Inactive => "Inactive",
    }
}

fn show(o: &XOut) -> String {
    match o {
        XOut::Ret(bs) => {
            let mut v: u128 = 0;
            for b in bs.iter().rev() { match b { XB::By(x, _) => v = v << 8 | *x as u128, XB::Un => return "uninit".into() } }
            v.to_string()
        },
        XOut::Exit => "exit".into(),
        XOut::Stop(Er::Ub(k)) => format!("ub {}", uk(k)),
        XOut::Stop(Er::Unsup) => "unsup".into(),
        XOut::Stop(Er::Panic) => "panic".into(),
        XOut::Stop(Er::Env) => "env".into(),
        XOut::Fuel => "fuel".into(),
        XOut::Gave => "gave".into(),
    }
}

fn inst(m: &MirCrate, f: &str) -> usize {
    let tail = format!("::{f}");
    let is: Vec<usize> = (0..m.insts.len()).filter(|i| m.insts[*i].krate == b"eff" && m.insts[*i].path.ends_with(tail.as_bytes())).collect();
    assert_eq!(is.len(), 1, "instances of {f}");
    is[0]
}

/// The run of `f`, and where it stopped.
fn go(cx: &Cx, f: &str) -> (String, String) {
    let (o, x) = x_prog_run(cx, inst(cx.m, f), STEPS);
    let at = match x { Some(XCfg { last: (i, b), mem, .. }) => format!("{} bb{b}, {} writes", String::from_utf8_lossy(&cx.m.insts[i].name), mem.n), None => "entry".into() };
    (show(&o), at)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let m = decode(parse(&std::fs::read(&a[1]).expect("dump")).expect("parse")).expect("decode");
    if a.len() == 4 {
        let cx = x_cx(&m, env(&m, &a[3])).expect("tables");
        let (r, at) = go(&cx, &a[2]);
        println!("{} {r} at {at}", a[2]);
        return;
    }
    let list = std::fs::read_to_string(&a[2]).expect("list");
    let cxs = MODES.map(|x| (x, x_cx(&m, env(&m, x)).expect("tables")));
    let (mut n, mut bad) = (0, 0);
    for l in list.lines() {
        let w: Vec<&str> = l.split(' ').collect();
        let want = match w[..] {
            ["ok", _, v] => v.to_string(),
            ["ub" | "strict" | "whole" | "gap", _, k] if k != "unsup" => format!("ub {k}"),
            ["gap", _, "unsup"] => "unsup".to_string(),
            _ => panic!("{l}"),
        };
        n += 1;
        let mut ok = true;
        for (mode, cx) in &cxs {
            let (r, at) = go(cx, w[1]);
            let fits = if MODES.contains(&w[0]) && w[0] != *mode { r.parse::<u128>().is_ok() } else { r == want };
            if !fits { println!("differs: {l}: {mode} gives {r} at {at}"); }
            ok &= fits;
        }
        if !ok { bad += 1; }
    }
    println!("eff: {n} programs, {bad} differ");
    std::process::exit(if n > 0 && bad == 0 { 0 } else { 1 });
}
