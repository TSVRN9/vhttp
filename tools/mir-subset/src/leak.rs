//! The certificate and the policy of the check for secrets, read from files. Nothing here is trusted but the policy: a wrong
//! certificate is one that `ctmir::leak_xd::x_secrets` refuses.
use ctmir::json::{obj_get, parse, Json};
use ctmir::leak_ct::*;
use ctmir::leak_xd::{x_cert, x_qi, x_secrets, Bad};
use ctmir::mir::*;
use ctmir::sem_eff_okx::Cx;
use std::collections::BTreeMap;

use crate::{die, text};

fn get<'a>(j: &'a Json, k: &str) -> &'a Json {
    match j { Json::Obj(f) => obj_get(f, k.as_bytes()), _ => None }.unwrap_or_else(|| die(&format!("the certificate has no {k}")))
}
fn num(j: &Json) -> usize { match j { Json::Num(false, n) if *n <= usize::MAX as u128 => *n as usize, _ => die("a certificate's number") } }
fn flag(j: &Json) -> bool { match j { Json::Bool(b) => *b, _ => die("a certificate's flag") } }
fn list(j: &Json) -> &Vec<Json> { match j { Json::Arr(v) => v, _ => die("a certificate's list") } }

fn cell(j: &Json) -> Cell {
    match j {
        Json::Str(s) => match &s[..] { b"N" => Cell::N, b"W" => Cell::W, b"S" => Cell::S, _ => die("a certificate's cell") },
        Json::Obj(f) if f[0].0 == b"K" => Cell::K(num(&f[0].1) as u8),
        _ => { let v = list(get(j, "P")); let d = &v[0]; Cell::P(Pd { reg: num(get(d, "reg")), lo: num(get(d, "lo")), hi: num(get(d, "hi")), st: num(get(d, "st")) }, num(&v[1]) as u8) },
    }
}

fn cert(p: &str) -> Cert {
    let b = std::fs::read(p).unwrap_or_else(|e| die(&format!("{p}: {e}")));
    let j = parse(&b).unwrap_or_else(|| die(&format!("{p} does not parse")));
    Cert {
        regs: list(get(&j, "regs")).iter().map(|r| Reg { rep: flag(get(r, "rep")), cells: list(get(r, "cells")).iter().map(cell).collect() }).collect(),
        qs: list(get(&j, "qs")).iter().map(|q| Qi {
            j: num(get(q, "j")),
            hot: flag(get(q, "hot")),
            ls: list(get(q, "ls")).iter().map(num).collect(),
            at: list(get(q, "at")).iter().map(|s| Site { q: num(get(s, "q")), reg: num(get(s, "reg")) }).collect(),
        }).collect(),
        wq: list(get(&j, "wq")).iter().map(num).collect(),
    }
}

/// The fns that `kind` lines of the policy name, by crate and path. Every name has an instance.
fn named(m: &MirCrate, policy: &str, kind: &str) -> Vec<bool> {
    let mut v = vec![false; m.insts.len()];
    for l in policy.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()) {
        let (k, f) = l.split(':').next().and_then(|_| l.split_once(' ')).unwrap_or_else(|| die(&format!("policy: {l}")));
        let f = f.split(' ').next().unwrap_or("");
        if k != "secret" && k != "release" { die(&format!("policy: {l}")) }
        if k != kind { continue; }
        let mut n = 0;
        for (j, x) in m.insts.iter().enumerate() { if text(&x.name) == f || format!("{}{}", text(&x.krate), text(&x.path)) == f { v[j] = true; n += 1; } }
        if n == 0 { die(&format!("policy: no instance of {f}")) }
    }
    v
}

/// Whether the certificate in `file` shows that `main` keeps the policy's secrets.
pub fn check(cx: &Cx, main: usize, file: &str, policy: &str) -> bool {
    let c = cert(file);
    let pol = std::fs::read_to_string(policy).unwrap_or_else(|e| die(&format!("{policy}: {e}")));
    let (src, dc) = (named(cx.m, &pol, "secret"), named(cx.m, &pol, "release"));
    let q0 = c.qs.iter().position(|q| q.j == main).unwrap_or_else(|| die("the certificate has no instance of main"));
    let at = |q: usize, k: Option<usize>| format!("{} (instance {q}) {}", text(&cx.m.insts[c.qs[q].j].name), k.map_or("itself".into(), |k| format!("bb{k}")));
    let why = match x_secrets(cx, &c, &src, &dc, main, q0) {
        Ok(()) => { println!("leak: x_secrets: Ok: {} instances of {} fns, {} regions", c.qs.len(), c.qs.iter().map(|q| q.j).collect::<std::collections::BTreeSet<_>>().len(), c.regs.len()); return true; },
        Err(Bad::Open) => match x_cert(cx, &c, &src, &dc, main, q0) { Ok(()) => "the witness is not closed; the certificate itself is good".into(), Err(_) => "the witness is not closed".to_string() },
        Err(Bad::Regs) => "a region".into(),
        Err(Bad::Start) => "the start".into(),
        Err(Bad::Fp(j)) => format!("{}, which a pointer names", text(&cx.m.insts[j].name)),
        Err(Bad::At(q, k)) => at(q, k),
    };
    println!("leak: x_secrets refuses: {why}");
    let mut bad = BTreeMap::<(usize, Option<usize>), (usize, usize)>::new();
    let mut n = 0;
    for (i, q) in c.qs.iter().enumerate() {
        if let Err(k) = x_qi(cx, &c, &src, &dc, q) { n += 1; bad.entry((q.j, k)).or_insert((i, 0)).1 += 1; }
    }
    println!("leak: {n} of {} instances refused, at {} sites (the first of each instance)", c.qs.len(), bad.len());
    for ((_, k), (i, n)) in bad { println!("  {n:5} {}", at(i, k)); }
    false
}
