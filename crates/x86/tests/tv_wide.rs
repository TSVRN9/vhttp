//! 128-bit integers in `tv_mir`. `mac`, `adc` and `sbb` of `crypto::mont` run symbolically and their result terms, evaluated, are native
//! arithmetic's (`TV_MIR_CRYPTO=<mir-crypto.json>`); a count of the `u128` rvalues of the dumps `e_rv` takes, and why it refuses the
//! others (`TV_DUMPS`). Skipped when unset. The operations of `tv_wide` are checked against native ones without a dump.
use ctmir::eval_tab::{t_inst_body, t_int_ty, tabs};
use ctmir::json::parse;
use ctmir::mir::*;
use ctmir::policy::parse_manifests;
use ctmir::schema::decode;
use std::collections::BTreeMap;
use x86::tv_mir_term::units;
use x86::tv_mir::{sym_entry, sym_stmts, sym_term, ST};
use x86::tv_mir_rv::e_rv;
use x86::tv_mir_wide::is_wide;
use x86::tv_sym::{SE, SF, SV};
use x86::tv_term::{intern, op_x, Arena, Node};
use x86::tv_wide::*;

fn ev(a: &Arena, v: &[u64], t: usize) -> u64 {
    match a.ns[t] {
        Node::Var(k) => v[k],
        Node::Const(c) => c,
        Node::Bin(op, x, y) => op_x(op, ev(a, v, x), ev(a, v, y)),
        Node::Low(n, x) => { let r = ev(a, v, x); if n >= 8 { r } else { r & ((1u64 << (8 * n)) - 1) } },
        Node::Load(..) => panic!("no memory here"),
        Node::Can(..) | Node::Live(..) => panic!("no permission here"),
    }
}

/// Words with long carry chains, and a few without.
const W: [u64; 9] = [0, 1, 2, 0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000, u64::MAX, u64::MAX - 1, 0xffff_ffff, 0x0123_4567_89ab_cdef];

fn quads(mut f: impl FnMut(&[u64; 4])) {
    for a in W { for b in W { for c in W { for d in W { f(&[a, b, c, d]); } } } }
}

fn pair(p: (u64, u64)) -> u128 { p.0 as u128 | (p.1 as u128) << 64 }

#[test]
fn operations_are_native() {
    let mut a = Arena { ns: (0..4).map(Node::Var).collect() };
    let (x, y) = ((0, 1), (2, 3));
    let (add, sub, mul, eq) = (w_add(&mut a, x, y), w_sub(&mut a, x, y), w_mul(&mut a, x, y), w_eq(&mut a, x, y));
    let sh: Vec<_> = (0..128).map(|t| (t, w_shift(&mut a, true, x, t), w_shift(&mut a, false, x, t))).collect();
    quads(|v| {
        let e = |t| ev(&a, v, t);
        let (p, q) = (pair((v[0], v[1])), pair((v[2], v[3])));
        let (r, c) = p.overflowing_add(q);
        assert_eq!((pair((e(add.0), e(add.1))), e(add.2)), (r, c as u64), "{p:x} + {q:x}");
        let (r, c) = p.overflowing_sub(q);
        assert_eq!((pair((e(sub.0), e(sub.1))), e(sub.2)), (r, c as u64), "{p:x} - {q:x}");
        assert_eq!(pair((e(mul.0), e(mul.1))), p.wrapping_mul(q), "{p:x} * {q:x}");
        assert_eq!(e(eq), (p == q) as u64);
        if v[2] == v[3] {
            for (t, l, r) in &sh {
                assert_eq!(pair((e(l.0), e(l.1))), p << t, "{p:x} << {t}");
                assert_eq!(pair((e(r.0), e(r.1))), p >> t, "{p:x} >> {t}");
            }
        }
    });
}

fn load(path: &str) -> MirCrate { decode(parse(&std::fs::read(path).unwrap()).unwrap()).unwrap() }

/// `f(ints)`, straight-line: the terms of its result, a pair of ints.
fn straight(m: &MirCrate, name: &str) -> (Arena, usize, usize) {
    let man = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/ct-driver/manifest.txt");
    let pol = parse_manifests(&vec![std::fs::read(man).unwrap()]).ok().unwrap();
    let tb = tabs(m).unwrap();
    let i = m.insts.iter().position(|x| x.name == name.as_bytes()).unwrap();
    let b = m.insts[i].body.as_ref().unwrap();
    let mut a = Arena { ns: (0..b.arg_count).map(Node::Var).collect() };
    let args = (0..b.arg_count).map(SV::Int).collect();
    let mut f = sym_entry(m, &tb, i, &a, args, units(b.arg_count)).unwrap();
    let mut bb = 0;
    loop {
        let mut es: Vec<SE> = vec![];
        assert!(sym_stmts(m, &tb, b, &mut a, &mut f, &b.blocks[bb].statements, &mut es), "{name} bb{bb}");
        match sym_term(m, &tb, &pol, b, &mut a, &mut f, &b.blocks[bb].terminator.kind, &mut es) {
            Some(ST::To { to, .. }) => bb = to,
            Some(ST::Ret) => break,
            _ => panic!("{name} bb{bb}: {:?}", b.blocks[bb].terminator.kind),
        }
    }
    let SV::Tup(vs) = &f.locals[0] else { panic!("{name}: no pair") };
    let (SV::Int(l), SV::Int(h)) = (&vs[0], &vs[1]) else { panic!("{name}: no ints") };
    let r = (*l, *h);
    (a, r.0, r.1)
}

#[test]
fn limb_functions_are_native() {
    let Ok(path) = std::env::var("TV_MIR_CRYPTO") else { return };
    let m = load(&path);
    let (a, l, h) = straight(&m, "crypto::mont::mac");
    quads(|v| {
        let x = v[0] as u128 * v[1] as u128 + v[2] as u128 + v[3] as u128;
        assert_eq!(pair((ev(&a, v, l), ev(&a, v, h))), x);
    });
    let (a, l, h) = straight(&m, "crypto::mont::adc");
    quads(|v| assert_eq!(pair((ev(&a, v, l), ev(&a, v, h))), v[0] as u128 + v[1] as u128 + v[2] as u128));
    let (a, l, h) = straight(&m, "crypto::mont::sbb");
    quads(|v| {
        if v[2] > 1 { return; }
        let x = v[0] as i128 - v[1] as i128 - v[2] as i128;
        assert_eq!((ev(&a, v, l), ev(&a, v, h)), (x as u64, (x < 0) as u64));
    });
}

#[test]
fn rvalues_taken() {
    let Ok(ds) = std::env::var("TV_DUMPS") else { return };
    let (mut ok, mut no) = (0, BTreeMap::<String, usize>::new());
    // of the other widths: arithmetic, by its operator
    let mut ints = BTreeMap::<String, (usize, usize)>::new();
    for d in ds.split(',') {
        let m = load(d);
        let Some(tb) = tabs(&m) else { continue };
        for i in 0..m.insts.len() {
            let Some(b) = t_inst_body(&m, &tb, i) else { continue };
            let mut a = Arena { ns: vec![] };
            let mut locals = vec![];
            for (k, l) in b.locals.iter().enumerate() {
                let (x, y) = (intern(&mut a, Node::Var(2 * k)), intern(&mut a, Node::Var(2 * k + 1)));
                locals.push(match t_int_ty(&m, &tb, l.ty) {
                    Some(ctcore::syntax::IntTy::U128) => SV::Wide(x, y),
                    Some(_) => SV::Int(x),
                    None => SV::Free(k),
                });
            }
            let f = SF { locals, slots: vec![] };
            for s in b.blocks.iter().flat_map(|x| &x.statements) {
                let StatementKind::Assign(_, rv) = &s.kind else { continue };
                if !is_wide(&m, &tb, b, rv) {
                    let (o, y) = match rv { Rvalue::BinaryOp(o, _, y) => (format!("{o:?}"), Some(y)), Rvalue::CheckedBinaryOp(o, _, y) => (format!("checked {o:?}"), Some(y)), Rvalue::UnaryOp(o, _) => (format!("{o:?}"), None), Rvalue::Cast(k, ..) => (format!("cast {k:?}"), None), _ => continue };
                    let e = ints.entry(format!("{o}{}", if matches!(y, Some(Operand::Constant(_))) { " by a constant" } else { "" })).or_default();
                    if e_rv(&m, &tb, b, &mut a, &f, rv).is_some() { e.0 += 1 } else { e.1 += 1 }
                    continue
                }
                if e_rv(&m, &tb, b, &mut a, &f, rv).is_some() { ok += 1; continue }
                let n = String::from_utf8_lossy(&m.insts[i].name).into_owned();
                let k: String = format!("{rv:?}").chars().take(60).collect();
                *no.entry(format!("{k} in {n}")).or_default() += 1;
            }
        }
    }
    for (k, (y, n)) in &ints { println!("{y:6} taken, {n:5} refused: {k}"); }
    println!("u128 rvalues: {ok} taken, {} refused", no.values().sum::<usize>());
    for (k, n) in no { println!("{n:4} {k}"); }
}
