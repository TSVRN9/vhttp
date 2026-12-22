//! The stack bound of the static executable (docs/x86/runtime.md §7): an unverified producer writes the certificate, `stk_ck::check_stack`
//! judges it. `X86_STATIC=<os-static> cargo test --release -p x86 --test stack -- --nocapture` prints the bound and the deepest chain of
//! calls; skipped when unset. A function that calls itself is taken only if it walks a tree of `byteq::avl`, at most `AVL` activations
//! deep (`stk::fair` assumes this number).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use x86::decode::decode;
use x86::elf::{read_elf, Image};
use x86::isa::*;
use x86::stk::{Cert, Pt, Rec, Tab};
use x86::stk_ck::{check_stack, first_bad};
use x86::stk_fx::{idx_x, plain_x, writes_x};

/// Activations of one tree function at a time, at most: `byteq::avl::wf` proves a height of at most 126, and an empty subtree is one more.
/// `build_b` halves a `usize`, so it needs at most 65.
const AVL: u64 = 127;

/// The functions outside `byteq::avl` that walk (or build) one of its trees by calling themselves.
const WALKS: [&str; 6] = ["quic::frags::runs::walk_b", "quic::frags::insert::size::<", "quic::frags::insert::size_b::<", "quic::frags::insert::build_b", "quic::frags::after::walk_run", "quic::streams::emap::tree_gt_b::<"];

/// What the bound must stay within: an eighth of the 8 MiB Linux gives the first thread unless told otherwise (`ulimit -s`).
const LIMIT: u64 = 1 << 20;

type K = [Option<u64>; 16];

/// A point: its address and how deep the frame is there.
type P = (u64, u64);

/// What is known of a point: the constants, the self-calling function of its activation, and the frame probe's `b` and `z` (`stk::Pt`).
#[derive(Clone, Copy, PartialEq)]
struct At { k: K, f: u64, b: Option<(u8, u64)>, z: bool }

/// An edge to `to`, at depth `d`, with the constants `k`.
struct Go { to: u64, d: u64, k: K, b: Option<(u8, u64)>, z: bool }

enum Next { Go(Vec<Go>), Call(u64, u64), Ret, End }

struct Prod<'a> {
    img: &'a Image,
    syms: BTreeMap<u64, String>,
    /// Every address a RIP-relative LEA of the code makes: a jump table ends at the next.
    leas: BTreeSet<u64>,
    tabs: BTreeMap<u64, Vec<u64>>,
}

impl Prod<'_> {
    fn bytes(&self, a: u64, n: usize, code: bool) -> Option<&[u8]> {
        let g = self.img.segs.iter().find(|g| if code { g.x } else { !g.w } && a >= g.vaddr && a - g.vaddr < g.data.len() as u64)?;
        g.data[(a - g.vaddr) as usize..].get(..n)
    }

    fn name(&self, a: u64) -> &str { self.syms.range(..=a).next_back().map_or("?", |x| x.1) }

    fn ins(&self, a: u64) -> (Instr, u64) {
        let b = self.bytes(a, 15, true).unwrap_or_else(|| panic!("{a:x}: no code, or the last 15 bytes of the segment"));
        let (i, l) = decode(b, a).unwrap_or_else(|| panic!("{a:x} in {}: not decoded", self.name(a)));
        (i, l as u64)
    }

    fn val(&self, k: &K, o: &Opnd, next: u64) -> Option<u64> {
        match o {
            Opnd::Reg(g) => k[idx_x(*g)],
            Opnd::Mem(m) if m.rip => Some(u64::from_le_bytes(self.bytes(next.wrapping_add(m.disp as u64), 8, false)?.try_into().ok()?)),
            _ => None,
        }
    }

    /// The targets of the jump at `a`: a table of 32-bit distances from itself, whose address a register still holds.
    fn table(&mut self, a: u64, k: &K) -> Vec<u64> {
        let f = self.name(a).to_string();
        let mut best = vec![];
        for b in k.iter().flatten() {
            let end = self.leas.range(b + 1..).next().copied().unwrap_or(u64::MAX);
            let mut v = vec![];
            while b + 4 * v.len() as u64 + 4 <= end {
                let Some(w) = self.bytes(b + 4 * v.len() as u64, 4, false) else { break };
                let t = b.wrapping_add(i32::from_le_bytes(w.try_into().unwrap()) as u64);
                if self.bytes(t, 1, true).is_none() || self.name(t) != f { break; }
                v.push(t);
            }
            if v.len() > best.len() { best = v; }
        }
        assert!(!best.is_empty(), "{a:x} in {f}: a jump to an unknown place, constants {k:x?}");
        best.sort();
        best.dedup();
        self.tabs.insert(a, best.clone());
        best
    }

    fn next(&mut self, (a, dp): P, x: &At) -> Next {
        let (i, l) = self.ins(a);
        let (n, mut k) = (a + l, x.k);
        let mut b = x.b.filter(|b| !writes_x(&i, b.0 as usize));
        let mut z = false;
        match &i {
            Instr::Mov { w: Width::W8, dst: Opnd::Reg(g), src: Opnd::Reg(Gpr::Rsp) } => b = Some((idx_x(*g) as u8, dp)),
            Instr::Alu { op: Alu::Sub, w: Width::W8, dst: Opnd::Reg(g), src: Opnd::Imm(v) } => if let Some((r, m)) = x.b { if idx_x(*g) == r as usize && *v >= 0 { b = Some((r, m + *v as u64)); } },
            Instr::Alu { op: Alu::Cmp, w: Width::W8, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Reg(g) } => z = b.is_some_and(|b| b.0 as usize == idx_x(*g)),
            _ => {},
        }
        let go = |k: K, d: u64| Next::Go(vec![Go { to: n, d, k, b, z }]);
        match &i {
            Instr::Push { .. } => go(k, dp + 8),
            Instr::Pop { dst: Opnd::Reg(g) } => { k[idx_x(*g)] = None; go(k, dp - 8) },
            Instr::Alu { op: Alu::Sub, w: Width::W8, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Imm(v) } => go(k, dp + *v as u64),
            Instr::Alu { op: Alu::Add, w: Width::W8, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Imm(v) } => go(k, dp - *v as u64),
            Instr::Jcc { c: Cond::Ne, t } if x.z => Next::Go(vec![Go { to: if x.b.unwrap().1 == dp { n } else { *t }, d: dp, k, b, z }]),
            Instr::Jcc { t, .. } => Next::Go(vec![Go { to: n, d: dp, k, b, z }, Go { to: *t, d: dp, k, b, z }]),
            Instr::Jmp { t: Target::Direct(t) } => Next::Go(vec![Go { to: *t, d: dp, k, b, z }]),
            Instr::Jmp { t: Target::Ind(o) } => {
                let ts = match self.val(&k, o, n) { Some(t) => vec![t], None => self.table(a, &k) };
                Next::Go(ts.into_iter().map(|to| Go { to, d: dp, k, b, z }).collect())
            },
            Instr::Call { t } => {
                let t = match t { Target::Direct(t) => Some(*t), Target::Ind(o) => self.val(&k, o, n) };
                Next::Call(t.unwrap_or_else(|| panic!("{a:x} in {}: a call to an unknown place", self.name(a))), n)
            },
            Instr::Ret => Next::Ret,
            Instr::Ud2 => Next::End,
            Instr::Syscall => { for r in [0, 1, 11] { k[r] = None; } go(k, dp) },
            _ => {
                assert!(plain_x(&i) && !writes_x(&i, 4), "{a:x} in {}: a form that moves rsp", self.name(a));
                for (r, v) in k.iter_mut().enumerate() { if writes_x(&i, r) { *v = None; } }
                match &i {
                    Instr::Lea { w: Width::W8, dst, m } if m.rip => k[idx_x(*dst)] = Some(n.wrapping_add(m.disp as u64)),
                    Instr::Mov { w: Width::W8, dst: Opnd::Reg(g), src } => k[idx_x(*g)] = self.val(&x.k, src, n),
                    _ => {},
                }
                go(k, dp)
            },
        }
    }
}

fn callee_saved(k: &K) -> K { std::array::from_fn(|r| if matches!(r, 3 | 5 | 12..=15) { k[r] } else { None }) }

/// Joins `x` into the point `a`.
fn join(st: &mut BTreeMap<P, At>, q: &mut VecDeque<P>, a: P, mut x: At) {
    x.k[4] = None;
    let y = match st.get(&a) {
        None => x,
        Some(o) => At {
            k: std::array::from_fn(|r| if o.k[r] == x.k[r] { x.k[r] } else { None }),
            f: if o.f == x.f { x.f } else { 0 },
            b: if o.b == x.b { x.b } else { None },
            z: o.z && x.z && o.b == x.b,
        },
    };
    if st.get(&a) != Some(&y) { st.insert(a, y); q.push_back(a); }
}

/// Every edge from a point: where to, and whether into a callee.
type Edges = BTreeMap<P, Vec<(P, bool)>>;

/// The certificate for the entry `at`: the points by two fixpoints, first forwards for the constants and the depths, with a return point
/// reached once its callee returns, then backwards for the stack each still needs.
fn produce(p: &mut Prod, at: u64, recs: &BTreeSet<u64>) -> (Cert, Edges) {
    let mut st: BTreeMap<P, At> = BTreeMap::new();
    let mut q = VecDeque::new();
    join(&mut st, &mut q, (at, 0), At { k: [None; 16], f: 0, b: None, z: false });
    // the calls of each entry (the point and the return address), and the entries whose activations a point may be in: that is how a RET
    // finds its return points
    let mut calls: BTreeMap<u64, BTreeSet<(P, u64)>> = BTreeMap::new();
    let mut of: BTreeMap<P, BTreeSet<u64>> = BTreeMap::from([((at, 0), BTreeSet::from([at]))]);
    let mut rets: BTreeSet<u64> = BTreeSet::new();
    let mut edges: Edges = BTreeMap::new();
    let tag = |t: u64, f: u64| if recs.contains(&t) { t } else { f };
    // `x` goes on at `to`, in an activation of one of `own`
    let on = |st: &mut BTreeMap<P, At>, q: &mut VecDeque<P>, of: &mut BTreeMap<P, BTreeSet<u64>>, own: &BTreeSet<u64>, to: P, x: At| {
        let o = of.entry(to).or_default();
        let n = o.len();
        o.extend(own);
        if o.len() > n { q.push_back(to); }
        join(st, q, to, x);
    };
    let after = |x: &At| At { k: callee_saved(&x.k), f: x.f, b: None, z: false };
    while let Some(a) = q.pop_front() {
        assert!(a.1 < LIMIT, "{:x} in {}: the frame has no bound", a.0, p.name(a.0));
        let x = st[&a];
        let own = of[&a].clone();
        match p.next(a, &x) {
            Next::Go(gs) => {
                edges.insert(a, gs.iter().map(|g| ((g.to, g.d), false)).collect());
                for g in gs { on(&mut st, &mut q, &mut of, &own, (g.to, g.d), At { k: g.k, f: if g.d == 0 { tag(g.to, x.f) } else { x.f }, b: g.b, z: g.z }); }
            },
            Next::Call(t, n) => {
                edges.insert(a, vec![((t, 0), true)]);
                calls.entry(t).or_default().insert((a, n));
                on(&mut st, &mut q, &mut of, &BTreeSet::from([t]), (t, 0), At { k: x.k, f: tag(t, 0), b: None, z: false });
                if rets.contains(&t) { on(&mut st, &mut q, &mut of, &own, (n, a.1), after(&x)); }
            },
            Next::Ret => {
                assert_eq!(a.1, 0, "{:x} in {}: a return inside the frame", a.0, p.name(a.0));
                for e in own { if rets.insert(e) { for (c, n) in calls.get(&e).into_iter().flatten() {
                    let own = of[c].clone();
                    let x = after(&st[c]);
                    on(&mut st, &mut q, &mut of, &own, (*n, c.1), x);
                } } }
            },
            Next::End => {},
        }
    }
    // a return point follows its call at the same depth
    for (t, cs) in &calls { if rets.contains(t) { for (c, n) in cs { edges.get_mut(c).unwrap().push(((*n, c.1), false)); } } }
    let mut preds: BTreeMap<P, Vec<P>> = BTreeMap::new();
    for (a, es) in &edges { for e in es { preds.entry(e.0).or_default().push(*a); } }
    let mut ret: BTreeSet<P> = BTreeSet::new();
    let mut z: Vec<P> = st.keys().copied().filter(|a| matches!(p.ins(a.0).0, Instr::Ret)).collect();
    while let Some(a) = z.pop() {
        if ret.insert(a) { z.extend(preds.get(&a).into_iter().flatten().filter(|b| edges[b].iter().any(|e| e.0 == a && !e.1))); }
    }
    let mut per: BTreeMap<u64, u64> = recs.iter().map(|r| (*r, 0)).collect();
    for (t, cs) in &calls { if let Some(m) = per.get_mut(t) { for (c, _) in cs { if st[c].f == *t { *m = (*m).max(c.1 + 8); } } } }
    let mut left: BTreeMap<P, u64> = BTreeMap::new();
    let mut z: BTreeSet<P> = st.keys().copied().collect();
    let mut work = 0;
    while let Some(a) = z.pop_last() {
        work += 1;
        assert!(work < 200 * st.len(), "{:x} in {}: the stack has no bound", a.0, p.name(a.0));
        let f = st[&a].f;
        let mut v = below(&p.ins(a.0).0);
        for &(t, call) in edges.get(&a).into_iter().flatten() {
            let y = left.get(&t).copied().unwrap_or(0);
            let r = recs.contains(&t.0) && t.1 == 0;
            v = v.max(if call && f == t.0 { 0 } else {
                let y = if r && (call || f != t.0) { y + (AVL - 1) * per[&t.0] } else { y };
                (y + if call { 8 } else { t.1 }).saturating_sub(if call { 0 } else { a.1 })
            });
        }
        if left.get(&a) != Some(&v) { left.insert(a, v); z.extend(preds.get(&a).into_iter().flatten()); }
    }
    let k = |k: &K| k.iter().enumerate().filter_map(|(r, v)| v.map(|v| (r as u8, v))).collect();
    let pts = st.iter().map(|(a, x)| Pt { at: a.0, left: left[a], d: a.1, f: x.f, ret: ret.contains(a), k: k(&x.k), b: x.b, z: x.z }).collect();
    let recs = recs.iter().filter(|r| left.contains_key(&(**r, 0))).map(|r| Rec { f: *r, max: AVL, per: per[r], need: left[&(*r, 0)] }).collect();
    let tabs = p.tabs.iter().map(|(a, t)| Tab { at: *a, to: t.clone() }).collect();
    (Cert { pts, recs, tabs }, edges)
}

/// How far below `rsp` an operand of `i` lies.
fn below(i: &Instr) -> u64 {
    let o = |o: &Opnd| match o { Opnd::Mem(m) if !m.rip && m.index.is_none() && matches!(m.base, Some(Gpr::Rsp)) && m.disp < 0 => m.disp.unsigned_abs(), _ => 0 };
    match i {
        Instr::Alu { dst, src, .. } | Instr::Mov { dst, src, .. } | Instr::Sse { dst, src, .. } => o(dst).max(o(src)),
        Instr::Movx { src, .. } | Instr::MulDiv { src, .. } | Instr::Imul { src, .. } | Instr::Cmov { src, .. } | Instr::Scan { src, .. } | Instr::Push { src } => o(src),
        Instr::Sh { dst, .. } | Instr::Shd { dst, .. } | Instr::Un { dst, .. } | Instr::Bit { dst, .. } | Instr::Setcc { dst, .. } => o(dst),
        Instr::Xchg { a, .. } => o(a),
        _ => 0,
    }
}

fn setup() -> Option<(Image, BTreeMap<u64, String>)> {
    let Some(path) = std::env::var_os("X86_STATIC") else {
        eprintln!("skipped: X86_STATIC is not set");
        return None;
    };
    let img = read_elf(&std::fs::read(&path).unwrap()).expect("read_elf refuses the executable");
    let out = std::process::Command::new("nm").arg("--demangle").arg(&path).output().expect("nm");
    let syms = String::from_utf8(out.stdout).unwrap().lines().filter_map(|l| {
        let (a, n) = l.split_once(' ')?;
        Some((u64::from_str_radix(a, 16).ok()?, n.split_once(' ')?.1.to_string()))
    }).filter(|(a, _)| img.segs.iter().any(|g| g.x && *a >= g.vaddr && a - g.vaddr < g.memsz)).collect();
    Some((img, syms))
}

/// The functions that call themselves: found by looking at every direct call from code after a symbol to that symbol.
fn scan(p: &mut Prod) -> BTreeSet<u64> {
    let mut recs = BTreeSet::new();
    let ats: Vec<u64> = p.syms.keys().copied().collect();
    for (j, &f) in ats.iter().enumerate() {
        let end = ats.get(j + 1).copied().unwrap_or(u64::MAX);
        let mut a = f;
        while a < end {
            let Some((i, l)) = p.bytes(a, 15, true).and_then(|b| decode(b, a)) else { break };
            a += l as u64;
            match i {
                Instr::Lea { m, .. } if m.rip => { p.leas.insert(a.wrapping_add(m.disp as u64)); },
                Instr::Call { t: Target::Direct(t) } if t == f => { recs.insert(f); },
                _ => {},
            }
        }
    }
    recs
}

#[test]
fn the_static_executables_stack_is_bounded() {
    let Some((img, syms)) = setup() else { return };
    let at = *syms.iter().find(|x| x.1 == "_start").expect("_start").0;
    let mut p = Prod { img: &img, syms, leas: BTreeSet::new(), tabs: BTreeMap::new() };
    let recs = scan(&mut p);
    for r in &recs { let n = p.name(*r); assert!(n.contains("byteq::avl::") || WALKS.iter().any(|w| n.starts_with(w)), "{n} calls itself and walks no tree"); }
    let (mut c, edges) = produce(&mut p, at, &recs);
    let i = c.pts.iter().position(|x| x.at == at).unwrap();
    let bound = c.pts[i].left;
    println!("{} points, {} jump tables, {} functions that call themselves", c.pts.len(), c.tabs.len(), c.recs.len());
    let bad = first_bad(&img, &c);
    if bad < c.pts.len() { let x = &c.pts[bad]; panic!("refused at {:x} in {}: d {} left {} f {:x} ret {}", x.at, p.name(x.at), x.d, x.left, x.f, x.ret); }
    assert!(check_stack(&img, &c, at, bound));
    println!("the stack stays within {bound} bytes; the deepest calls:");
    let left: BTreeMap<P, u64> = c.pts.iter().map(|x| ((x.at, x.d), x.left)).collect();
    let fs: BTreeMap<P, u64> = c.pts.iter().map(|x| ((x.at, x.d), x.f)).collect();
    // follow the edges that need all their point needs, depth first
    let tight = |a: &P, e: &(P, bool)| {
        let r = c.recs.iter().find(|r| r.f == e.0.0 && e.0.1 == 0 && (e.1 || fs[a] != r.f));
        !(e.1 && e.0.0 == fs[a]) && left[&e.0] + r.map_or(0, |r| (r.max - 1) * r.per) + if e.1 { 8 } else { e.0.1 } == left[a] + if e.1 { 0 } else { a.1 }
    };
    let (mut z, mut seen) = (vec![((at, 0), 0)], BTreeSet::new());
    let mut chain: Vec<P> = vec![];
    while let Some((a, n)) = z.pop() {
        if !seen.insert(a) { continue; }
        chain.truncate(n);
        chain.push(a);
        if left[&a] == 0 || !edges.contains_key(&a) || !edges[&a].iter().any(|e| tight(&a, e)) { break; }
        for e in &edges[&a] { if tight(&a, e) { z.push((e.0, n + 1)); } }
    }
    let mut last = "";
    for a in &chain { if p.name(a.0) != last { last = p.name(a.0); println!("{:8} {last}", left[a]); } }
    assert!(bound <= LIMIT, "the stack may need {bound} bytes");
    // one byte less, a deeper activation or a constant changed is refused
    assert!(!check_stack(&img, &c, at, bound - 1));
    c.pts[i].left -= 8;
    assert!(!check_stack(&img, &c, at, bound));
    c.pts[i].left += 8;
    let j = c.pts.iter().position(|x| !x.k.is_empty() && x.d > 0).unwrap();
    c.pts[j].k[0].1 ^= 1;
    assert!(!check_stack(&img, &c, at, bound));
}
