//! **Two terms that are not the same, seen at a glance**: what each comes to where the leaves have some values or other that the facts allow. Most of what the producer asks is not so, and to look for a
//! proof of that by every rule costs more than all else. Where the facts about the leaves do not hold of the values tried, nothing is said: the rules are asked then.
use std::collections::{BTreeMap, BTreeSet};
use x86::tv_term::*;

/// The leaves of `t`: what no operation makes.
fn leaves(a: &Arena, t: usize, seen: &mut BTreeSet<usize>, v: &mut BTreeSet<usize>) {
    if !seen.insert(t) { return; }
    match a.ns[t] {
        Node::Const(_) => {}
        Node::Bin(_, x, y) => { leaves(a, x, seen, v); leaves(a, y, seen, v); }
        Node::Low(_, x) => leaves(a, x, seen, v),
        // a load is one with those from the same address
        Node::Load(_, x) => { v.insert(t); leaves(a, x, seen, v); }
        _ => { v.insert(t); }
    }
}

fn spread(k: u64) -> u64 {
    let x = k.wrapping_add(1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^ (x >> 27)
}

fn cut(n: u8, v: u64) -> u64 { if n >= 8 { v } else { v & ((1u64 << (8 * n)) - 1) } }

/// The variables that a fact says are others, each with that one.
fn told(a: &Arena, fs: &Vec<Fact>) -> BTreeMap<usize, usize> {
    let of = |f: &Fact| match a.ns[f.t] { Node::Bin(Op::Eq, x, y) if f.v == 1 => Some((x, y)), Node::Bin(Op::Xor, x, y) if f.v == 0 => Some((x, y)), _ => None };
    fs.iter().filter_map(of).filter(|(x, y)| x != y && matches!((a.ns[*x], a.ns[*y]), (Node::Var(_), Node::Var(_)))).map(|(x, y)| (x.max(y), x.min(y))).collect()
}

struct At<'a> { a: &'a Arena, fs: &'a Vec<Fact>, one: &'a BTreeMap<usize, usize>, seed: u64, v: BTreeMap<usize, u64>, bound: bool, few: u64 }

impl At<'_> {
    fn val(&mut self, t: usize) -> u64 {
        if let Some(v) = self.v.get(&t) { return *v; }
        if let Some(x) = self.one.get(&t) { let z = self.val(*x); self.v.insert(t, z); return z; }
        let z = match self.a.ns[t] {
            Node::Const(c) => c,
            Node::Bin(op, x, y) => { let (x, y) = (self.val(x), self.val(y)); op_x(op, x, y) }
            Node::Low(n, x) => cut(n, self.val(x)),
            // byte by byte: a word and its bytes are told apart by no other
            Node::Load(n, x) => {
                let p = self.val(x);
                // (`few`: one byte of so many is not 0, so that sums stay within a word)
                let z = (0..n as u64).fold(0, |z, j| { let q = p.wrapping_add(j); if self.few > 0 && q % self.few != 0 { return z; } z | (spread(q ^ self.seed) & 0xff) << (8 * j) });
                // (`bound`: within what the facts say of it, though its bytes read by themselves are not then)
                let (lo, hi) = if self.bound { range(self.a, self.fs, t) } else { (0, u64::MAX) };
                if lo <= z && z <= hi { z } else { lo + z % (hi - lo + 1) }
            }
            _ => {
                let (lo, hi) = range(self.a, self.fs, t);
                let r = spread(t as u64 ^ self.seed);
                let mut z = if self.few > 0 { let k = lo.saturating_add(r % (1 << 20) * 8); if k <= hi { k } else { lo + r % (hi - lo + 1) } } else { match self.seed % 4 { 0 => lo, 1 => hi, _ => if hi - lo == u64::MAX { r } else { lo + r % (hi - lo + 1) } } };
                // what is known of some of its bytes alone: of a truth value, say, that a call has given in a wider register, or of several there, a byte each
                let mut of: Vec<(u8, u64, usize)> = vec![];
                for f in self.fs {
                    let Node::Bin(Op::Eq | Op::Lt, l, _) = self.a.ns[f.t] else { continue };
                    let Node::Low(n, x) = self.a.ns[l] else { continue };
                    let (y, k) = match self.a.ns[x] { Node::Bin(Op::Shr, y, k) => match self.a.ns[k] { Node::Const(k) if k < 64 => (y, k), _ => continue }, _ => (x, 0) };
                    let y = match self.a.ns[y] { Node::Low(m, w) if n as u64 * 8 + k <= m as u64 * 8 => w, _ => y };
                    if y == t && !of.iter().any(|x| x.2 == l) { of.push((n, k, l)); }
                }
                for (n, k, l) in of {
                    let ((p, q), y) = (range(self.a, self.fs, l), cut(n, z >> k));
                    if p <= y && y <= q { continue; }
                    let to = if q == p { p } else { p + spread(r ^ k) % (q - p + 1) };
                    z = z - (y << k) + (to << k);
                }
                z
            }
        };
        self.v.insert(t, z);
        z
    }
}

/// What `f` gives of the states tried that every fact about something that `ts` are made of holds in, until it gives something.
fn first<R>(a: &Arena, fs: &Vec<Fact>, ts: &[usize], mut f: impl FnMut(&mut At) -> Option<R>) -> Option<R> {
    let (mut seen, mut of) = (BTreeSet::new(), BTreeSet::new());
    for t in ts { leaves(a, *t, &mut seen, &mut of); }
    let mut near: Option<Vec<&Fact>> = None;
    let one = told(a, fs);
    (0..12u64).find_map(|seed| {
        let mut at = At { a, fs, one: &one, seed: seed + 2, v: BTreeMap::new(), bound: false, few: 0 };
        let r = f(&mut at)?;
        let near = near.get_or_insert_with(|| fs.iter().filter(|f| !matches!(a.ns[f.t], Node::Can(..) | Node::Live(..))).filter(|f| { let (mut s, mut v) = (BTreeSet::new(), BTreeSet::new()); leaves(a, f.t, &mut s, &mut v); v.iter().any(|t| of.contains(t)) }).collect());
        near.iter().all(|f| at.val(f.t) == f.v).then_some(r)
    })
}

/// `x` is not `y` in some state that the facts allow, so no rule can show it is.
pub fn differ(a: &Arena, fs: &Vec<Fact>, x: usize, y: usize) -> bool { x != y && first(a, fs, &[x, y], |at| (at.val(x) != at.val(y)).then_some(())).is_some() }

/// `ef_same::same_val`, where a glance does not tell better.
pub fn same(a: &mut Arena, fs: &Vec<Fact>, x: usize, y: usize, depth: u8) -> bool { !differ(a, fs, x, y) && x86::ef_same::same_val(a, fs, x, y, depth) }

/// `ef_same::is_val`.
pub fn is(a: &mut Arena, fs: &Vec<Fact>, t: usize, v: u64) -> bool { first(a, fs, &[t], |at| (at.val(t) != v).then_some(())).is_none() && x86::ef_same::is_val(a, fs, t, v) }

/// `tv_case::decide`.
pub fn decide(a: &mut Arena, fs: &Vec<Fact>, t: usize) -> Option<u64> {
    let mut one = None;
    if first(a, fs, &[t], |at| { let v = at.val(t); match one { None => { one = Some(v); None } Some(w) => (v != w).then_some(()) } }).is_some() {
        // (the first of the two may be of a state that the facts do not allow)
        let w = one.unwrap();
        if first(a, fs, &[t], |at| (at.val(t) == w).then_some(())).is_some() { return None; }
    }
    x86::tv_case::decide(a, fs, t)
}

/// What terms come to in three states: two that are equal by any rule have the same, and others hardly ever.
pub fn prints(a: &Arena, fs: &Vec<Fact>, ts: impl Iterator<Item = usize> + Clone) -> Vec<[u64; 3]> {
    let mut r = vec![[0; 3]; ts.clone().count()];
    let one = told(a, fs);
    let at = |few: u64, seed: u64| At { a, fs, one: &one, seed, v: BTreeMap::new(), bound: true, few };
    // two with little in memory, where no sum has gone over, and one with a lot: each the first in which the most of the facts hold
    let hold = |few: u64, seed: u64| { let mut at = at(few, seed); fs.iter().filter(|f| !matches!(a.ns[f.t], Node::Can(..) | Node::Live(..)) && at.val(f.t) == f.v).count() };
    let held = |of: &[(u64, u64)]| -> Vec<(usize, (u64, u64))> { let mut v: Vec<_> = of.iter().map(|&(c, s)| (hold(c, s), (c, s))).collect(); v.sort_by_key(|x| std::cmp::Reverse(x.0)); v };
    let (few, many) = (held(&[(8, 2), (4, 3), (8, 6), (4, 7)]), held(&[(0, 2), (0, 3), (0, 6)]));
    // (one where fewer hold may tell apart what the facts make one)
    let (most, one) = if few[0].0 >= many[0].0 { few[0] } else { many[0] };
    let of = [few[0], few[1], many[0]].map(|x| if x.0 < most { one } else { x.1 });
    for (k, (few, seed)) in of.into_iter().enumerate() {
        let mut at = at(few, seed);
        for (i, t) in ts.clone().enumerate() { r[i][k] = at.val(t); }
    }
    r
}
