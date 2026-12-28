//! Two cuts at one place as one that both are cases of: terms that differ become variables, and of the facts those stay that hold of both. This is what ends a loop, and what keeps the ways
//! to one call from being told apart for ever. Nothing here is trusted: the walk checks that each way arrives at what this proposes.
use super::*;
use x86::tv_term::{bin_c, known, low};

/// The two sides, with the facts and the places that may be read of each, and the terms of the join. `ps[k]`: what variable `V_CUT + k` is on the one side and on the other.
/// `nums`: the arguments that one side knows as a number. `held`: the bytes that are in memory at places that have names. `plain`: the variables by what the facts of each side make of the two terms.
struct J<'a> { short: BTreeMap<(usize, usize), usize>, asked: &'static [u64], bounds: &'static [u64], a: [Arena; 2], f: [&'a Vec<Fact>; 2], ids: [Vec<usize>; 2], out: Arena, to: BTreeMap<(usize, usize), usize>, ps: Vec<(usize, usize)>, all: Vec<(usize, usize)>, words: Vec<(usize, usize)>, fours: Vec<(usize, usize)>, plain: BTreeMap<(usize, usize), usize>, held: [Vec<usize>; 2], busy: Vec<(usize, usize)>, open: Vec<(usize, usize)>, told: Vec<(usize, usize)>, nums: Vec<usize> }

/// A comparison, or whether one does not hold.
fn bit(a: &Arena, t: usize) -> bool { matches!(a.ns[t], Node::Bin(Op::Lt | Op::Slt | Op::Eq, ..)) }
/// `t` as a base, a counter with its stride, and a constant.
fn line(a: &Arena, t: usize) -> (Option<usize>, Option<(usize, u64)>, u64) {
    match a.ns[t] {
        Node::Bin(Op::Add, x, y) => {
            if let Node::Const(c) = a.ns[y] { let l = line(a, x); return (l.0, l.1, l.2.wrapping_add(c)); }
            for (x, y) in [(x, y), (y, x)] { if let Node::Bin(Op::Mul, v, z) = a.ns[y] { if let Node::Const(z) = a.ns[z] { let l = line(a, x); return if l.1.is_none() { (l.0, Some((v, z)), l.2) } else { (Some(x), Some((v, z)), 0) }; } } }
            (Some(t), None, 0)
        }
        Node::Const(c) => (None, None, c),
        Node::Bin(Op::Sub, x, y) if !matches!(a.ns[x], Node::Const(_)) => {
            let l = line(a, x);
            let (v, z) = match a.ns[y] { Node::Bin(Op::Mul, v, z) => match a.ns[z] { Node::Const(z) => (v, z), _ => (y, 1) }, _ => (y, 1) };
            if l.1.is_none() { (l.0, Some((v, z.wrapping_neg())), l.2) } else { (Some(t), None, 0) }
        }
        Node::Bin(Op::Mul, v, z) => if let Node::Const(z) = a.ns[z] { (None, Some((v, z)), 0) } else { (Some(t), None, 0) },
        _ => (Some(t), None, 0),
    }
}

/// What `t` is the sum of, and a constant.
/// Whether `t` is made of `y` and constants alone.
fn only(a: &Arena, t: usize, y: usize, fuel: u8) -> bool {
    t == y || fuel > 0 && match a.ns[t] { Node::Const(_) => true, Node::Low(_, x) => only(a, x, y, fuel - 1), Node::Bin(_, u, v) => only(a, u, y, fuel - 1) && only(a, v, y, fuel - 1), _ => false }
}
/// `t` in another arena, with `v` for `y`.
fn put(ns: &Vec<Node>, t: usize, y: usize, b: &mut Arena, v: usize) -> usize {
    if t == y { return v; }
    match ns[t] { Node::Low(k, x) => { let x = put(ns, x, y, b, v); low(b, k, x) } Node::Bin(p, l, r) => { let (l, r) = (put(ns, l, y, b, v), put(ns, r, y, b, v)); x86::tv_term::bin(b, p, l, r, 8) } Node::Const(c) => konst(b, c), _ => unreachable!() }
}
pub fn flat(a: &Arena, t: usize) -> (Vec<usize>, u64) {
    let (mut todo, mut v, mut c) = (vec![t], vec![], 0u64);
    while let Some(x) = todo.pop() { match a.ns[x] { Node::Bin(Op::Add, y, z) if v.len() + todo.len() < 8 => todo.extend([z, y]), Node::Const(k) => c = c.wrapping_add(k), _ => v.push(x) } }
    (v, c)
}

/// `x - (if x < c { 0 } else { c })`, as the machine's `cmovb` gives it.
fn ring(a: &mut Arena, x: usize, c: usize) -> usize {
    let zero = konst(a, 0);
    let b = x86::tv_term::bin(a, Op::Lt, x, c, 8);
    let m = x86::tv_term::bin(a, Op::Sub, zero, b, 8);
    let y = x86::tv_term::bin(a, Op::And, c, m, 8);
    let y = x86::tv_term::bin(a, Op::Xor, c, y, 8);
    x86::tv_term::bin(a, Op::Sub, x, y, 8)
}

/// The term without the number added to it.
fn plus(a: &Arena, t: usize) -> usize { match a.ns[t] { Node::Bin(Op::Add, x, c) if matches!(a.ns[c], Node::Const(_)) => x, _ => t } }

impl J<'_> {
    /// The term for the pair over the variables that there are.
    fn exact(&mut self, o: usize, n: usize) -> Option<usize> {
        if let Some(x) = self.to.get(&(o, n)) { return Some(*x); }
        let k = match (self.a[0].ns[o], self.a[1].ns[n]) {
            (Node::Var(i), Node::Var(j)) if i == j && i < V_CUT => Node::Var(i),
            (Node::Const(c), Node::Const(d)) if c == d => Node::Const(c),
            (Node::Low(k, x), Node::Low(j, y)) if k == j => Node::Low(k, self.exact(x, y)?),
            (Node::Bin(p, x, y), Node::Bin(q, u, v)) if p == q => { let x = self.exact(x, u)?; let y = self.exact(y, v)?; let r = fold(&mut self.out, p, x, y); self.to.insert((o, n), r); return Some(r); }
            _ => return None,
        };
        let r = intern(&mut self.out, k);
        self.to.insert((o, n), r);
        Some(r)
    }
    fn term(&mut self, o: usize, n: usize) -> usize {
        if let Some(x) = self.exact(o, n) { return x; }
        let w = (plain_num(&mut self.a[0], self.f[0], o), plain_num(&mut self.a[1], self.f[1], n));
        if w != (o, n) { let r = self.term(w.0, w.1); self.to.insert((o, n), r); return r; }
        // a pair that is told by others which are told by it gets a name
        if self.open.contains(&(o, n)) { return self.name(o, n); }
        self.open.push((o, n));
        let r = self.told_by(o, n);
        self.open.pop();
        self.to.get(&(o, n)).copied().unwrap_or(r)
    }
    fn name(&mut self, o: usize, n: usize) -> usize {
        let c = (x86::tv_mx::simp(&mut self.a[0], self.f[0], o, 16), x86::tv_mx::simp(&mut self.a[1], self.f[1], n, 16));
        let r = intern(&mut self.out, Node::Var(V_CUT + self.ps.len()));
        self.ps.push((o, n));
        self.ids[0].push(o);
        self.ids[1].push(n);
        self.plain.insert(c, r);
        self.to.insert((o, n), r);
        r
    }
    fn told_by(&mut self, o: usize, n: usize) -> usize {
        if let (Node::Bin(Op::Add, x, y), Node::Bin(Op::Add, u, v)) = (self.a[0].ns[o], self.a[1].ns[n]) {
            if let Some(c) = self.exact(y, v).filter(|c| matches!(self.out.ns[*c], Node::Const(_))) { let x = self.term(x, u); let r = fold(&mut self.out, Op::Add, x, c); self.to.insert((o, n), r); return r; }
        }
        // one number less a pair: how many rounds are left, counted below 0
        if let (Node::Bin(Op::Sub, x, y), Node::Bin(Op::Sub, u, v)) = (self.a[0].ns[o], self.a[1].ns[n]) {
            if let Some(c) = self.exact(x, u).filter(|c| matches!(self.out.ns[*c], Node::Const(_))) { let y = self.term(y, v); let r = intern(&mut self.out, Node::Bin(Op::Sub, c, y)); self.to.insert((o, n), r); return r; }
        }
        // a mask and what it leaves out
        if let (Node::Bin(Op::Xor, x, y), Node::Bin(Op::Xor, u, v)) = (self.a[0].ns[o], self.a[1].ns[n]) {
            if let Some(c) = self.exact(y, v).filter(|c| matches!(self.out.ns[*c], Node::Const(_)) && self.all.contains(&(x, u))) { let x = self.term(x, u); let r = intern(&mut self.out, Node::Bin(Op::Xor, x, c)); self.to.insert((o, n), r); return r; }
        }
        for i in 0..self.all.len() {
            let (p, q) = self.all[i];
            if (p, q) == (o, n) { continue; }
            for k in [1, 2, 4] {
                if low(&mut self.a[0], k, p) == o && low(&mut self.a[1], k, q) == n && !(low(&mut self.a[0], k, o) == p && low(&mut self.a[1], k, n) == q) {
                    let x = self.term(p, q);
                    let r = intern(&mut self.out, Node::Low(k, x));
                    self.to.insert((o, n), r);
                    return r;
                }
            }
        }
        // the same two values, written otherwise
        let c = (x86::tv_mx::simp(&mut self.a[0], self.f[0], o, 16), x86::tv_mx::simp(&mut self.a[1], self.f[1], n, 16));
        if let (Node::Const(x), Node::Const(y)) = (self.a[0].ns[c.0], self.a[1].ns[c.1]) {
            if x == y { let r = intern(&mut self.out, Node::Const(x)); self.to.insert((o, n), r); return r; }
        }
        if let Some(r) = self.plain.get(&c).copied().or_else(|| (c != (o, n)).then(|| self.to.get(&c).copied()).flatten()) { self.to.insert((o, n), r); return r; }
        // or an argument, which each side knows as another number, or which one side has itself: a loop's counter where it ends
        let args: Vec<usize> = (V_GPR..V_GPR + 16).filter(|k| self.nums.contains(k) || self.ids[0][*k] == o || self.ids[1][*k] == n).collect();
        for k in args {
            let mut same = |s: usize, t: usize| { let v = self.ids[s][k]; if t == v { return true; } let q = if let Node::Const(_) = self.a[s].ns[t] { (v, t) } else { (t, v) }; let q = x86::tv_term::bin(&mut self.a[s], Op::Eq, q.0, q.1, 8); super::trial::decide(&mut self.a[s], self.f[s], q) == Some(1) };
            if same(0, o) && same(1, n) { let r = var(&mut self.out, k); self.to.insert((o, n), r); return r; }
        }
        // (a difference of two words says more than what the choices of one side come to, or than that two are the same where the way ends)
        if !self.busy.contains(&(o, n)) {
            self.busy.push((o, n));
            let r = self.left(o, n);
            self.busy.pop();
            if let Some(r) = r { self.to.insert((o, n), r); return r; }
        }
        // or another pair, one side of which is written with such an argument
        if !self.nums.is_empty() && !self.busy.contains(&(o, n)) {
            let of = |a: &Arena, t: usize, ns: &[usize], ids: &[usize]| flat(a, t).0.iter().any(|x| ns.iter().any(|k| ids[*k] == *x));
            for i in 0..self.all.len() {
                let w = self.all[i];
                if w == (o, n) || !of(&self.a[0], w.0, &self.nums, &self.ids[0]) && !of(&self.a[1], w.1, &self.nums, &self.ids[1]) { continue; }
                let mut same = |s: usize, t: usize, u: usize| { if t == u { return true; } let q = x86::tv_term::bin(&mut self.a[s], Op::Sub, t, u, 8); let q = x86::tv_mx::simp(&mut self.a[s], self.f[s], q, 16); self.a[s].ns[q] == Node::Const(0) };
                if !same(0, o, w.0) || !same(1, n, w.1) { continue; }
                self.busy.push((o, n));
                let r = self.term(w.0, w.1);
                self.busy.pop();
                if let Some(x) = self.to.get(&(o, n)) { return *x; }
                self.to.insert((o, n), r);
                return r;
            }
        }
        // or one that is the same on one side and, by the facts, on the other: a counter that has come to the count, where the other way had neither
        for s in 0..2 {
            let ([t, u], e) = ([o, n], 1 - s);
            let (c, z) = if s == 0 { (t, u) } else { (u, t) };
            if self.busy.contains(&(o, n)) || !matches!(self.a[s].ns[c], Node::Const(_) | Node::Var(_)) || !matches!(self.a[e].ns[z], Node::Var(_) | Node::Bin(Op::Add | Op::Sub, ..)) { continue; }
            let ws: Vec<(usize, usize)> = self.all.iter().chain(&self.ps).copied().collect();
            for w in ws {
                let (x, y) = if s == 0 { w } else { (w.1, w.0) };
                if w == (o, n) || x != c || self.busy.contains(&w) || y == z || matches!(self.a[s].ns[c], Node::Const(_)) && ![y, z].iter().any(|t| matches!(self.a[e].ns[*t], Node::Var(_))) || !matches!(self.a[e].ns[y], Node::Var(_) | Node::Bin(Op::Add | Op::Sub, ..)) { continue; }
                let q = x86::tv_term::bin(&mut self.a[e], Op::Eq, z, y, 8);
                if super::trial::decide(&mut self.a[e], self.f[e], q) != Some(1) { continue; }
                self.busy.push((o, n));
                let r = self.term(w.0, w.1);
                self.busy.pop();
                if let Some(x) = self.to.get(&(o, n)) { return *x; }
                self.to.insert((o, n), r);
                return r;
            }
        }
        // before it is counted from another pair that has no name yet
        if !self.busy.contains(&(o, n)) {
            self.busy.push((o, n));
            let r = self.summed(o, n).or_else(|| self.added(o, n));
            self.busy.pop();
            if let Some(r) = r { self.to.insert((o, n), r); return r; }
        }
        // numbers on one side, and as far from another pair on both: two counters of one loop where it is entered at a known round
        let apart = |a: &Arena, t: usize| match a.ns[t] { Node::Bin(Op::Add, x, c) => if let Node::Const(c) = a.ns[c] { (x, c) } else { (t, 0) }, _ => (t, 0) };
        for s in 0..2 {
            let ([t, u], e) = ([o, n], 1 - s);
            let (c, z) = if s == 0 { (t, u) } else { (u, t) };
            let (Node::Const(c), false) = (self.a[s].ns[c], matches!(self.a[e].ns[z], Node::Const(_))) else { continue };
            let (b, k) = apart(&self.a[e], z);
            for i in 0..self.all.len() {
                let w = self.all[i];
                if w == (o, n) || self.busy.contains(&w) { continue; }
                let (x, y) = if s == 0 { w } else { (w.1, w.0) };
                let Node::Const(x) = self.a[s].ns[x] else { continue };
                let (g, l) = apart(&self.a[e], y);
                if g != b || c == x || c.wrapping_sub(x) != k.wrapping_sub(l) { continue; }
                self.busy.push((o, n));
                let r = self.term(w.0, w.1);
                self.busy.pop();
                if let Some(x) = self.to.get(&(o, n)) { return *x; }
                let r = bin_c(&mut self.out, Op::Add, r, c.wrapping_sub(x), 8);
                self.to.insert((o, n), r);
                return r;
            }
        }
        // one is a sum with a constant: the same sum of a pair that there is, though on the other side it may be written otherwise, or be a constant itself
        let sum = |a: &Arena, t: usize| { let (k, x) = match a.ns[t] { Node::Low(k, x) => (k, x), _ => (8, t) }; match a.ns[x] { Node::Bin(Op::Add, _, c) => if let Node::Const(c) = a.ns[c] { Some((k, c)) } else { None }, _ => None } };
        for (k, c) in [sum(&self.a[0], o), sum(&self.a[1], n)].into_iter().flatten() {
            for i in 0..self.all.len() {
                let (p, q) = self.all[i];
                if (p, q) == (o, n) || self.busy.contains(&(p, q)) { continue; }
                let mut same = |s: usize, u: usize, t: usize| { let y = bin_c(&mut self.a[s], Op::Add, u, c, 8); let y = low(&mut self.a[s], k, y); let d = deep(&self.a[s], u) | deep(&self.a[s], t); super::trial::same(&mut self.a[s], self.f[s], y, t, d) };
                if !same(0, p, o) || !same(1, q, n) { continue; }
                self.busy.push((o, n));
                let x = self.term(p, q);
                self.busy.pop();
                if let Some(x) = self.to.get(&(o, n)) { return *x; }
                let r = bin_c(&mut self.out, Op::Add, x, c, 8);
                let r = low(&mut self.out, k, r);
                self.to.insert((o, n), r);
                return r;
            }
        }
        // the low bytes of a pair that there is, as the facts tell
        let top = [(0, o), (1, n)].into_iter().map(|(s, t)| x86::tv_term::range(&self.a[s], self.f[s], t).1).max().unwrap();
        if let Some(k) = [(1, 0xff), (2, 0xffff), (4, 0xffff_ffffu64)].into_iter().find(|x| top <= x.1).map(|x| x.0) {
            for i in 0..self.all.len() {
                let (p, q) = self.all[i];
                if (p, q) == (o, n) || self.busy.contains(&(p, q)) || x86::tv_term::range(&self.a[0], self.f[0], p).1.max(x86::tv_term::range(&self.a[1], self.f[1], q).1) <= top { continue; }
                let mut same = |s: usize, u: usize, t: usize| { let y = low(&mut self.a[s], k, u); let d = deep(&self.a[s], u) | deep(&self.a[s], t); super::trial::same(&mut self.a[s], self.f[s], y, t, d) };
                if !same(0, p, o) || !same(1, q, n) { continue; }
                self.busy.push((o, n));
                let x = self.term(p, q);
                self.busy.pop();
                if let Some(x) = self.to.get(&(o, n)) { return *x; }
                let r = low(&mut self.out, k, x);
                self.to.insert((o, n), r);
                return r;
            }
        }
        if let Some(r) = self.ringed(o, n) { return r; }
        if let Some(r) = self.chosen(o, n) { self.to.insert((o, n), r); return r; }
        if let Some(r) = self.wrapped(o, n) { self.to.insert((o, n), r); return r; }
        if !self.busy.contains(&(o, n)) {
            self.busy.push((o, n));
            // (where another word is one less this, this is the counter: a guess at it would name the other first)
            let r = if self.lent(o, n) { Some(self.name(o, n)) } else { self.strided(o, n) };
            self.busy.pop();
            if let Some(r) = r { self.to.insert((o, n), r); return r; }
        }
        if let Some(r) = self.short(o, n) { self.to.insert((o, n), r); return r; }
        // it may have been named on the way
        if let Some(x) = self.to.get(&(o, n)) { return *x; }
        if top <= 1 { if let Some(r) = self.either(o, n) { self.to.insert((o, n), r); return r; } }
        if top <= 0xff { if let Some(r) = self.larger(o, n).or_else(|| self.next(o, n)) { self.to.insert((o, n), r); return r; } }
        if !self.busy.contains(&(o, n)) {
            self.busy.push((o, n));
            let r = self.added(o, n);
            self.busy.pop();
            if let Some(r) = r { self.to.insert((o, n), r); return r; }
        }
        if let Some(r) = self.computed(o, n) { self.to.insert((o, n), r); return r; }
        self.name(o, n)
    }
    /// What one side works out of another pair and constants alone is so worked out on the other: an index into a table of tables, 0 where the loop is entered.
    fn computed(&mut self, o: usize, n: usize) -> Option<usize> {
        if self.busy.contains(&(o, n)) { return None; }
        let mut tries = 0;
        for e in [1, 0] {
            let (z, c) = if e == 1 { (n, o) } else { (o, n) };
            if !matches!(self.a[e].ns[z], Node::Bin(Op::Add | Op::Mul | Op::Shr | Op::And | Op::Shl, ..)) || matches!(self.a[e].ns[z], Node::Bin(Op::Add, x, k) if matches!((&self.a[e].ns[x], &self.a[e].ns[k]), (Node::Var(_), Node::Const(_)))) { continue; }
            for i in 0..self.all.len() {
                let w = self.all[i];
                let (y, x) = if e == 1 { (w.1, w.0) } else { w };
                if w == (o, n) || y == z || self.busy.contains(&w) || !matches!(self.a[e].ns[y], Node::Var(_) | Node::Bin(Op::Add, ..)) || !only(&self.a[e], z, y, 12) { continue; }
                tries += 1;
                if tries > 6 { return None; }
                let t = put(&self.a[e].ns.clone(), z, y, &mut self.a[1 - e], x);
                // (two sums are looked at from 1 on)
                if !super::trial::same(&mut self.a[1 - e], self.f[1 - e], t, c, 1) { continue; }
                self.busy.push((o, n));
                let v = self.term(w.0, w.1);
                self.busy.pop();
                if let Some(x) = self.to.get(&(o, n)) { return Some(*x); }
                return Some(put(&self.a[e].ns.clone(), z, y, &mut self.out, v));
            }
        }
        None
    }
    /// The place in a ring on both sides, made in one way of pairs that have names or that memory tells.
    fn ringed(&mut self, o: usize, n: usize) -> Option<usize> {
        let is = |a: &Arena, t: usize| matches!(a.ns[t], Node::Bin(Op::Sub, ..)) && chooses(a, t, 4);
        if !is(&self.a[0], o) || !is(&self.a[1], n) { return None; }
        let (mut todo, mut of) = (vec![(o, n)], vec![]);
        while let Some((x, y)) = todo.pop() {
            match (self.a[0].ns[x], self.a[1].ns[y]) {
                (Node::Bin(p, x, u), Node::Bin(q, y, v)) if p == q && todo.len() < 12 => todo.extend([(u, v), (x, y)]),
                _ => { alike(self, x, y, 0)?; if !of.contains(&(x, y)) { of.push((x, y)); } }
            }
        }
        for w in of { self.term(w.0, w.1); }
        self.exact(o, n)
    }
    /// The pair as the sum of two that MIR has as words, and a constant: the machine's place in an array where MIR has the place that a copy begins at and a counter, though on one side one of them is
    /// a number and the sum is written without it.
    fn added(&mut self, o: usize, n: usize) -> Option<usize> {
        // a number on one side alone: `n | 1` is `n + (0 | 1)` where the path to the second round has `n` as 0
        let one = matches!(self.a[0].ns[o], Node::Const(_)) != matches!(self.a[1].ns[n], Node::Const(_));
        // the sum of two of which each is 0 on one side: `(o | 0) + (0 | n)`
        let nil = |a: &Arena, t: usize| matches!(a.ns[t], Node::Const(0));
        let free = |w: &&(usize, usize)| **w != (o, n) && !self.busy.contains(*w);
        let x = self.words.iter().filter(free).find(|w| w.0 == o && nil(&self.a[1], w.1)).copied();
        let y = self.words.iter().filter(free).find(|w| nil(&self.a[0], w.0) && w.1 == n).copied();
        if let (Some(x), Some(y), false) = (x, y, one) {
            let (u, w) = (self.term(x.0, x.1), self.term(y.0, y.1));
            return Some(x86::tv_term::bin(&mut self.out, Op::Add, u, w, 8));
        }
        if !one && ![(0, o), (1, n)].iter().any(|(s, t)| matches!(self.a[*s].ns[*t], Node::Bin(Op::Add | Op::Sub, ..))) { return None; }
        let ws: Vec<_> = self.words.iter().copied().filter(|w| *w != (o, n) && !self.busy.contains(w) && !(matches!(self.a[0].ns[w.0], Node::Const(_)) && matches!(self.a[1].ns[w.1], Node::Const(_)) && w.0 == w.1)).collect();
        for (i, x) in ws.iter().enumerate() { for y in &ws[i + 1..] {
            if x == y { continue; }
            let mut less = |s: usize, t: usize, x: usize, y: usize| { let u = x86::tv_term::bin(&mut self.a[s], Op::Add, x, y, 8); let d = x86::tv_lin::diff(&self.a[s], t, u); if d.ts.is_empty() { return Some(d.k); }
                // one of them may be a number there: a length that the path fixes
                let mut num = |t: usize| {
                    if matches!(self.a[s].ns[t], Node::Const(_)) { return t; }
                    // (once for each term: it is asked for with every other)
                    if let Some(r) = self.short.get(&(s, t)) { return *r; }
                    let q = bin_c(&mut self.a[s], Op::Eq, t, 0, 8);
                    let r = if super::trial::decide(&mut self.a[s], self.f[s], q) == Some(1) { konst(&mut self.a[s], 0) } else { x86::tv_mx::simp(&mut self.a[s], self.f[s], t, 16) };
                    self.short.insert((s, t), r);
                    r
                };
                let (t, x, y) = (num(t), num(x), num(y));
                let u = x86::tv_term::bin(&mut self.a[s], Op::Add, x, y, 8); let d = x86::tv_lin::diff(&self.a[s], t, u); d.ts.is_empty().then_some(d.k) };
            let (Some(c), Some(d)) = (less(0, o, x.0, y.0), less(1, n, x.1, y.1)) else { continue };
            if c != d || c.min(c.wrapping_neg()) > 0x10 { continue; }
            let (u, w) = (self.term(x.0, x.1), self.term(y.0, y.1));
            let r = x86::tv_term::bin(&mut self.out, Op::Add, u, w, 8);
            return Some(bin_c(&mut self.out, Op::Add, r, c, 8));
        } }
        None
    }
    /// A sum of three words or more, or less some of them, the same ones on both sides: how far a reader is behind what it has read one by one, and what it has left.
    fn summed(&mut self, o: usize, n: usize) -> Option<usize> {
        let (x, c) = self.signed(0, o);
        let (mut y, d) = self.signed(1, n);
        if x.len() < 3 || x.len() != y.len() || c != d || !x.iter().any(|x| x.1) { return None; }
        let mut ws = vec![];
        for x in x { let k = y.iter().position(|y| x.1 == y.1 && self.words.contains(&(x.0, y.0)) && !self.busy.contains(&(x.0, y.0)))?; ws.push((x.0, y.remove(k).0, x.1)); }
        ws.sort_by_key(|w| !w.2);
        let mut r = None;
        for w in ws { let t = self.term(w.0, w.1); r = Some(match r { Some(r) => x86::tv_term::bin(&mut self.out, if w.2 { Op::Add } else { Op::Sub }, r, t, 8), None => t }); }
        r.map(|r| bin_c(&mut self.out, Op::Add, r, c, 8))
    }
    /// What `t` is the sum of, down to the words of the side `s`, each with whether it is added, and a constant.
    fn signed(&self, s: usize, t: usize) -> (Vec<(usize, bool)>, u64) {
        let (a, mut todo, mut v, mut c) = (&self.a[s], vec![(t, true)], vec![], 0u64);
        while let Some((x, up)) = todo.pop() {
            let word = x != t && self.words.iter().any(|w| [w.0, w.1][s] == x);
            match a.ns[x] {
                Node::Const(k) => c = if up { c.wrapping_add(k) } else { c.wrapping_sub(k) },
                Node::Bin(Op::Add, y, z) if !word && v.len() + todo.len() < 8 => todo.extend([(z, up), (y, up)]),
                Node::Bin(Op::Sub, y, z) if !word && v.len() + todo.len() < 8 => todo.extend([(z, !up), (y, up)]),
                _ => v.push((x, up)),
            }
        }
        (v, c)
    }
    /// Two numbers, one for each way that a comparison went, as MIR has them where it has gone by it: `x + (y - x) * (it did not hold)`. Not two that follow each other or begin at 0, as those of a counter do.
    fn chosen(&mut self, o: usize, n: usize) -> Option<usize> {
        if !self.words.contains(&(o, n)) { return None; }
        let num = |a: &Arena, t: usize| if let Node::Const(c) = a.ns[t] { Some(c) } else { None };
        let (x, y) = match (num(&self.a[0], o), num(&self.a[1], n)) {
            (Some(x), Some(y)) => (x, y),
            (None, None) => return None,
            // one side has it so already
            (_, y) => {
                let s = if y.is_some() { 0 } else { 1 };
                let t = [o, n][s];
                if !chooses(&self.a[s], t, 4) && !matches!(self.a[s].ns[t], Node::Bin(Op::Add, z, c) if num(&self.a[s], c).is_some() && matches!(self.a[s].ns[z], Node::Bin(Op::Mul, b, k) if num(&self.a[s], k).is_some() && bit(&self.a[s], b))) { return None; }
                let r = self.over(s, t)?;
                let u = self.back(1 - s, r)?;
                return super::trial::same(&mut self.a[1 - s], self.f[1 - s], u, [o, n][1 - s], 1).then_some(r);
            },
        };
        if x.abs_diff(y) < 2 || x.min(y) == 0 || x.max(y) >= 1 << 32 { return None; }
        // the test that both sides came by, with two outcomes, before one that only happens to be true of one of them; an order with a number that the machine's code compares with before one with another; and the last of them
        let test = |a: &Arena, f: &Fact| match a.ns[f.t] { Node::Bin(p @ (Op::Lt | Op::Slt | Op::Eq), _, c) if f.v < 2 => num(a, c).map(|c| (p as u8, c, f.v)), _ => None };
        let of: [Vec<_>; 2] = [0, 1].map(|s| self.f[s].iter().map(|f| test(&self.a[s], f)).collect());
        let mut on: Vec<(bool, bool, usize, usize)> = vec![];
        for s in 0..2 { for (i, t) in of[s].iter().enumerate() { if let Some((p, c, v)) = t { on.push((of[1 - s].contains(&Some((*p, *c, 1 - v))), *p != Op::Eq as u8 && self.asked.contains(c), i, s)); } } }
        on.sort_by(|x, y| y.cmp(x));
        for (_, _, i, s) in on { {
            let f = Fact { t: self.f[s][i].t, v: self.f[s][i].v };
            let Node::Bin(p @ (Op::Lt | Op::Slt | Op::Eq), u, c) = self.a[s].ns[f.t] else { continue };
            // of a term that is no such answer itself, and a constant
            if f.v > 1 || bit(&self.a[s], u) || matches!(self.a[s].ns[u], Node::Low(1, _) | Node::Load(..)) || num(&self.a[s], c).is_none() { continue; }
            let Some(c) = num(&self.a[s], c) else { continue };
            // two pairs may be one term on this side
            let ys: std::collections::BTreeSet<usize> = self.to.iter().filter(|(p, _)| [p.0, p.1][s] == u).map(|x| *x.1).collect();
            for z in ys.into_iter().take(6) {
            let q = bin_c(&mut self.out, p, z, c, 8);
            let Some(b) = self.back(1 - s, q) else { continue };
            if !super::trial::is(&mut self.a[1 - s], self.f[1 - s], b, 1 - f.v) { continue; }
            // `x` is what side 0 has: where it holds there, what is added is 0 when it does
            let holds = if s == 0 { f.v == 1 } else { f.v == 0 };
            let (yes, no) = if holds { (x, y) } else { (y, x) };
            let b = bin_c(&mut self.out, Op::Eq, q, 0, 8);
            let t = bin_c(&mut self.out, Op::Mul, b, no.wrapping_sub(yes), 8);
            return Some(bin_c(&mut self.out, Op::Add, t, yes, 8));
            }
        } }
        None
    }
    /// A truth value that MIR has where it went by a first one and came to the second only for want of it, and the machine as the two, each made whether or not it is needed.
    fn either(&mut self, o: usize, n: usize) -> Option<usize> {
        if self.busy.contains(&(o, n)) || matches!((self.a[0].ns[o], self.a[1].ns[n]), (Node::Const(_), Node::Const(_))) { return None; }
        // the words whose low bytes are truth values
        let mut of: Vec<((usize, usize), usize, usize)> = vec![];
        for (p, q) in self.all.clone() {
            if (p, q) == (o, n) || self.busy.contains(&(p, q)) || matches!((self.a[0].ns[p], self.a[1].ns[q]), (Node::Const(_), Node::Const(_))) { continue; }
            let (x, y) = (low(&mut self.a[0], 1, p), low(&mut self.a[1], 1, q));
            if (x, y) == (o, n) || of.iter().any(|w| (w.1, w.2) == (x, y)) { continue; }
            // (or bytes that a side has it made of already)
            let part = |a: &Arena, t: usize, x: usize| matches!(a.ns[t], Node::Bin(Op::Or | Op::And, u, w) if u == x || w == x);
            let bound = |s: usize, x: usize| x86::tv_term::range(&self.a[s], self.f[s], x).1 <= 1;
            if part(&self.a[0], o, x) || part(&self.a[1], n, y) || bound(0, x) && bound(1, y) { of.push(((p, q), x, y)); }
        }
        if of.len() > 12 { return None; }
        for op in [Op::Or, Op::And] { for i in 0..of.len() { for j in 0..i {
            let mut same = |s: usize, x: usize, y: usize, t: usize| {
                // (the greater of two is what either holds, and an earlier join may have said no more than which is the greater)
                for (x, y) in [(x, y), (y, x)] {
                    if t != x { continue; }
                    let (u, w) = if op == Op::Or { (x, y) } else { (y, x) };
                    let l = x86::tv_term::bin(&mut self.a[s], Op::Lt, u, w, 8);
                    if super::trial::is(&mut self.a[s], self.f[s], l, 0) { return true; }
                }
                if x86::tv_term::bin(&mut self.a[s], op, y, x, 8) == t { return true; }
                let z = x86::tv_term::bin(&mut self.a[s], op, x, y, 8);
                super::trial::same(&mut self.a[s], self.f[s], z, t, x86::ef_same::NEST)
            };
            if !same(0, of[i].1, of[j].1, o) || !same(1, of[i].2, of[j].2, n) { continue; }
            self.busy.push((o, n));
            let (x, y) = (self.term(of[i].0.0, of[i].0.1), self.term(of[j].0.0, of[j].0.1));
            self.busy.pop();
            if let Some(x) = self.to.get(&(o, n)) { return Some(*x); }
            let (x, y) = (low(&mut self.out, 1, x), low(&mut self.out, 1, y));
            return Some(x86::tv_term::bin(&mut self.out, op, x, y, 8));
        } } }
        None
    }
    /// Whether the pair is a number on each side, not the same, and two other words are one the other less it.
    fn lent(&mut self, o: usize, n: usize) -> bool {
        if !matches!((self.a[0].ns[o], self.a[1].ns[n]), (Node::Const(x), Node::Const(y)) if x != y) || !self.words.contains(&(o, n)) { return false; }
        let ws = self.words.clone();
        ws.iter().any(|x| x.0 == x.1 && !matches!(self.a[0].ns[x.0], Node::Const(_)) && ws.iter().any(|l| l != x && l.0 != l.1 && [(0, o, x.0, l.0), (1, n, x.1, l.1)].into_iter().all(|(s, y, x, l)| {
            let u = x86::tv_term::bin(&mut self.a[s], Op::Sub, x, y, 8);
            let d = x86::tv_lin::diff(&self.a[s], l, u);
            d.ts.is_empty() && d.k == 0
        })))
    }
    /// The pair as one number that MIR has less another, and a constant: how many rounds the machine has left, where MIR has their count and which it is in.
    fn left(&mut self, o: usize, n: usize) -> Option<usize> {
        let fixed = |a: &Arena, t: usize| matches!(a.ns[t], Node::Const(_));
        if fixed(&self.a[0], o) && fixed(&self.a[1], n) { return None; }
        // (in a register of 4 bytes the difference is cut to these)
        let half = |a: &Arena, t: usize| match a.ns[t] { Node::Low(4, x) => (x, true), _ => (t, false) };
        let whole = (o, n);
        let ((o, h0), (n, h1)) = (half(&self.a[0], o), half(&self.a[1], n));
        if ![(0, o), (1, n)].iter().any(|(s, t)| matches!(self.a[*s].ns[*t], Node::Bin(Op::Add | Op::Sub, ..))) { return None; }
        // (the count may be in memory only)
        let mut ws: Vec<_> = self.words.iter().copied().filter(|w| *w != whole && !self.busy.contains(w)).collect();
        if h0 || h1 { for w in self.fours.iter().chain(&self.told) { if *w != whole && !self.busy.contains(w) && !ws.contains(w) { ws.push(*w); } } }
        // not one number on both sides: that is no counter
        let mut sum = |s: usize, t: usize| x86::tv_mx::simp(&mut self.a[s], self.f[s], t, 16);
        let ws: Vec<_> = ws.into_iter().map(|w| (w, [sum(0, w.0), sum(1, w.1)])).collect();
        let to = [sum(0, o), sum(1, n)];
        for (y, yt) in &ws {
            if fixed(&self.a[0], y.0) && fixed(&self.a[1], y.1) && self.a[0].ns[y.0] == self.a[1].ns[y.1] { continue; }
            for (x, xt) in &ws {
                if x == y || fixed(&self.a[0], x.0) || fixed(&self.a[1], x.1) { continue; }
                let mut less = |s: usize| {
                    let u = x86::tv_term::bin(&mut self.a[s], Op::Sub, xt[s], yt[s], 8);
                    let d = x86::tv_lin::diff(&self.a[s], to[s], u);
                    d.ts.is_empty().then_some(d.k)
                };
                let Some(c) = less(0) else { continue };
                if c.min(c.wrapping_neg()) > 1 || less(1) != Some(c) { continue; }
                let (u, w) = (self.term(x.0, x.1), self.term(y.0, y.1));
                let r = x86::tv_term::bin(&mut self.out, Op::Sub, u, w, 8);
                let r = bin_c(&mut self.out, Op::Add, r, c, 8);
                return Some(if h0 || h1 { low(&mut self.out, 4, r) } else { r });
            }
        }
        None
    }
    /// A place in a ring: `x`, or `x - c` where it is not below the length `c`. MIR has gone one of two ways, and the machine has `x` and a selection still.
    fn wrapped(&mut self, o: usize, n: usize) -> Option<usize> {
        for s in 0..2 {
            let Node::Bin(Op::Sub, x, c) = self.a[s].ns[[o, n][s]] else { continue };
            let e = 1 - s;
            // (a pair that there is, or a sum of such: what the ring begins at may stand in memory alone)
            // (or that one is a place in the ring as this makes it)
            let y = match self.a[e].ns[[o, n][e]] { Node::Bin(Op::Sub, y, d) if matches!(self.a[e].ns[d], Node::Bin(Op::Xor, ..)) => y, _ => [o, n][e] };
            let xs = { let mut v = [x; 2]; v[e] = y; v };
            if !self.all.iter().any(|w| [w.0, w.1] == xs) && (!(0..2).all(|s| matches!(self.a[s].ns[xs[s]], Node::Bin(Op::Add, ..))) || alike(self, xs[0], xs[1], 3).is_none()) { continue; }
            for i in 0..self.all.len() {
                let w = [self.all[i].0, self.all[i].1];
                // a number is no length: `x | x - i` by `0 | i` is a countdown
                if w[s] != c || (0..2).any(|s| matches!(self.a[s].ns[w[s]], Node::Const(_))) { continue; }
                let pair = |s: usize, x: usize, y: usize| if s == 0 { (x, y) } else { (y, x) };
                let (px, pc) = (pair(s, x, y), (w[0], w[1]));
                if px == (o, n) || pc == (o, n) { continue; }
                let mut is = |s: usize, x: usize, c: usize, t: usize| { let r = ring(&mut self.a[s], x, c); r == t || super::trial::same(&mut self.a[s], self.f[s], r, t, x86::ef_same::NEST) };
                if !is(0, px.0, pc.0, o) || !is(1, px.1, pc.1, n) { continue; }
                let (x, c) = (self.term(px.0, px.1), self.term(pc.0, pc.1));
                return Some(ring(&mut self.out, x, c));
            }
        }
        None
    }
    /// The pair as `base + stride * counter + c`, the counter being a pair that there is: the address that the machine counts on beside MIR's index.
    fn strided(&mut self, o: usize, n: usize) -> Option<usize> {
        let l = [line(&self.a[0], o), line(&self.a[1], n)];
        if l[0].0.is_some() != l[1].0.is_some() { return None; }
        if l[0].1.is_none() && l[1].1.is_none() {
            if let Some(r) = self.beside(o, n).or_else(|| self.more(o, n)) { return Some(r); }
            // the first time round: the counter is a number on both sides
            let b = match (l[0].0, l[1].0) { (Some(x), Some(y)) => Some(self.base(x, y)?), _ => None };
            // it may count down, and either side may be the earlier one
            let d = l[1].2.wrapping_sub(l[0].2) as i64 as i128;
            for i in 0..self.all.len() {
                let (p, q) = self.all[i];
                let (Node::Const(x), Node::Const(y)) = (self.a[0].ns[p], self.a[1].ns[q]) else { continue };
                let e = y as i128 - x as i128;
                if (p, q) == (o, n) || e == 0 || d.abs() > 1 << 32 || d % e != 0 || d == 0 { continue; }
                let z = d / e;
                // (or as many below 0; or a counter of the machine that MIR's, a word, is multiplied with to have an offset, of a lap further on where it is four times that or more)
                let words = z > 1 && (x == 0 || z >= 4) && l[0].2 == x.wrapping_mul(z as u64) && self.words.contains(&(p, q));
                // or the counter of MIR's itself, some way on: the machine counts from the place in the array where it goes on
                let on = z == 1 && x == 0 && l[0].2 >= 8 && self.words.contains(&(p, q)) && !self.words.contains(&(o, n));
                if b.is_none() && z < 8 && !words && !on && !(z == -1 && l[1].2.wrapping_add(y) == l[0].2.wrapping_add(x)) { continue; }
                let v = self.term(p, q);
                return Some(self.at(b, v, z as u64, l[0].2.wrapping_sub(x.wrapping_mul(z as u64))));
            }
            return None;
        }
        // the first time round where the laps begin at a place in the array that is no number: `(p + h * 56) + 56 * lap`
        if let (Some((x, y)), Some((u, w)), true) = (l[0].1, l[1].1, l[0].2 != l[1].2) {
            let d = l[1].2.wrapping_sub(l[0].2) as i64 as i128;
            // (not where what is multiplied has gone on by as much itself: a flag that has become 1 counts no laps)
            let past = |a: &Arena, t: usize, x: usize| if t == x { Some(0) } else { match a.ns[t] { Node::Bin(Op::Add, v, c) if v == x => match a.ns[c] { Node::Const(c) => Some(c), _ => None }, _ => None } };
            let itself = self.all.iter().any(|w| matches!((past(&self.a[0], w.0, x), past(&self.a[1], w.1, u)), (Some(i), Some(j)) if j.wrapping_sub(i) as i64 as i128 * y as i128 == d));
            let on = (0..self.all.len()).filter(|_| !itself).find_map(|i| {
                let (p, q) = self.all[i];
                let (Node::Const(x), Node::Const(z)) = (self.a[0].ns[p], self.a[1].ns[q]) else { return None };
                let e = z as i128 - x as i128;
                ((p, q) != (o, n) && e != 0 && d == e * y as i128).then_some((p, q, x))
            });
            if let (Some((p, q, c)), true) = (on, y == w) {
                // (one stride and one count of laps on both sides: the two are one base, which may have no name yet)
                let b = match (l[0].0, l[1].0) { (Some(p), Some(q)) => Some(self.base(p, q).unwrap_or_else(|| self.term(p, q))), _ => None };
                let t = self.term(x, u);
                let b = self.at(b, t, y, 0);
                let v = self.term(p, q);
                return Some(self.at(Some(b), v, y, l[0].2.wrapping_sub(c.wrapping_mul(y))));
            }
        }
        // or it is such a sum on one side already
        let s = if l[0].1.is_some() { 0 } else { 1 };
        let (v, z) = l[s].1?;
        for i in 0..self.all.len() {
            let w = [self.all[i].0, self.all[i].1];
            // the counter, or what it is after the lap
            let k = match self.a[s].ns[w[s]] { _ if w[s] == v => 0, Node::Bin(Op::Add, x, k) if x == v => if let Node::Const(k) = self.a[s].ns[k] { k } else { continue }, _ => continue };
            if w == [o, n] { continue; }
            let other = 1 - s;
            // the sum with that pair in place of the counter
            let c0 = l[s].2.wrapping_sub(z.wrapping_mul(k));
            // the same base on the other side, where the sum may be written otherwise
            let c = c0;
            let u = bin_c(&mut self.a[other], Op::Mul, w[other], z, 8);
            let mut bs = vec![l[other].0];
            if let Some(Node::Bin(Op::Add, x, _)) = l[other].0.map(|b| self.a[other].ns[b]) { bs.push(Some(x)); }
            for b in bs {
                let t = match b { Some(b) => x86::tv_term::bin(&mut self.a[other], Op::Add, b, u, 8), None => u };
                let t = bin_c(&mut self.a[other], Op::Add, t, c, 8);
                let to = [o, n][other];
                if !super::trial::same(&mut self.a[other], self.f[other], t, to, 1) { continue; }
                let b = match (l[s].0, b) { (Some(x), Some(b)) => {
                    // (a base that is a sum with a multiple itself, a place in the array where the laps begin, is put together in its turn)
                    let (p, q) = if s == 0 { (x, b) } else { (b, x) };
                    let sums = line(&self.a[0], p).1.is_some() && line(&self.a[1], q).1.is_some();
                    match self.base(p, q).or_else(|| sums.then(|| self.term(p, q))) { Some(b) => Some(b), None => continue }
                }, _ => None };
                let x = self.term(w[0], w[1]);
                return Some(self.at(b, x, z, c));
            }
        }
        // the same multiple of two numbers that nothing else holds yet
        let ((x, y), (u, w)) = (l[0].1?, l[1].1?);
        if y != w || y < 2 || y > 1 << 32 || l[0].2 != l[1].2 { return None; }
        let b = match (l[0].0, l[1].0) { (Some(p), Some(q)) => Some(self.base(p, q)?), _ => None };
        let t = self.term(x, u);
        Some(self.at(b, t, y, l[0].2))
    }
    /// The pair as a sum of two that there are and a constant, whichever way each side has added them up.
    fn more(&mut self, o: usize, n: usize) -> Option<usize> {
        let of = [flat(&self.a[0], o), flat(&self.a[1], n)];
        if of.iter().all(|f| f.0.len() < 2) { return None; }
        for i in 0..self.all.len() {
            let w = [self.all[i].0, self.all[i].1];
            if w == [o, n] { continue; }
            let Some(l) = (0..2).map(|s| {
                let u = flat(&self.a[s], w[s]);
                let mut v = of[s].0.clone();
                for x in u.0 { let k = v.iter().position(|y| *y == x)?; v.remove(k); }
                (v.len() == 1).then(|| (v[0], of[s].1.wrapping_sub(u.1)))
            }).collect::<Option<Vec<_>>>() else { continue };
            if l[0].1 != l[1].1 { continue; }
            let Some(b) = self.base(l[0].0, l[1].0) else { continue };
            let x = self.term(w[0], w[1]);
            return Some(self.at(Some(b), x, 1, l[0].1));
        }
        None
    }
    /// The pair as another less a number of the entry, though one side has the difference written otherwise: how far the shorter of two begins in the longer, which is 0 where it is the longer.
    fn short(&mut self, o: usize, n: usize) -> Option<usize> {
        for s in 0..2 {
            let Node::Bin(Op::Sub, x, y) = self.a[s].ns[[o, n][s]] else { continue };
            if !matches!(self.a[s].ns[y], Node::Var(k) if k < V_CUT) { continue; }
            let e = 1 - s;
            let Some(b) = self.over(s, y) else { continue };
            let Some(u) = self.back(e, b) else { continue };
            for i in 0..self.all.len() {
                let w = [self.all[i].0, self.all[i].1];
                if w[s] != x || w == [o, n] || self.busy.contains(&(w[0], w[1])) { continue; }
                let d = x86::tv_term::bin(&mut self.a[e], Op::Sub, w[e], u, 8);
                if !super::trial::same(&mut self.a[e], self.f[e], d, [o, n][e], 1) { continue; }
                self.busy.push((o, n));
                let x = self.term(w[0], w[1]);
                self.busy.pop();
                if let Some(r) = self.to.get(&(o, n)) { return Some(*r); }
                return Some(x86::tv_term::bin(&mut self.out, Op::Sub, x, b, 8));
            }
        }
        None
    }
    /// The pair as a base of the entry and a counter that there is, and a constant: `base + i` on both sides.
    fn beside(&mut self, o: usize, n: usize) -> Option<usize> {
        for s in 0..2 {
            let (t, c) = match self.a[s].ns[[o, n][s]] { Node::Bin(Op::Add, x, c) => match self.a[s].ns[c] { Node::Const(c) => (x, c), _ => ([o, n][s], 0) }, _ => continue };
            let Node::Bin(Op::Add, x, y) = self.a[s].ns[t] else { continue };
            for (b, v) in [(x, y), (y, x)] {
                if !matches!(self.a[s].ns[b], Node::Var(k) if k < V_CUT) { continue; }
                let e = 1 - s;
                for i in 0..self.all.len() {
                    let w = [self.all[i].0, self.all[i].1];
                    if w[s] != v || w == [o, n] { continue; }
                    let Some(b) = self.over(s, b) else { continue };
                    let Some(u) = self.back(e, b) else { continue };
                    let u = x86::tv_term::bin(&mut self.a[e], Op::Add, u, w[e], 8);
                    let u = bin_c(&mut self.a[e], Op::Add, u, c, 8);
                    if !super::trial::same(&mut self.a[e], self.f[e], u, [o, n][e], 1) { continue; }
                    let x = self.term(w[0], w[1]);
                    return Some(self.at(Some(b), x, 1, c));
                }
            }
        }
        None
    }
    /// The term for the pair as a base: over the variables that there are.
    fn base(&mut self, o: usize, n: usize) -> Option<usize> {
        if let Some(x) = self.exact(o, n) { return Some(x); }
        // or what is read at one place
        match (self.a[0].ns[o], self.a[1].ns[n]) {
            (Node::Load(k, x), Node::Load(j, y)) => if k != j || self.exact(x, y).is_none() { return None; },
            // or told already, or there with one constant on both sides
            _ => {
                let less = |a: &Arena, t: usize| match a.ns[t] { Node::Bin(Op::Add, x, c) => if let Node::Const(c) = a.ns[c] { (x, c) } else { (t, 0) }, _ => (t, 0) };
                let there = |w: &(usize, usize)| { let (x, y) = (less(&self.a[0], w.0), less(&self.a[1], w.1)); x.0 == o && y.0 == n && x.1 == y.1 };
                if matches!(self.a[0].ns[o], Node::Const(_)) || matches!(self.a[1].ns[n], Node::Const(_)) || !self.told.contains(&(o, n)) && !self.all.iter().any(there) { return None; }
            }
        }
        Some(self.term(o, n))
    }
    fn at(&mut self, b: Option<usize>, x: usize, z: u64, c: u64) -> usize {
        let t = bin_c(&mut self.out, Op::Mul, x, z, 8);
        let t = match b { Some(b) => x86::tv_term::bin(&mut self.out, Op::Add, b, t, 8), None => t };
        bin_c(&mut self.out, Op::Add, t, c, 8)
    }
    /// The byte is a number on both sides, and one more than that of a pair that there is: the height of a tree and that of the higher subtree.
    fn next(&mut self, o: usize, n: usize) -> Option<usize> {
        // the pair below may be named by this one, as 1 less
        if self.busy.contains(&(o, n)) { return None; }
        let c = [lows(&mut self.a[0], self.f[0], 1, o)?, lows(&mut self.a[1], self.f[1], 1, n)?];
        if c[0] == c[1] || c.contains(&0) { return None; }
        // a pair that MIR has as a word last: that is a counter, whose next value the machine alone may have
        let (last, first): (Vec<_>, Vec<_>) = self.all.iter().copied().partition(|w| self.words.contains(w));
        for w in first.into_iter().chain(last) {
            let w = [w.0, w.1];
            if w == [o, n] || !(0..2).all(|s| lows(&mut self.a[s], self.f[s], 1, w[s]) == Some(c[s] - 1)) { continue; }
            self.busy.push((o, n));
            let x = self.term(w[0], w[1]);
            self.busy.pop();
            if let Some(r) = self.to.get(&(o, n)) { return Some(*r); }
            // two counters of eight bytes are no heights, though MIR may have one of them alone
            if self.words.contains(&(w[0], w[1])) || self.words.contains(&(o, n)) { return Some(bin_c(&mut self.out, Op::Add, x, 1, 8)); }
            let x = low(&mut self.out, 1, x);
            let x = bin_c(&mut self.out, Op::Add, x, 1, 8);
            return Some(low(&mut self.out, 1, x));
        }
        None
    }
    /// The pair as the larger of two bytes and a constant, of which each side may have chosen another.
    fn larger(&mut self, o: usize, n: usize) -> Option<usize> {
        let made = |a: &Arena, t: usize| match a.ns[t] { Node::Const(c) => Some((None, c)), Node::Low(1, s) => match a.ns[s] { Node::Bin(Op::Add, x, c) => match a.ns[c] { Node::Const(c) if c < 0x100 => Some((Some(x), c)), _ => None }, _ => None }, _ => None };
        let of = [made(&self.a[0], o)?, made(&self.a[1], n)?];
        let c = match (of[0], of[1]) { ((Some(_), c), (Some(_), d)) if c == d => c, ((Some(_), c), (None, _)) | ((None, _), (Some(_), c)) => c, _ => return None };
        // the bytes that either may be made of
        let mut on: Vec<(usize, usize, usize, [bool; 2])> = vec![];
        for i in 0..self.all.len() {
            let (p, q) = self.all[i];
            let mut w = [false; 2];
            let l = [(0, p), (1, q)].map(|(s, t)| {
                let b = low(&mut self.a[s], 1, t);
                w[s] = match of[s] {
                    (Some(u), _) => { let u1 = low(&mut self.a[s], 1, u); u1 == b || reaches(&self.a[s], u, b, 8) || x86::tv_mx::simp(&mut self.a[s], self.f[s], u1, 16) == x86::tv_mx::simp(&mut self.a[s], self.f[s], b, 16) }
                    (None, k) => k >= c && lows(&mut self.a[s], self.f[s], 1, t) == Some(k - c),
                };
                b
            });
            // a pointer's low byte is none
            let wide = (0..2).any(|s| { let t = [p, q][s]; !(w[s] && of[s].0.is_some()) && !self.held[s].contains(&l[s]) && x86::tv_term::range(&self.a[s], self.f[s], t).1 > 0xff && lows(&mut self.a[s], self.f[s], 1, t).is_none() && !self.f[s].iter().any(|f| matches!(self.a[s].ns[f.t], Node::Bin(Op::Lt | Op::Eq | Op::Xor, x, y) if x == l[s] || y == l[s])) });
            if !wide && !on.iter().any(|e| (e.1, e.2) == (l[0], l[1])) { on.push((i, l[0], l[1], w)); }
        }
        for x in 0..on.len() { for y in 0..on.len() {
            let ((i, p0, p1, v), (j, q0, q1, w)) = (on[x], on[y]);
            if i == j || !(v[0] && w[1]) && !(v[0] && w[0] && (v[1] || w[1])) && !(v[1] && w[1] && (v[0] || w[0])) { continue; }
            let ok = [(0, p0, q0, o), (1, p1, q1, n)].into_iter().all(|(s, p, q, t)| {
                let u = greater(&mut self.a[s], p, q, c);
                super::trial::same(&mut self.a[s], self.f[s], u, t, x86::ef_same::NEST)
            });
            if !ok { continue; }
            let (p, q) = (self.term(p0, p1), self.term(q0, q1));
            return Some(greater(&mut self.out, p, q, c));
        } }
        None
    }
    /// The term for the pair, unless it takes a new variable: one that only the memory has is not found by who arrives.
    fn there(&mut self, o: usize, n: usize) -> Option<usize> {
        let (k, l, to, plain) = (self.ps.len(), self.out.ns.len(), self.to.clone(), self.plain.clone());
        let r = self.term(o, n);
        if self.ps.len() == k { return Some(r); }
        self.ps.truncate(k);
        self.out.ns.truncate(l);
        for i in &mut self.ids { i.truncate(V_CUT + k); }
        (self.to, self.plain) = (to, plain);
        None
    }
    /// The term of side `s` over the variables of the join.
    fn over(&mut self, s: usize, t: usize) -> Option<usize> {
        // a number is itself, though the other side may have another where this one is
        if let Node::Const(c) = self.a[s].ns[t] { return Some(konst(&mut self.out, c)); }
        if let Some(r) = self.to.iter().find(|(p, _)| [p.0, p.1][s] == t).map(|x| *x.1) { return Some(r); }
        let k = match self.a[s].ns[t] {
            Node::Var(i) if i < V_CUT => Node::Var(i),
            Node::Low(k, x) => Node::Low(k, self.over(s, x)?),
            Node::Bin(p, x, y) => { let x = self.over(s, x)?; Node::Bin(p, x, self.over(s, y)?) }
            _ => return None,
        };
        Some(intern(&mut self.out, k))
    }
    /// All of them: of two pairs that are one term on this side only one may be the bound that the other side counts to.
    fn overs(&mut self, s: usize, t: usize) -> Vec<usize> {
        let ks: Vec<usize> = (0..self.ps.len()).filter(|k| [self.ps[*k].0, self.ps[*k].1][s] == t && matches!(self.a[s].ns[t], Node::Var(_))).collect();
        let mut v: Vec<usize> = ks.into_iter().map(|k| var(&mut self.out, V_CUT + k)).collect();
        if let Some(r) = self.over(s, t) { if !v.contains(&r) { v.insert(0, r); } }
        v
    }
    /// The join's term `t` on side `s`.
    fn back(&mut self, s: usize, t: usize) -> Option<usize> { x86::ef_join::build(&self.out, t, &self.ids[s], &mut self.a[s], 40) }
    /// Case by case only what is said of a byte: most of those that are tried do not hold.
    fn holds(&mut self, f: &Fact) -> bool {
        let byte = |a: &Arena, t: usize| matches!(a.ns[t], Node::Low(1, _));
        let deep = byte(&self.out, f.t) || matches!(self.out.ns[f.t], Node::Bin(Op::Eq, x, y) if byte(&self.out, x) && byte(&self.out, y));
        // an order of two names that one side has asked for, and the other may know by another way of writing them: a counter that starts below its bound and goes down
        if let (Node::Bin(Op::Lt, x, y), 1) = (self.out.ns[f.t], f.v) { if matches!((self.out.ns[x], self.out.ns[y]), (Node::Var(_), Node::Var(_))) {
            let t = [self.back(0, f.t), self.back(1, f.t)];
            if (0..2).any(|s| t[s].is_some_and(|t| known(&self.a[s], self.f[s], t) == Some(1))) { return (0..2).all(|s| t[s].is_some_and(|t| super::trial::is(&mut self.a[s], self.f[s], t, 1))); }
        } }
        let (mul, below) = match self.out.ns[f.t] { Node::Bin(Op::Mul, ..) => (f.v == 0, false), Node::Bin(Op::Lt, _, y) => (false, matches!(self.out.ns[y], Node::Const(_))), _ => (false, false) };
        // what is said of a new block and the others is known as it stands or not at all, and a bound is a matter of ranges: a search for these costs more than all else
        if mul && !deep {
            return (0..2).all(|s| x86::ef_join::plainly(&self.out, f.t, &self.ids[s], &mut self.a[s], 40).is_some_and(|t| known(&self.a[s], self.f[s], t) == Some(0)) || self.back(s, f.t).is_some_and(|t| known(&self.a[s], self.f[s], t) == Some(0)));
        }
        if below && !deep {
            return (0..2).all(|s| self.back(s, f.t).is_some_and(|t| known(&self.a[s], self.f[s], t) == Some(f.v) || match self.a[s].ns[t] {
                Node::Bin(Op::Lt, x, y) => { let (r, c) = (x86::tv_term::range(&self.a[s], self.f[s], x), x86::tv_term::range(&self.a[s], self.f[s], y)); if f.v == 1 { r.1 < c.0 } else { r.0 >= c.1 } }
                // `x + c < c` is written as the carry of the sum
                Node::Bin(Op::Eq, l, z) if matches!(self.a[s].ns[z], Node::Const(0)) => match self.a[s].ns[l] {
                    Node::Bin(Op::Lt, x, y) => { let (r, c) = (x86::tv_term::range(&self.a[s], self.f[s], x), x86::tv_term::range(&self.a[s], self.f[s], y)); if f.v == 0 { r.1 < c.0 } else { r.0 >= c.1 } }
                    _ => false,
                },
                _ => false,
            } || matches!(self.a[s].ns[t], Node::Bin(Op::Lt, x, _) if matches!(self.a[s].ns[x], Node::Low(1, _))) && super::trial::is(&mut self.a[s], self.f[s], t, f.v)));
        }
        (0..2).all(|s| self.back(s, f.t).is_some_and(|t| if deep { super::trial::is(&mut self.a[s], self.f[s], t, f.v) } else { known(&self.a[s], self.f[s], t).or_else(|| super::trial::decide(&mut self.a[s], self.f[s], t)) == Some(f.v) || x86::ef_same::like_fact(&mut self.a[s], self.f[s], t, f.v) }))
    }
    /// Whether a counter that is below `c` is so after the next lap: the side that has counted on, with `c` in place of the bound that the cut had. What is not would go one bound further a lap.
    fn keeps(&mut self, sides: [usize; 2], c: u64) -> bool {
        (0..2).all(|s| {
            let Node::Bin(Op::Add, x, d) = self.a[s].ns[sides[s]] else { return true };
            if !matches!(self.a[s].ns[d], Node::Const(_)) || !matches!(self.a[s].ns[x], Node::Var(v) if v >= V_CUT) || !matches!(self.a[1 - s].ns[sides[1 - s]], Node::Var(_)) { return true; }
            let a = &mut self.a[s];
            let (mut g, mut had) = (self.f[s].clone(), false);
            for f in &mut g { if let (Node::Bin(Op::Lt, y, z), 1) = (a.ns[f.t], f.v) { if y == x && matches!(a.ns[z], Node::Const(_)) { f.t = bin_c(a, Op::Lt, x, c, 8); had = true; } } }
            // (what is known of its low bytes is of the first laps too)
            g.retain(|f| !matches!(a.ns[f.t], Node::Bin(Op::Lt | Op::Eq, l, _) if matches!(a.ns[l], Node::Low(_, y) if y == x)) && !matches!(a.ns[f.t], Node::Low(_, y) if y == x));
            let t = bin_c(a, Op::Lt, sides[s], c, 8);
            !had || super::trial::is(a, &g, t, 1)
        })
    }
    fn facts(&mut self) -> Vec<Fact> {
        let mut v: Vec<Fact> = vec![];
        // `c - x`, as `neg` leaves it, is `x * -1 + c` to MIR
        for k in 0..self.ps.len() {
            let mut w = [self.ps[k].0, self.ps[k].1];
            for s in 0..2 { if let Node::Bin(Op::Sub, c, x) = self.a[s].ns[w[s]] { if let Node::Const(c) = self.a[s].ns[c] { let x = bin_c(&mut self.a[s], Op::Mul, x, u64::MAX, 8); w[s] = bin_c(&mut self.a[s], Op::Add, x, c, 8); } } }
            if w != [self.ps[k].0, self.ps[k].1] { let x = var(&mut self.out, V_CUT + k); self.to.entry((w[0], w[1])).or_insert(x); }
        }
        // a bound that the cut had and that grew will grow the next time too: a counter's
        let below = |a: &Arena, f: &Fact| { let t = match (a.ns[f.t], f.v) { (Node::Bin(Op::Lt, ..), 1) => f.t, (Node::Bin(Op::Eq, t, z), 0) if a.ns[z] == Node::Const(0) => t, _ => return None };
            match a.ns[t] { Node::Bin(Op::Lt, x, c) => match a.ns[c] { Node::Const(c) => Some((x, c)), _ => None }, _ => None } };
        let known: Vec<(usize, u64)> = self.f[0].iter().filter_map(|f| below(&self.a[0], f)).collect();
        let grew: Vec<(usize, u64)> = self.ps.iter().enumerate().flat_map(|(k, p)| known.iter().filter(move |x| x.0 == p.0).map(move |x| (k, x.1))).collect();
        for s in 0..2 { for f in self.f[s] { if let Some(t) = self.over(s, f.t) {
            let of = |t: usize| match self.out.ns[t] { Node::Bin(Op::Lt, x, c) => match (self.out.ns[x], self.out.ns[c]) { (Node::Var(i), Node::Const(c)) if i >= V_CUT => Some((i - V_CUT, c)), _ => None }, _ => None };
            let l = of(t).or_else(|| match self.out.ns[t] { Node::Bin(Op::Eq, x, _) => of(x), _ => None });
            if s == 1 && l.is_some_and(|(k, c)| !c.is_power_of_two() && grew.iter().any(|g| g.0 == k && g.1 < c)) { continue; }
            v.push(Fact { t, v: f.v });
        } } }
        // how much is left of an argument past a counter that is a number yet: the side that is further on has it as the argument less that number
        for k in 0..self.ps.len() {
            let sides = [self.ps[k].0, self.ps[k].1];
            for s in 0..2 {
                let Node::Const(c) = self.a[s].ns[sides[s]] else { continue };
                if c < 2 || c >= 0x1_0000 || !matches!(self.a[1 - s].ns[sides[1 - s]], Node::Const(d) if d < c) { continue; }
                let on: Vec<(Op, usize, u64, u64)> = self.f[s].iter().filter_map(|f| { let a = &self.a[s]; let Node::Bin(op @ (Op::Lt | Op::Eq), t, m) = a.ns[f.t] else { return None }; let Node::Bin(Op::Add, x, d) = a.ns[t] else { return None };
                    match (a.ns[x], a.ns[d], a.ns[m]) { (Node::Var(i), Node::Const(d), Node::Const(m)) if i < V_CUT && d == 0u64.wrapping_sub(c) => Some((op, i, m, f.v)), _ => None } }).collect();
                for (op, i, m, w) in on {
                    let (x, y) = (var(&mut self.out, i), var(&mut self.out, V_CUT + k));
                    let t = intern(&mut self.out, Node::Bin(Op::Sub, x, y));
                    let t = bin_c(&mut self.out, op, t, m, 8);
                    v.push(Fact { t, v: w });
                    // (and it is not past the end)
                    let t = intern(&mut self.out, Node::Bin(Op::Lt, x, y));
                    v.push(Fact { t, v: 0 });
                }
            }
        }
        // the machine's bounds, and those that MIR has gone by to come here
        let asked: Vec<u64> = {
            let mut v = self.asked.to_vec();
            for s in 0..2 { v.extend(self.f[s].iter().filter_map(|f| match self.a[s].ns[f.t] { Node::Bin(Op::Lt, x, c) if !matches!(self.a[s].ns[x], Node::Low(..)) => match self.a[s].ns[c] { Node::Const(c) if 2 < c && c < 0x1_0000 && c != 0x100 => Some(c), _ => None }, _ => None })); }
            v.sort(); v.dedup(); v
        };
        // of each term, up to a number added to it, what it is compared with: the machine has asked `i + 1 == n` of what is then `i`, and an unrolled loop asks of its own counter for all the numbers below
        let mut with: [BTreeMap<usize, Vec<u64>>; 2] = Default::default();
        for s in 0..2 {
            for f in self.f[s] {
                let Node::Bin(Op::Lt | Op::Eq, x, c) = self.a[s].ns[f.t] else { continue };
                let Node::Const(c) = self.a[s].ns[c] else { continue };
                if 2 < c && c < 0x1_0000 && c != 0x100 { with[s].entry(plus(&self.a[s], x)).or_default().push(c); }
            }
        }
        // the bytes that are made of others, one of which may be that of a word
        let bytes: Vec<usize> = { let mut v: Vec<usize> = self.to.values().copied().filter(|t| matches!(self.out.ns[*t], Node::Low(1, x) if matches!(self.out.ns[x], Node::Bin(..)))).collect(); v.sort(); v.dedup(); v };
        for k in 0..self.ps.len() {
            let x = var(&mut self.out, V_CUT + k);
            let sides = [self.ps[k].0, self.ps[k].1];
            // what no range of the two shows is not worth the search
            let mut top = (0..2).map(|s| x86::tv_term::range(&self.a[s], self.f[s], sides[s]).1).max().unwrap();
            // (a borrow is a bit, though each step of it is cut to a byte or to 2)
            if (2..=0xffff).contains(&top) { top = (0..2).map(|s| { let t = x86::tv_mx::simp(&mut self.a[s], self.f[s], sides[s], 16); x86::tv_term::range(&self.a[s], self.f[s], t).1 }).max().unwrap().min(top); }
            for c in [2, 0x100, 0x1_0000, 0x1_0000_0000] { if top >= c || !self.keeps(sides, c) { continue; } let t = bin_c(&mut self.out, Op::Lt, x, c, 8); v.push(Fact { t, v: 1 }); }
            // of what is a variable on both sides the facts tell already
            let made = (0..2).any(|s| !matches!(self.a[s].ns[sides[s]], Node::Var(_)));
            if made && top < 0x1_0000 { 
                let mut v0: Vec<u64> = (0..2).flat_map(|s| with[s].get(&plus(&self.a[s], sides[s])).into_iter().flatten().copied()).filter(|c| *c > top).collect();
                v0.sort(); v0.dedup(); v0.truncate(5);
                let own = v0.clone();
                let n0 = v0.len();
                v0.extend(self.bounds.iter().copied().filter(|c| *c > top).take(5));
                // (of numbers one after the other a lap refutes the first alone: few of them)
                let n = if v0.len() > n0 { 2 } else { 5 };
                v0.extend(asked.iter().copied().filter(|c| *c > top).take(n));
                // a bound that the cut had and a lap has gone past was none: the next number would go the same way, a lap at a time, if the loop has one of its own
                let tops: Vec<u64> = (0..2).map(|s| x86::tv_term::range(&self.a[s], self.f[s], sides[s]).1).collect();
                let past = (0..2).any(|s| matches!(self.a[s].ns[sides[s]], Node::Var(v) if v >= V_CUT) && tops[s] < tops[1 - s]);
                if past && v0.iter().any(|c| self.bounds.contains(c)) { v0.retain(|c| self.bounds.contains(c) || own.contains(c)); }
                // or else straight to the largest that anybody asks of anything, and no further
                else if past { v0.retain(|c| own.contains(c)); v0.extend(asked.last().filter(|c| **c > top)); }
                v0.sort(); v0.dedup();
                for c in v0 { if !self.keeps(sides, c) { continue; } let t = bin_c(&mut self.out, Op::Lt, x, c, 8); v.push(Fact { t, v: 1 }); } }
            // and what it is not below
            let least = (0..2).map(|s| x86::tv_term::range(&self.a[s], self.f[s], sides[s]).0).min().unwrap();
            if made { let v0: Vec<u64> = self.asked.iter().rev().copied().filter(|c| *c <= least).take(2).collect(); for c in v0 { let t = bin_c(&mut self.out, Op::Lt, x, c, 8); v.push(Fact { t, v: 0 }); } }
            if made { let t = bin_c(&mut self.out, Op::Eq, x, 0, 8); v.push(Fact { t, v: 0 }); }
            if made { for c in [15, 7, 3, 1] { let t = bin_c(&mut self.out, Op::And, x, c, 8); v.push(Fact { t, v: 0 }); } }
            // (a cut inside a lap of the machine's that is two of MIR's has the odd ones)
            if made { let t = bin_c(&mut self.out, Op::And, x, 1, 8); v.push(Fact { t, v: 1 }); }
            // the capacity 0 and the one that stands for no vector: the machine asks for both at once, whether it is above 0
            if (0..2).all(|s| matches!(self.a[s].ns[sides[s]], Node::Const(c) if c == 0 || c >> 63 == 1)) {
                let (z, h) = (bin_c(&mut self.out, Op::Eq, x, 0, 8), bin_c(&mut self.out, Op::Shr, x, 63, 8));
                let t = x86::tv_term::bin(&mut self.out, Op::Or, z, h, 8);
                v.push(Fact { t, v: 1 });
            }
            let l = low(&mut self.out, 1, x);
            let t = bin_c(&mut self.out, Op::Eq, l, 0, 8);
            if made && self.holds(&Fact { t, v: 0 }) { let t = bin_c(&mut self.out, Op::Lt, l, 1, 8); v.push(Fact { t, v: 0 }); }
            // or how large the byte is, where they know it otherwise (of what is counted that is how far the last lap went)
            let counts = (0..2).any(|s| matches!(self.a[s].ns[sides[s]], Node::Bin(Op::Add, _, c) if matches!(self.a[s].ns[c], Node::Const(_))));
            let known = [0, 1].map(|s| lows(&mut self.a[s], self.f[s], 1, sides[s]));
            if known[0] != known[1] && !counts { for c in known.into_iter().flatten() { let t = bin_c(&mut self.out, Op::Lt, l, c + 1, 8); v.push(Fact { t, v: 1 }); } }
            if made && top > 0xff { for &b in &bytes { let t = same_byte(&mut self.out, l, b); v.push(Fact { t, v: 1 }); } }
            // the low bytes that both know
            for n in [4, 2, 1] {
                if let Some(c) = lows(&mut self.a[0], self.f[0], n, self.ps[k].0) { if lows(&mut self.a[1], self.f[1], n, self.ps[k].1) == Some(c) { let t = low(&mut self.out, n, x); v.push(Fact { t, v: c }); } }
            }
        }
        // how large an argument is, as each side knows it in its own way: one by its value, one by the counter that has come to it
        for k in V_GPR..V_GPR + 16 {
            let r = [0, 1].map(|s| x86::tv_term::range(&self.a[s], self.f[s], self.ids[s][k]).1);
            if r[0] != r[1] && r[0].max(r[1]) < 0x1_0000 { let x = var(&mut self.out, k); let t = bin_c(&mut self.out, Op::Lt, x, r[0].max(r[1]) + 1, 8); v.push(Fact { t, v: 1 }); }
        }
        let mut counted: Vec<Fact> = vec![];
        // a bound that the range of the two just touches: the machine leaves where it is met, and may have a multiple of the counter
        for k in 0..self.ps.len() {
            if !(0..2).any(|s| !matches!(self.a[s].ns[[self.ps[k].0, self.ps[k].1][s]], Node::Var(_))) { continue; }
            let top = (0..2).map(|s| x86::tv_term::range(&self.a[s], self.f[s], [self.ps[k].0, self.ps[k].1][s]).1).max().unwrap();
            if top < 3 || top >= 0x1_0000 || !asked.contains(&top) { continue; }
            let x = var(&mut self.out, V_CUT + k);
            let f = Fact { t: bin_c(&mut self.out, Op::Lt, x, top, 8), v: 1 };
            if (0..2).all(|s| self.back(s, f.t).is_some_and(|t| super::trial::is(&mut self.a[s], self.f[s], t, 1))) { counted.push(f); }
        }
        // a bit with a name, or its opposite, in the low byte of a register whose other bytes are something else: what the machine has set of a condition, and MIR has yet to turn round
        let bits: Vec<usize> = (0..self.ps.len()).filter(|k| (0..2).all(|s| x86::tv_term::range(&self.a[s], self.f[s], [self.ps[*k].0, self.ps[*k].1][s]).1 <= 1)).collect();
        for k in 0..self.ps.len() {
            let sides = [self.ps[k].0, self.ps[k].1];
            if !(0..2).any(|s| matches!(self.a[s].ns[sides[s]], Node::Bin(Op::Or, ..)) || self.f[s].iter().any(|f| f.v == 1 && matches!(self.a[s].ns[f.t], Node::Bin(Op::Eq, l, r) if matches!(self.a[s].ns[l], Node::Low(1, x) if x == sides[s]) && x86::tv_term::range(&self.a[s], self.f[s], r).1 <= 1))) { continue; }
            let x = var(&mut self.out, V_CUT + k);
            let l = low(&mut self.out, 1, x);
            for &b in bits.iter().filter(|b| **b != k).take(8) {
                let b = var(&mut self.out, V_CUT + b);
                for b in [b, bin_c(&mut self.out, Op::Eq, b, 0, 8)] {
                    let f = Fact { t: same_byte(&mut self.out, l, b), v: 1 };
                    if (0..2).all(|s| self.back(s, f.t).is_some_and(|t| super::trial::is(&mut self.a[s], self.f[s], t, 1))) { counted.push(f); }
                }
            }
        }
        // the names, and MIR's numbers that are told by them: it counts up where the machine counts down
        let mut counts: Vec<((usize, usize), usize)> = (0..self.ps.len()).map(|k| (self.ps[k], var(&mut self.out, V_CUT + k))).collect();
        let told: Vec<_> = self.words.iter().filter_map(|w| self.to.get(w).map(|t| (*w, *t))).filter(|(w, t)| w.0 != w.1 && matches!(self.out.ns[*t], Node::Bin(..))).collect();
        for c in told { if !counts.contains(&c) { counts.push(c); } }
        // such a one is not 0, where neither side has it so: the loop is left at 0, or was gone round once
        for (_, x) in counts[self.ps.len()..].to_vec() {
            let f = Fact { t: bin_c(&mut self.out, Op::Eq, x, 0, 8), v: 0 };
            if (0..2).all(|s| self.back(s, f.t).is_some_and(|t| super::trial::is(&mut self.a[s], self.f[s], t, 0))) { counted.push(f); }
        }
        // a counter is not past its bound: where it was counted on, the old one was below it (MIR may ask for `<` where the machine asks for `==`)
        for s in 0..2 { for f in self.f[s] {
            let bounds: Vec<(usize, usize)> = match (self.a[s].ns[f.t], f.v) { (Node::Bin(Op::Lt, u, y), 1) => vec![(u, y)], (Node::Bin(Op::Eq, u, y), 0) => vec![(u, y), (y, u)], _ => continue };
            for (u, y) in bounds { if matches!(self.a[s].ns[y], Node::Const(_)) { continue; } let on = bin_c(&mut self.a[s], Op::Add, u, 1, 8); for k in 0..counts.len() {
                let mut x = [counts[k].0.0, counts[k].0.1][s];
                if let Node::Low(4 | 8, z) = self.a[s].ns[x] { x = z; }
                if x != on || matches!(self.a[s].ns[x], Node::Const(_)) { continue; }
                let x = counts[k].1;
                // before the test at the loop's end, or after it
                for y in self.overs(s, y) { for f in [Fact { t: x86::tv_term::bin(&mut self.out, Op::Lt, x, y, 8), v: 1 }, Fact { t: x86::tv_term::bin(&mut self.out, Op::Lt, y, x, 8), v: 0 }] {
                    if (0..2).all(|s| self.back(s, f.t).is_some_and(|t| super::trial::is(&mut self.a[s], self.f[s], t, f.v))) { counted.push(f); break; }
                } }
            } }
        } }
        // the same after the first lap, where both counts are numbers still: what differs from the old one is a bound
        for k in 0..counts.len() {
            let (Node::Const(p), Node::Const(q)) = (self.a[0].ns[counts[k].0.0], self.a[1].ns[counts[k].0.1]) else { continue };
            // the later of the two may be some laps on
            for (s, c) in [(0, p), (1, q)] {
                if c == 0 || [q, p][s] >= c || c - [q, p][s] > 16 { continue; }
                let c = c - 1;
                let ys: Vec<usize> = self.f[s].iter().filter(|f| f.v == 0).filter_map(|f| match self.a[s].ns[f.t] { Node::Bin(Op::Eq, y, z) if self.a[s].ns[z] == Node::Const(c) && matches!(self.a[s].ns[y], Node::Var(_)) => Some(y), _ => None }).collect();
                // or a length that both have, which the loop may be bounded by without the facts naming it
                let same: Vec<usize> = self.all.iter().filter(|e| [e.0, e.1].iter().enumerate().all(|(s, t)| match self.a[s].ns[*t] { Node::Bin(Op::Sub, ..) => true, Node::Bin(Op::Add, t, c) => matches!(self.a[s].ns[t], Node::Bin(Op::Sub, ..)) && matches!(self.a[s].ns[c], Node::Const(_)), _ => false })).map(|e| [e.0, e.1][s]).collect();
                for y in ys.into_iter().take(16).chain(same.into_iter().take(8)) {
                    let x = counts[k].1;
                    for y in self.overs(s, y) {
                    for f in [Fact { t: x86::tv_term::bin(&mut self.out, Op::Lt, x, y, 8), v: 1 }, Fact { t: x86::tv_term::bin(&mut self.out, Op::Lt, y, x, 8), v: 0 }] {
                        if (0..2).all(|s| self.back(s, f.t).is_some_and(|t| super::trial::is(&mut self.a[s], self.f[s], t, f.v))) { counted.push(f); break; }
                    }
                    // and so may be what is one or two ahead of the counter: the test of the next round, which the machine has made at the end of this one
                    let bare = |a: &Arena, t: usize| { let mut t = t; while let Node::Low(_, u) = a.ns[t] { t = u; } t };
                    let ahead: std::collections::BTreeSet<usize> = self.to.values().copied().filter(|&t| match self.out.ns[bare(&self.out, t)] { Node::Bin(Op::Add, u, z) => bare(&self.out, u) == x && matches!(self.out.ns[z], Node::Const(1 | 2)), _ => false }).collect();
                    for t in ahead.into_iter().take(4) {
                        let f = Fact { t: x86::tv_term::bin(&mut self.out, Op::Lt, t, y, 8), v: 1 };
                        if (0..2).all(|s| self.back(s, f.t).is_some_and(|t| super::trial::is(&mut self.a[s], self.f[s], t, 1))) { counted.push(f); }
                    }
                    }
                }
            }
        }
        // the machine counts down where MIR counts up: what is left is the bound less the counter, and is not 0
        let down: Vec<(usize, usize, u64)> = self.to.values().filter_map(|&t| {
            let t = match self.out.ns[t] { Node::Low(4, x) => x, _ => t };
            let (t, c) = match self.out.ns[t] { Node::Bin(Op::Add, x, c) => match self.out.ns[c] { Node::Const(c) => (x, c), _ => (t, 0) }, _ => (t, 0) };
            match self.out.ns[t] { Node::Bin(Op::Sub, b, x) if matches!(self.out.ns[x], Node::Var(k) if k >= V_CUT) => Some((b, x, c)), _ => None }
        }).collect::<std::collections::BTreeSet<_>>().into_iter().take(8).collect();
        for (b, x, c) in down {
            let y = bin_c(&mut self.out, Op::Add, b, c, 8);
            for f in [Fact { t: x86::tv_term::bin(&mut self.out, Op::Lt, x, y, 8), v: 1 }, Fact { t: x86::tv_term::bin(&mut self.out, Op::Lt, y, x, 8), v: 0 }] {
                if (0..2).all(|s| self.back(s, f.t).is_some_and(|t| super::trial::is(&mut self.a[s], self.f[s], t, f.v))) { counted.push(f); break; }
            }
        }
        // the order of two bytes: the weaker of what one side knows, and what the bytes themselves tell
        for k in 0..v.len() {
            let Node::Bin(Op::Lt, x, y) = self.out.ns[v[k].t] else { continue };
            if v[k].v != 1 || matches!(self.out.ns[x], Node::Const(_)) || matches!(self.out.ns[y], Node::Const(_)) { continue; }
            let t = x86::tv_term::bin(&mut self.out, Op::Lt, y, x, 8);
            v.push(Fact { t, v: 0 });
        }
        let mut bs: Vec<(usize, [Option<u64>; 2], bool)> = vec![];
        for k in 0..self.ps.len() {
            let sides = [self.ps[k].0, self.ps[k].1];
            let c = [0, 1].map(|s| lows(&mut self.a[s], self.f[s], 1, sides[s]));
            let top = (0..2).map(|s| x86::tv_term::range(&self.a[s], self.f[s], sides[s]).1).max().unwrap();
            let named = [0, 1].map(|s| self.f[s].iter().any(|f| match self.a[s].ns[f.t] { Node::Bin(Op::Lt | Op::Eq, x, y) if !matches!(self.a[s].ns[y], Node::Const(0)) => [x, y].iter().any(|t| *t == sides[s] || matches!(self.a[s].ns[*t], Node::Low(1, u) if u == sides[s])), _ => false }));
            if (c[0].is_none() && !named[0]) || (c[1].is_none() && !named[1]) { continue; }
            let x = var(&mut self.out, V_CUT + k);
            let l = if top <= 0xff { x } else { low(&mut self.out, 1, x) };
            // (of two that have a name on both sides and are the same number, if any, the facts tell already)
            bs.push((l, c, c[0] != c[1] || (0..2).any(|s| !matches!(self.a[s].ns[sides[s]], Node::Var(_)))));
        }
        for i in 0..bs.len() { for j in 0..bs.len() {
            let ((x, c, p), (y, d, q)) = (bs[i], bs[j]);
            if i == j || x == y || !(p || q) { continue; }
            // what the larger of them is, where the two sides know it of another one
            let m = [0, 1].map(|s| c[s].max(d[s]));
            if m[0] == m[1] && c[0] != c[1] && d[0] != d[1] { if let Some(m) = m[0] { let t = greater(&mut self.out, x, y, 1); v.push(Fact { t, v: m + 1 }); } }
            let t = x86::tv_term::bin(&mut self.out, Op::Lt, x, y, 8);
            v.push(Fact { t, v: (0..2).any(|s| matches!((c[s], d[s]), (Some(p), Some(q)) if p < q)) as u64 });
            // or that one is below the other, by what they range over or as a side has asked
            let sure = (0..2).all(|s| match (self.back(s, x), self.back(s, y)) {
                (Some(p), Some(q)) => {
                    let (e, g) = (x86::tv_term::range(&self.a[s], self.f[s], p), x86::tv_term::range(&self.a[s], self.f[s], q));
                    e.1 < g.0 || self.f[s].iter().any(|f| f.v == 1 && matches!(self.a[s].ns[f.t], Node::Bin(Op::Lt, u, w) if u == p && w == q))
                }
                _ => false,
            });
            if sure { v.push(Fact { t, v: 1 }); }
        } }
        let mut r: Vec<Fact> = vec![];
        for f in v { if !matches!(self.out.ns[f.t], Node::Const(_)) && !r.iter().any(|g| (g.t, g.v) == (f.t, f.v)) && self.holds(&f) { r.push(f); } }
        for f in counted { if !r.iter().any(|g| g.t == f.t) { r.push(f); } }
        // an order that one side has of a number that the pair calls otherwise: the length of the entry, which on the other side is that of a later round
        for s in 0..2 { for f in self.f[s] {
            let (Node::Bin(Op::Lt, u, y), 1) = (self.a[s].ns[f.t], f.v) else { continue };
            if !matches!(self.a[s].ns[y], Node::Var(k) if k < V_CUT) || matches!(self.a[s].ns[u], Node::Const(_)) { continue; }
            let named = |j: &Self, t: usize| -> std::collections::BTreeSet<usize> { j.to.iter().filter(|(w, _)| [w.0, w.1][s] == t && w.0 != w.1).map(|(_, t)| *t).collect() };
            let (us, ys) = (named(self, u), named(self, y));
            for &y in ys.iter().take(3) { for &u in us.iter().take(3) {
                let f = Fact { t: x86::tv_term::bin(&mut self.out, Op::Lt, u, y, 8), v: 1 };
                if matches!(self.out.ns[f.t], Node::Const(_)) || r.iter().any(|g| g.t == f.t) { continue; }
                if (0..2).all(|s| self.back(s, f.t).is_some_and(|t| super::trial::is(&mut self.a[s], self.f[s], t, 1))) { r.push(f); }
            } }
        } }
        // two that differ on both sides may have one order on both: a loop that begins below its bound and ends where it is met (LLVM's `!=` for MIR's `<`)
        let differ: Vec<(usize, usize)> = r.iter().filter(|f| f.v == 0).filter_map(|f| match self.out.ns[f.t] { Node::Bin(Op::Eq, x, y) if ![x, y].iter().any(|t| matches!(self.out.ns[*t], Node::Const(_))) => Some((x, y)), _ => None }).collect();
        for (x, y) in differ.into_iter().take(16) { for (x, y) in [(x, y), (y, x)] {
            let f = Fact { t: x86::tv_term::bin(&mut self.out, Op::Lt, x, y, 8), v: 1 };
            if r.iter().any(|g| g.t == f.t) { break; }
            if (0..2).all(|s| self.back(s, f.t).is_some_and(|t| super::trial::is(&mut self.a[s], self.f[s], t, 1))) { r.push(f); break; }
        } }
        // the low bytes of an argument, whose upper ones one side has cleared
        for i in 0..self.all.len() {
            let (o, n) = self.all[i];
            let narrow = |a: &Arena, t: usize| match a.ns[t] { Node::Low(k, x) => match a.ns[x] { Node::Var(v) if v < V_CUT => Some((k, v)), _ => None }, _ => None };
            let (k, v) = match (narrow(&self.a[0], o), narrow(&self.a[1], n), self.a[0].ns[o], self.a[1].ns[n]) { (Some(e), None, _, Node::Var(v)) | (None, Some(e), Node::Var(v), _) if e.1 == v => e, _ => continue };
            let Some(&x) = self.to.get(&(o, n)) else { continue };
            let y = var(&mut self.out, v);
            for w in [1, 2, 4] {
                if w > k { break; }
                let (p, q) = (low(&mut self.out, w, x), low(&mut self.out, w, y));
                if p == q { break; }
                let f = Fact { t: x86::tv_term::bin(&mut self.out, Op::Eq, p, q, 8), v: 1 };
                if !r.iter().any(|g| g.t == f.t) { r.push(f); }
            }
        }
        // an argument that both know not to be 0
        for k in (V_GPR..V_CUT).filter(|k| *k != 7 && *k != 9) {
            let at = [0, 1].map(|s| self.a[s].ns.iter().position(|n| *n == Node::Var(k)));
            let [Some(x), Some(y)] = at else { continue };
            if x86::tv_term::range(&self.a[0], self.f[0], x).0 == 0 || x86::tv_term::range(&self.a[1], self.f[1], y).0 == 0 { continue; }
            let v = var(&mut self.out, k);
            if x86::tv_term::range(&self.out, &r, v).0 > 0 { continue; }
            let z = konst(&mut self.out, 0);
            r.push(Fact { t: x86::tv_term::bin(&mut self.out, Op::Eq, v, z, 8), v: 0 });
        }
        // what a number of the entry is taken off is not below it (`short`)
        let ts: Vec<(usize, usize)> = self.to.values().filter_map(|t| match self.out.ns[*t] { Node::Bin(Op::Sub, x, y) if matches!((self.out.ns[x], self.out.ns[y]), (Node::Var(i), Node::Var(k)) if i >= V_CUT && k < V_CUT) => Some((x, y)), _ => None }).collect::<std::collections::BTreeSet<_>>().into_iter().take(8).collect();
        for (x, y) in ts {
            let f = Fact { t: x86::tv_term::bin(&mut self.out, Op::Lt, x, y, 8), v: 0 };
            if r.iter().any(|g| g.t == f.t) { continue; }
            if (0..2).all(|s| self.back(s, f.t).is_some_and(|t| super::trial::is(&mut self.a[s], self.f[s], t, 0))) { r.push(f); }
        }
        // a count is no more than the address that goes up beside it, which no object lets go round the end: so the count does not either
        let moved = |a: &Arena, t: usize| matches!(a.ns[t], Node::Bin(Op::Add, x, c) if matches!(a.ns[c], Node::Const(c) if 1 < c && c >> 32 == 0) && !matches!(a.ns[x], Node::Var(k) if k < V_CUT));
        let far = |a: &Arena, f: &Vec<Fact>, t: usize, w: u32| x86::tv_term::range(a, f, t).1 >> w != 0 && match a.ns[t] { Node::Bin(Op::Add, ..) | Node::Load(8, _) => true, Node::Var(k) => k >= V_CUT, _ => false };
        let ps: Vec<(usize, usize)> = self.all.iter().copied().filter(|w| w.0 != w.1 && (moved(&self.a[0], w.0) || moved(&self.a[1], w.1)) && far(&self.a[0], self.f[0], w.0, 56) && far(&self.a[1], self.f[1], w.1, 56)).collect();
        let ns: Vec<(usize, usize)> = self.all.iter().copied().filter(|w| far(&self.a[0], self.f[0], w.0, 32) && far(&self.a[1], self.f[1], w.1, 32)).collect();
        for p in ps.into_iter().take(4) { let mut left = 12; for &n in ns.iter().filter(|n| **n != p) {
            let (Some(&x), Some(&y)) = (self.to.get(&p), self.to.get(&n)) else { continue };
            // one of the two sides must have it counted on
            let counted = match self.out.ns[y] {
                Node::Bin(Op::Add, u, v) => ![u, v].iter().any(|t| matches!(self.out.ns[*t], Node::Var(k) if k < V_CUT)),
                Node::Var(k) => k >= V_CUT && [n.0, n.1].iter().enumerate().any(|(s, t)| matches!(self.a[s].ns[*t], Node::Bin(Op::Add, ..))),
                _ => false,
            };
            if !counted { continue; }
            let f = Fact { t: x86::tv_term::bin(&mut self.out, Op::Lt, x, y, 8), v: 0 };
            if r.iter().any(|g| g.t == f.t) { continue; }
            if left == 0 { break; }
            left -= 1;
            if (0..2).all(|s| self.back(s, f.t).is_some_and(|t| super::trial::is(&mut self.a[s], self.f[s], t, 0))) { r.push(f); }
        } }
        r
    }
    /// The places of both sides, a word that one names whole and the other by halves by halves on both.
    fn halved(&mut self, c: [&Vec<Rd>; 2]) -> [Vec<Rd>; 2] {
        let copy = |v: &Vec<Rd>| v.iter().map(|e| Rd { t: e.t, n: e.n, w: e.w.map(|w| x86::ef_act::Old { n: w.n, t: w.t }), h: e.h }).collect::<Vec<_>>();
        let mut r = [copy(c[0]), copy(c[1])];
        for s in 0..2 { for k in 0..c[s].len() {
            let e = &c[s][k];
            let Some(w) = e.w else { continue };
            if w.n != 8 { continue; }
            let Some(p) = self.over(s, e.t).and_then(|t| self.back(1 - s, t)) else { continue };
            if !c[1 - s].iter().any(|y| y.t == p && y.w.is_some_and(|w| w.n == 4)) { continue; }
            let (at, u) = (bin_c(&mut self.a[s], Op::Add, e.t, 4, 8), bin_c(&mut self.a[s], Op::Shr, w.t, 32, 8));
            let (lo, h) = (low(&mut self.a[s], 4, w.t), if e.h >= 8 { 4 } else { 0 });
            r[s][k].w = Some(x86::ef_act::Old { n: 4, t: lo });
            r[s][k].h = h;
            let o = x86::ef_act::Old { n: 4, t: u };
            match r[s].iter_mut().find(|e| e.t == at) { Some(e) => if e.w.is_none() { e.w = Some(o); e.h = h; }, None => r[s].push(Rd { t: at, n: 4, w: Some(o), h }) }
        } }
        r
    }
    fn cans(&mut self, c: [&Vec<Rd>; 2]) -> Vec<Rd> {
        let mut v: Vec<Rd> = vec![];
        // `counter * stride` that the join has
        let ms: Vec<(usize, u64)> = (0..self.out.ns.len()).filter_map(|t| match self.out.ns[t] { Node::Bin(Op::Mul, x, z) => match self.out.ns[z] { Node::Const(z) if z >= 8 => Some((x, z)), _ => None }, _ => None }).collect();
        for s in 0..2 {
            let mut ts: Vec<usize> = vec![];
            for e in c[s] {
                if let Some(t) = self.over(s, e.t) { ts.push(t); }
                // the counter may be a number on this side, and the place no longer say so
                if e.w.is_none() { continue; }
                for &(x, z) in &ms {
                    let Some(k) = self.back(s, x).and_then(|k| if let Node::Const(k) = self.a[s].ns[k] { Some(k) } else { None }) else { continue };
                    let u = bin_c(&mut self.a[s], Op::Add, e.t, k.wrapping_mul(z).wrapping_neg(), 8);
                    let Some(u) = self.over(s, u) else { continue };
                    let (b, c) = match self.out.ns[u] { Node::Bin(Op::Add, b, c) => if let Node::Const(c) = self.out.ns[c] { (b, c) } else { (u, 0) }, _ => (u, 0) };
                    ts.push(self.at(Some(b), x, z, c));
                }
            }
            for t in ts {
                let n = |j: &mut J, s: usize| { let t = j.back(s, t)?; c[s].iter().filter(|e| e.t == t).map(|e| e.n).max() };
                if std::env::var("JCANS").is_ok() { let (p, q) = (self.back(0, t), self.back(1, t)); eprintln!("  JC {s} {} : {:?} {} | {:?} {}", show(&self.out, t, 8), n(self, 0), p.map_or(String::new(), |p| show(&self.a[0], p, 8)), n(self, 1), q.map_or(String::new(), |p| show(&self.a[1], p, 8))); }
                if let (Some(x), Some(y)) = (n(self, 0), n(self, 1)) { if !v.iter().any(|e| e.t == t) { v.push(Rd { t, n: x.min(y), w: None, h: 0 }); } }
                // what is there, if both know it
                let (Some(p), Some(q)) = (self.back(0, t), self.back(1, t)) else { continue };
                let w = |s: usize, t: usize| c[s].iter().find(|e| e.t == t).and_then(|e| e.w.map(|w| (w, e.h)));
                if let (Some((x, h)), Some((y, k))) = (w(0, p), w(1, q)) { if x.n == y.n { let u = self.term(x.t, y.t); if let Some(e) = v.iter_mut().find(|e| e.t == t) { e.w = Some(x86::ef_act::Old { n: x.n, t: u }); e.h = h.min(k); } } }
            }
        }
        // two places that the registers have as one, as each side may write it its own way: an index that was reduced on one only
        let at = |a: &Arena, t: usize| match a.ns[t] { Node::Bin(Op::Add, x, c) => if let Node::Const(c) = a.ns[c] { (x, c) } else { (t, 0) }, _ => (t, 0) };
        for x in c[0] { for y in c[1] {
            let ((p, k), (q, l)) = (at(&self.a[0], x.t), at(&self.a[1], y.t));
            if k != l { continue; }
            let Some(&b) = self.to.get(&(p, q)) else { continue };
            if matches!(self.out.ns[b], Node::Const(_)) { continue; }
            let t = bin_c(&mut self.out, Op::Add, b, k, 8);
            if v.iter().any(|e| e.t == t) { continue; }
            let w = match (x.w, y.w) { (Some(o), Some(n)) if o.n == n.n => Some(x86::ef_act::Old { n: o.n, t: self.term(o.t, n.t) }), _ => None };
            v.push(Rd { t, n: x.n.min(y.n), w, h: if w.is_some() { x.h.min(y.h) } else { 0 } });
        } }
        v
    }
    fn pk(&mut self, x: &PK, y: &PK) -> Option<PK> {
        match (x, y) { (PK::Word(o), PK::Word(n)) => Some(PK::Word(self.term(*o, *n))), (PK::Own { ob, off }, PK::Own { ob: b, off: n }) if ob == b => Some(PK::Own { ob: *ob, off: self.term(*off, *n) }), _ => None }
    }
    fn pl(&mut self, x: &SPl, y: &SPl) -> Option<SPl> {
        if x.ty != y.ty || x.var != y.var { return None; }
        let p = self.pk(&x.p, &y.p)?;
        let meta = match (&x.meta, &y.meta) { (None, None) => None, (Some(u), Some(v)) => Some(self.pk(u, v)?), _ => return None };
        Some(SPl { p, meta, ty: x.ty, var: x.var })
    }
    fn ck(&mut self, x: Ck, y: Ck) -> Option<Ck> {
        if x.n != y.n { return None; }
        let nil = [konst(&mut self.a[0], 0), konst(&mut self.a[1], 0)];
        let k = match (x.k, y.k) {
            (CK::Un, CK::Un) => CK::Un,
            (CK::Int(o), CK::Int(n)) => CK::Int(self.term(o, n)),
            (CK::Nil(o), CK::Nil(n)) => CK::Nil(self.term(o, n)),
            (CK::Word(o) | CK::Int(o), CK::Word(n) | CK::Int(n)) if x.n == 8 => CK::Word(self.term(o, n)),
            (CK::Un, CK::Int(n)) if x.n <= 8 => CK::Int(self.term(nil[0], n)),
            (CK::Int(o), CK::Un) if x.n <= 8 => CK::Int(self.term(o, nil[1])),
            (CK::Un, CK::Word(n)) if x.n == 8 => CK::Word(self.term(nil[0], n)),
            (CK::Word(o), CK::Un) if x.n == 8 => CK::Word(self.term(o, nil[1])),
            (CK::Own { ob, off }, CK::Own { ob: b, off: n }) if ob == b => CK::Own { ob, off: self.term(off, n) },
            _ => CK::Any,
        };
        Some(Ck { n: x.n, k })
    }
    fn st(&mut self, x: &SSt, y: &SSt) -> Result<SSt, &'static str> {
        if x.frs.len() != y.frs.len() || x.mark != y.mark { return Err("join: activations"); }
        if x.obs.len() != y.obs.len() { return Err("join: objects"); }
        let (mut frs, mut obs) = (vec![], vec![]);
        for (f, g) in x.frs.iter().zip(&y.frs) {
            if (f.inst, f.bb, f.out, f.next, f.locs.len()) != (g.inst, g.bb, g.out, g.next, g.locs.len()) { return Err("join: blocks"); }
            let dest = match (&f.dest, &g.dest) { (None, None) => None, (Some(p), Some(q)) => Some(self.pl(p, q).ok_or("join: a result's place")?), _ => return Err("join: a result's place") };
            let mut locs = vec![];
            for (l, k) in f.locs.iter().zip(&g.locs) {
                locs.push(match (l, k) { (LK::Priv(o), LK::Priv(n)) if o == n => LK::Priv(*o), (LK::Pub(t, n, h), LK::Pub(u, k, j)) if n == k || !*h || !*j => LK::Pub(self.term(*t, *u), *n.max(k), *h && *j), (LK::Priv(_), LK::Priv(_)) => return Err("join: a local's object"), (LK::Pub(..), LK::Pub(..)) => return Err("join: a local's size"), _ => return Err("join: a local") });
            }
            frs.push(SFr { inst: f.inst, bb: f.bb, out: f.out, next: f.next, dest, locs });
        }
        for (o, q) in x.obs.iter().zip(&y.obs) {
            if (o.al, o.pos) != (q.al, q.pos) { return Err("join: an object"); }
            // one that only one way has alive is not known to be
            if !o.live || !q.live { obs.push(Ob { cs: vec![], live: false, al: o.al, pos: o.pos }); continue; }
            // in other pieces: what is left of a value that is written anew before it is read, as the result of a checked sum
            if o.cs.len() != q.cs.len() {
                let n = |v: &Vec<Ck>| v.iter().map(|c| c.n).sum::<usize>();
                if n(&o.cs) != n(&q.cs) { return Err("join: an object's size"); }
                obs.push(Ob { cs: vec![Ck { n: n(&o.cs), k: CK::Any }], live: true, al: o.al, pos: o.pos });
                continue;
            }
            let mut cs = vec![];
            for (c, d) in o.cs.iter().zip(&q.cs) { cs.push(self.ck(*c, *d).ok_or("join: a chunk")?); }
            obs.push(Ob { cs, live: o.live, al: o.al, pos: o.pos });
        }
        Ok(SSt { frs, obs, log: vec![], mark: x.mark, hint: vec![] })
    }
    /// The slots that both have; `all`: they have the same ones.
    fn stk(&mut self, x: &[Slot], y: &[Slot], all: bool) -> Result<Vec<Slot>, &'static str> {
        let v: Vec<Slot> = x.iter().filter_map(|s| y.iter().find(|k| (k.off, k.n) == (s.off, s.n)).map(|k| Slot { off: s.off, n: s.n, t: self.term(s.t, k.t) })).collect();
        if all && (v.len() != x.len() || v.len() != y.len()) { return Err("join: what is kept"); }
        Ok(v)
    }
    fn ms(&mut self, x: &MS, y: &MS) -> Result<MS, &'static str> {
        if x.pc != y.pc || x.log.len() != y.log.len() { return Err("join: the machine"); }
        // a word that both know, before the parts of it that they hold: a part named first is one of nothing
        let word = |a: &Arena, t: usize| {
            let (n, t) = if let Node::Low(n, x) = a.ns[t] { (n, x) } else { (8, t) };
            let (c, t) = match a.ns[t] { Node::Bin(Op::Shr, x, c) => if let Node::Const(c) = a.ns[c] { (c, x) } else { (0, t) }, _ => (0, t) };
            (matches!(a.ns[t], Node::Var(_)) && (n < 8 || c > 0)).then_some((n, c, t))
        };
        let parts: Vec<(usize, usize)> = x.g.iter().zip(&y.g).filter_map(|(p, q)| { let (u, v) = (word(&self.a[0], *p)?, word(&self.a[1], *q)?); ((u.0, u.1) == (v.0, v.1) && self.all.contains(&(u.2, v.2))).then_some((u.2, v.2)) }).collect();
        for (p, q) in parts { self.term(p, q); }
        let g = (0..16).map(|r| self.term(x.g[r], y.g[r])).collect();
        let stk = self.stk(&x.stk, &y.stk, false)?;
        let mut log = vec![];
        for (u, w) in x.log.iter().zip(&y.log) { if u.n != w.n { return Err("join: a write"); } log.push(Wr { at: self.term(u.at, w.at), n: u.n, t: self.term(u.t, w.t) }); }
        Ok(MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk, pc: x.pc, log, x: vec![], hs: x.hs.clone() })
    }
}

/// How many comparisons to look at both outcomes of: only a choice by a condition needs it.
/// The larger of the bytes `p` and `q`, and `c`, as the machine computes it.
pub fn greater(a: &mut Arena, p: usize, q: usize, c: u64) -> usize {
    use x86::tv_term::bin;
    let z = konst(a, 0);
    let (d, l) = (bin(a, Op::Xor, p, q, 8), bin(a, Op::Lt, p, q, 8));
    let m = bin(a, Op::Sub, z, l, 8);
    let e = bin(a, Op::And, d, m, 8);
    let t = bin(a, Op::Xor, p, e, 8);
    let t = bin_c(a, Op::Add, t, c, 8);
    low(a, 1, t)
}

fn same_byte(a: &mut Arena, x: usize, y: usize) -> usize { x86::tv_term::bin(a, Op::Eq, x, y, 8) }

fn deep(a: &Arena, t: usize) -> u8 {
    let t = if let Node::Low(_, x) = a.ns[t] { x } else { t };
    let t = if let Node::Bin(Op::Add, x, _) = a.ns[t] { x } else { t };
    let t = if let Node::Low(_, x) = a.ns[t] { x } else { t };
    choice(a, t) as u8
}

/// Those that MIR has as numbers of `size` bytes.
fn words(st: [&SSt; 2], size: u64) -> Vec<(usize, usize)> {
    let mut v = vec![];
    for (o, q) in st[0].obs.iter().zip(&st[1].obs) { for (c, d) in o.cs.iter().zip(&q.cs) { if let (CK::Int(x), CK::Int(y)) = (c.k, d.k) { if (c.n as u64, d.n as u64) == (size, size) { v.push((x, y)); } } } }
    v
}

/// The terms of a state, side by side, for what is part of what.
fn pairs(m: [&MS; 2], st: [&SSt; 2]) -> Vec<(usize, usize)> {
    let mut v: Vec<(usize, usize)> = m[0].g.iter().copied().zip(m[1].g.iter().copied()).collect();
    for s in &m[0].stk { if let Some(k) = m[1].stk.iter().find(|k| (k.off, k.n) == (s.off, s.n)) { v.push((s.t, k.t)); } }
    for (o, q) in st[0].obs.iter().zip(&st[1].obs) { for (c, d) in o.cs.iter().zip(&q.cs) { if let (CK::Int(x) | CK::Word(x), CK::Int(y) | CK::Word(y)) = (c.k, d.k) { v.push((x, y)); } } }
    v.sort();
    v.dedup();
    v
}

/// What a branch back is made by in each function: the bound of a loop.
pub static BOUNDS: std::sync::OnceLock<Vec<Vec<u64>>> = std::sync::OnceLock::new();
/// What the code of each function compares with: a counter's bound is one of these, whatever its first rounds tell of it.
pub static ASKED: std::sync::OnceLock<Vec<Vec<u64>>> = std::sync::OnceLock::new();

/// The number that a fact has for the variable `t`, or `t`: where a count is 0 because an argument is, that says less than the 0.
fn plain_num(a: &mut Arena, f: &Vec<Fact>, t: usize) -> usize {
    if !matches!(a.ns[t], Node::Var(_)) { return t; }
    match f.iter().find(|f| f.t == t) { Some(x) => intern(a, Node::Const(x.v)), None => t }
}

fn start<'a>(f0: usize, a: [&Arena; 2], f: [&'a Vec<Fact>; 2], m: [&MS; 2], st: [&SSt; 2]) -> J<'a> {
    let mut a = a.map(|a| Arena { ns: a.ns.clone() });
    let ids = [0, 1].map(|s| (0..V_CUT).map(|k| var(&mut a[s], k)).collect());
    let ids: [Vec<usize>; 2] = ids;
    let nums = (V_GPR..V_GPR + 16).filter(|&k| (0..2).any(|s| { let r = x86::tv_term::range(&a[s], f[s], ids[s][k]); r.0 == r.1 })).collect();
    let all = pairs(m, st).into_iter().map(|w| if w.0 == w.1 { w } else { (plain_num(&mut a[0], f[0], w.0), plain_num(&mut a[1], f[1], w.1)) }).collect();
    J { short: BTreeMap::new(), a, f, ids, out: Arena { ns: vec![] }, to: BTreeMap::new(), ps: vec![], all, words: words(st, 8), fours: words(st, 4), plain: BTreeMap::new(), asked: ASKED.get().and_then(|v| v.get(f0)).map_or(&[], |v| v.as_slice()), bounds: BOUNDS.get().and_then(|v| v.get(f0)).map_or(&[], |v| v.as_slice()), held: [vec![], vec![]], busy: vec![], open: vec![], told: vec![], nums }
}

/// Whether two terms are made alike of pairs that there are; `true` if of one that memory tells or that is fixed: an address counted from there.
fn alike(j: &J, p: usize, q: usize, d: usize) -> Option<bool> {
    if j.told.contains(&(p, q)) { return Some(true); }
    match (j.a[0].ns[p], j.a[1].ns[q]) {
        (Node::Var(i), Node::Var(k)) if i == k && i < V_CUT => return Some(true),
        (Node::Const(c), Node::Const(e)) if c == e => return Some(false),
        (Node::Bin(o, x, y), Node::Bin(e, u, v)) if o == e && d > 0 => if let (Some(x), Some(y)) = (alike(j, x, u, d - 1), alike(j, y, v, d - 1)) { return Some(matches!(o, Op::Add) && (x || y)); },
        _ => {}
    }
    if j.all.contains(&(p, q)) { return Some(false); }
    // or the next of each is there: a counter that the machine has moved on already
    let less = |a: &Arena, t: usize| match a.ns[t] { Node::Bin(Op::Add, x, c) => if let Node::Const(c) = a.ns[c] { (x, c) } else { (t, 0) }, _ => (t, 0) };
    let var = |a: &Arena, t: usize| matches!(a.ns[t], Node::Var(i) if i >= V_CUT);
    if var(&j.a[0], p) && var(&j.a[1], q) && j.all.iter().any(|w| { let (x, y) = (less(&j.a[0], w.0), less(&j.a[1], w.1)); x.0 == p && y.0 == q && x.1 == y.1 }) { Some(false) } else { None }
}

/// To the pairs what the two know to be in memory at the places that are a pair.
fn beside(j: &mut J, c: [&Vec<Rd>; 2]) {
    for s in 0..2 { j.held[s] = c[s].iter().filter_map(|e| e.w).filter(|w| w.n == 1).map(|w| w.t).collect(); }
    let at = |a: &Arena, t: usize| match a.ns[t] { Node::Bin(Op::Add, x, c) => if let Node::Const(c) = a.ns[c] { (x, c) } else { (t, 0) }, _ => (t, 0) };
    loop {
        let mut new = vec![];
        for x in c[0] { for y in c[1] {
            let (Some(v), Some(w)) = (x.w, y.w) else { continue };
            let ((p, k), (q, l)) = (at(&j.a[0], x.t), at(&j.a[1], y.t));
            if v.n != w.n || k != l { continue; }
            let one = alike(j, p, q, 4);
            if one == Some(true) && !j.told.contains(&(v.t, w.t)) { j.told.push((v.t, w.t)); new.push((v.t, w.t)); continue; }
            if one.is_some() && !j.all.contains(&(v.t, w.t)) && !new.contains(&(v.t, w.t)) { new.push((v.t, w.t)); }
        } }
        if new.is_empty() { return; }
        for p in new { if !j.all.contains(&p) { j.all.push(p); } }
    }
}

/// Two calls at one place.
pub fn sites(x: &Site, y: &Site) -> Result<Site, &'static str> {
    if (x.f, x.to, x.next) != (y.f, y.to, y.next) { return Err("join: a call"); }
    let mut j = start(x.f, [&x.a, &y.a], [&x.facts, &y.facts], [&x.m, &y.m], [&x.st, &y.st]);
    let m = j.ms(&x.m, &y.m)?;
    let st = j.st(&x.st, &y.st)?;
    let area = j.term(x.area, y.area);
    let dest = match (&x.dest, &y.dest) { (None, None) => None, (Some(p), Some(q)) => Some(j.pl(p, q).ok_or("join: a result's place")?), _ => return Err("join: a result's place") };
    let kept = j.stk(&x.kept, &y.kept, true)?;
    let bare = j.stk(&x.bare, &y.bare, false)?;
    let facts = j.facts();
    let cans = j.halved([&x.cans, &y.cans]);
    let cans = j.cans([&cans[0], &cans[1]]);
    if std::env::var("SHOW").is_ok() { eprintln!("  SITE {} {:x}: vars {} {} -> {}, facts {} {} -> {}, cans {} {} -> {}, slots {} {} -> {}, kept {}, log {}", x.f, x.m.pc, x.nv, y.nv, j.ps.len(), x.facts.len(), y.facts.len(), facts.len(), x.cans.len(), y.cans.len(), cans.len(), x.m.stk.len(), y.m.stk.len(), m.stk.len(), kept.len(), m.log.len()); }
    Ok(super::slim::site(Site { f: x.f, to: x.to, facts, m, st, nv: j.ps.len(), area, dest, next: x.next, kept, bare, cans, a: j.out }))
}

/// Two cuts at one place, with a place of MIR on the terms of each.
pub fn stops(x: &Stop, y: &Stop, d: Option<[&SPl; 2]>) -> Result<(Stop, Option<SPl>), &'static str> { together(x, y, d).map(|(c, d, _)| (c, d)) }

/// The same, and how many terms that were made of others are now variables of which nothing tells so.
pub fn together(x: &Stop, y: &Stop, d: Option<[&SPl; 2]>) -> Result<(Stop, Option<SPl>, usize), &'static str> {
    let t = std::time::Instant::now();
    let r = one_of(x, y, d);
    if t.elapsed().as_millis() >= 100 { eprintln!("slow join: {} ms at {:x} of {}, facts {} {}, terms {} {}", t.elapsed().as_millis(), x.m.pc, x.f, x.facts.len(), y.facts.len(), x.a.ns.len(), y.a.ns.len()); }
    r
}

/// What a flag of MIR that the two have otherwise adds to the terms that the join has forgotten.
pub const FLAG: usize = 1 << 32;

/// How many flags there are: a byte of MIR that is 0 on one side and 1 on the other, as whether a value is to be dropped yet.
fn flags(j: &J, st: [&SSt; 2]) -> usize {
    let bit = |a: &Arena, t: usize| if let Node::Const(c @ (0 | 1)) = a.ns[t] { Some(c) } else { None };
    let two = |x: usize, y: usize| bit(&j.a[0], x).zip(bit(&j.a[1], y)).is_some_and(|(x, y)| x != y);
    let obs = st[0].obs.iter().zip(&st[1].obs).filter(|(x, y)| x.live && y.live && x.cs.len() == y.cs.len()).flat_map(|(x, y)| x.cs.iter().zip(&y.cs)).filter(|(x, y)| x.n == 1 && y.n == 1 && matches!((&x.k, &y.k), (CK::Int(x), CK::Int(y)) if two(*x, *y))).count();
    let own = st[0].frs.iter().zip(&st[1].frs).flat_map(|(x, y)| x.locs.iter().zip(&y.locs)).filter(|(x, y)| matches!((x, y), (LK::Pub(x, 1, _), LK::Pub(y, 1, _)) if two(*x, *y))).count();
    obs + own
}

fn one_of(x: &Stop, y: &Stop, d: Option<[&SPl; 2]>) -> Result<(Stop, Option<SPl>, usize), &'static str> {
    if x.f != y.f { return Err("join: a function"); }
    let mut j = start(x.f, [&x.a, &y.a], [&x.facts, &y.facts], [&x.m, &y.m], [&x.st, &y.st]);
    beside(&mut j, [&x.cans, &y.cans]);
    let m = j.ms(&x.m, &y.m)?;
    let st = j.st(&x.st, &y.st)?;
    let d = match d { Some(d) => Some(j.pl(d[0], d[1]).ok_or("join: a result's place")?), None => None };
    let cans = j.cans([&x.cans, &y.cans]);
    let facts = j.facts();
    if std::env::var("MERGE").is_ok() { eprintln!("  PAIRS {:x} {}", m.pc, j.ps.iter().enumerate().map(|(k, (o, n))| format!("v{} = {} | {}", V_CUT + k, show(&j.a[0], *o, 6), show(&j.a[1], *n, 6))).collect::<Vec<_>>().join("; ")); }
    let two = flags(&j, [&x.st, &y.st]);
    let c = Stop { f: x.f, facts, m, st, nv: j.ps.len(), cans, a: j.out };
    if std::env::var("MERGE").is_ok() { for y in [x, y] { if let Some(e) = missed(&c, &y.a, &y.facts, &y.m, &y.st, &y.cans) { if std::env::var("SHOW").is_ok() { eprintln!("  MISSED {e} at {:x}", c.m.pc); } } } }
    if std::env::var("SHOW").is_ok() { eprintln!("  STOP {} {:x}: vars {} {} -> {}, facts {} {} -> {}, cans {} {} -> {}, slots {} {} -> {}", c.f, c.m.pc, x.nv, y.nv, c.nv, x.facts.len(), y.facts.len(), c.facts.len(), x.cans.len(), y.cans.len(), c.cans.len(), x.m.stk.len(), y.m.stk.len(), c.m.stk.len()); }
    let made = |a: &Arena, t: usize| !matches!(a.ns[t], Node::Var(_) | Node::Const(_));
    let byte = |a: &Arena, t: usize| matches!(a.ns[t], Node::Low(..));
    // of the low bytes of something it counts more: a height that the machine computes later
    let lost: usize = j.ps.iter().map(|(o, n)| if byte(&j.a[0], *o) || byte(&j.a[1], *n) { 1000 } else if made(&j.a[0], *o) && made(&j.a[1], *n) { 1 } else { 0 }).sum();
    let (c, d) = super::slim::stop(c, d);
    Ok((c, d, lost + FLAG * two))
}

/// The cut without the facts that the state it is made of does not show of itself: one that knows more refuses its own.
pub fn known_of(c: &mut Stop, a: &Arena, fs: &Vec<Fact>, m: &MS, st: &SSt) {
    use vstd::prelude::*;
    use x86::ef_join::*;
    let mut a = Arena { ns: a.ns.clone() };
    let mut ids: Vec<usize> = (0..V_CUT).map(|k| var(&mut a, k)).collect();
    let (is, _) = x86::ef_match::at_cut(c, &mut a, fs, m, st);
    if is.len() != c.nv { return; }
    ids.extend(is);
    if facts_join(&c.a, &c.facts, &ids, Ghost::assume_new(), &mut a, fs) { return; }
    let all = std::mem::take(&mut c.facts);
    c.facts = all.into_iter().filter(|f| facts_join(&c.a, &vec![Fact { t: f.t, v: f.v }], &ids, Ghost::assume_new(), &mut a, fs)).collect();
}

/// Which part of the check that a state arrives at `c` refuses it.
pub fn missed(c: &Stop, a: &Arena, fs: &Vec<Fact>, m: &MS, st: &SSt, cans: &Vec<Rd>) -> Option<&'static str> {
    use vstd::prelude::*;
    use x86::ef_join::*;
    let mut a = Arena { ns: a.ns.clone() };
    let mut fs = fs.clone();
    let mut fs2 = x86::ef_cans::rds_open(Ghost::assume_new(), cans, &mut a, &fs);
    std::mem::swap(&mut fs, &mut fs2);
    let mut ids: Vec<usize> = (0..V_CUT).map(|k| var(&mut a, k)).collect();
    let (is, ps) = x86::ef_match::at_cut(c, &mut a, &fs, m, st);
    if is.len() != c.nv { return Some("the variables"); }
    ids.extend(is);
    if !mach_same(&c.a, &c.m, &ids, Ghost::assume_new(), &mut a, &fs, Ghost::assume_new(), m) {
        if std::env::var("MERGE").is_ok() { for k in 0..16 { if !term_same(&c.a, c.m.g[k], &ids, Ghost::assume_new(), &mut a, &fs, m.g[k]) {
            let y = x86::ef_join::build(&c.a, c.m.g[k], &ids, &mut a, 40);
            eprintln!("  REG {k}: {} is not {}; it is {}", show(&c.a, c.m.g[k], 9), y.map_or("nothing".into(), |y| show(&a, y, 9)), show(&a, m.g[k], 9));
        } }
        for k in &c.m.stk { if slot_same_x(&c.a, &ids, Ghost::assume_new(), &mut a, &fs, k, &m.stk).is_none() {
            let y = x86::ef_join::build(&c.a, k.t, &ids, &mut a, 40);
            eprintln!("  SLOT {:x} {}: {} is {}, not {}", k.off, k.n, show(&c.a, k.t, 9), y.map_or("nothing".into(), |y| show(&a, y, 9)), m.stk.iter().filter(|s| s.off <= k.off && k.off < s.off + 8 || s.off == k.off).map(|s| format!("{:x} {} {}", s.off, s.n, show(&a, s.t, 9))).collect::<Vec<_>>().join(", "));
        } } }
        return Some("the machine");
    }
    if !mir_same(&c.a, &c.st, &ids, Ghost::assume_new(), &mut a, &fs, st, &ps) {
        if std::env::var("MERGE").is_ok() {
            for (f, g) in c.st.frs.iter().zip(&st.frs) { for (i, (x, y)) in f.locs.iter().zip(&g.locs).enumerate() { if let (x86::ef_state::LK::Pub(x, _, h), x86::ef_state::LK::Pub(y, _, j)) = (x, y) {
                if *h && !*j || !term_same(&c.a, *x, &ids, Ghost::assume_new(), &mut a, &fs, *y) { eprintln!("  LOCAL {}:{i}: {} ({h}) is not {} ({j})", f.inst, show(&c.a, *x, 9), show(&a, *y, 9)); }
            } } }
            for (i, o) in c.st.obs.iter().enumerate() { if ps[i] >= st.obs.len() || !ob_join(&c.a, o, &ids, Ghost::assume_new(), &mut a, &fs, &st.obs[ps[i]], &ps) { eprintln!("  OBJECT {i}: {} is not {}; {:?}", cks(&c.a, &o.cs), st.obs.get(ps[i]).map(|o| cks(&a, &o.cs)).unwrap_or_default(), ids[V_CUT..].iter().enumerate().map(|(k, x)| format!("v{} = {}", V_CUT + k, show(&a, *x, 8))).collect::<Vec<_>>()); } }
        }
        return Some("MIR");
    }
    if !facts_join(&c.a, &c.facts, &ids, Ghost::assume_new(), &mut a, &fs) {
        if std::env::var("MERGE").is_ok() { for f in &c.facts { if !facts_join(&c.a, &vec![Fact { t: f.t, v: f.v }], &ids, Ghost::assume_new(), &mut a, &fs) {
            let y = x86::ef_join::build(&c.a, f.t, &ids, &mut a, 40);
            eprintln!("  FACT {} = {} is not: {}", show(&c.a, f.t, 7), f.v, y.map_or("nothing".into(), |y| show(&a, y, 9)));
            if std::env::var("SHOW").is_ok() { for g in &fs { if matches!((&a.ns[g.t], &c.a.ns[f.t]), (Node::Bin(p, ..), Node::Bin(q, ..)) if p == q) { eprintln!("     here {} = {}", show(&a, g.t, 12), g.v); } } }
        } } }
        return Some("a fact");
    }
    if !x86::ef_cans::rds_join(&c.a, &c.cans, &ids, Ghost::assume_new(), &mut a, &fs, &m.log) {
        if std::env::var("MERGE").is_ok() { for e in &c.cans { if !x86::ef_cans::rds_join(&c.a, &vec![Rd { ..*e }], &ids, Ghost::assume_new(), &mut a, &fs, &m.log) {
            let y = x86::ef_join::build(&c.a, e.t, &ids, &mut a, 40);
            eprintln!("  CAN [{}]{} h{} is {}: {}", show(&c.a, e.t, 7), e.n, e.h, e.w.map_or("?".into(), |o| show(&c.a, o.t, 7)), y.map_or("nothing".into(), |y| show(&a, y, 9)));
        } } }
        return Some("what may be read");
    }
    None
}

/// Whether the node `h` is the call at the site `s`.
pub fn enters(us: &[Fun], s: &Site, c: &Stop, h: &x86::ef_walk::Hit) -> bool {
    use vstd::prelude::*;
    let mut a = Arena { ns: h.a.ns.clone() };
    let bs: Vec<usize> = (0..V_CUT).map(|k| var(&mut a, k)).collect();
    let Some((d, _)) = x86::ef_match::called_from(&a, &h.m) else { return false };
    // with what the walk knows there (`ef_walk::call_x`)
    let fs = x86::ef_beneath::beneath_x(Ghost::assume_new(), Ghost::assume_new(), &us[s.f], &mut a, &h.facts, &h.m, &h.st, c, d, us[s.to].g.stk);
    let Some(e) = x86::ef_match::at_call(s, 0, c, d, us[s.to].area.is_some(), x86::ef_bare::argc_x(&us[s.to].g.gs), &mut a, &fs, &h.m, &h.st) else { return false };
    x86::ef_enter::calls_x(Ghost::assume_new(), &us[s.f], &us[s.to], s, c, &e, &bs, &mut a, &fs, Ghost::assume_new(), &h.m, &h.st)
}

/// The same for the call at the node `h` and the site `s`, whose callee begins at the cut `c`.
pub fn missed_call(s: &Site, c: &Stop, lent: bool, argn: usize, h: &x86::ef_walk::Hit) -> Option<String> {
    use vstd::prelude::*;
    use x86::ef_join::*;
    let mut a = Arena { ns: h.a.ns.clone() };
    let fs = &h.facts;
    let mut ids: Vec<usize> = (0..V_CUT).map(|k| var(&mut a, k)).collect();
    let (d, _) = x86::ef_match::called_from(&a, &h.m)?;
    let Some(e) = x86::ef_match::at_call(s, 0, c, d, lent, argn, &mut a, &h.facts, &h.m, &h.st) else { return Some("no proposal".into()) };
    ids.extend(e.ids);
    let vars: Vec<String> = ids[V_CUT..].iter().enumerate().map(|(k, x)| format!("v{} = {}", V_CUT + k, show(&a, *x, 6))).collect();
    macro_rules! ts { ($i:expr, $x:expr) => { term_same(&s.a, $i, &ids, Ghost::assume_new(), &mut a, fs, $x) } }
    for r in [3, 5, 12, 13, 14, 15] { if !ts!(s.m.g[r], h.m.g[r]) { return Some(format!("register {r}: {} is not {}; {vars:?}", show(&s.a, s.m.g[r], 6), show(&a, h.m.g[r], 6))); } }
    for k in &s.m.stk { if slot_same_x(&s.a, &ids, Ghost::assume_new(), &mut a, fs, k, &h.m.stk).is_none() { return Some(format!("slot {}: {}; {vars:?}", k.off, show(&s.a, k.t, 6))); } }
    for (i, f) in s.st.frs.iter().enumerate() { if !fr_join(&s.a, f, &ids, Ghost::assume_new(), &mut a, fs, &h.st.frs[i], &e.ps) { return Some(format!("activation {i}; {vars:?}")); } }
    for (i, o) in s.st.obs.iter().enumerate() { if e.ps[i] >= h.st.obs.len() || !ob_join(&s.a, o, &ids, Ghost::assume_new(), &mut a, fs, &h.st.obs[e.ps[i]], &e.ps) { return Some(format!("object {i}: {} is not {}; {vars:?}", cks(&s.a, &o.cs), h.st.obs.get(e.ps[i]).map(|o| cks(&a, &o.cs)).unwrap_or_default())); } }
    for f in &s.facts { if !facts_join(&s.a, &vec![Fact { t: f.t, v: f.v }], &ids, Ghost::assume_new(), &mut a, fs) {
        if std::env::var("MERGE").is_ok() { for g in fs.iter().filter(|g| matches!((&a.ns[g.t], &s.a.ns[f.t]), (Node::Bin(p, ..), Node::Bin(q, ..)) if p == q)) { eprintln!("     here {} = {:x}", show(&a, g.t, 12), g.v); } }
        return Some(format!("fact {} = {:x}; {vars:?}", show(&s.a, f.t, 8), f.v));
    } }
    if !x86::ef_cans::rds_join(&s.a, &s.cans, &ids, Ghost::assume_new(), &mut a, fs, &h.m.log) { return Some(format!("what may be read; {vars:?}")); }
    None
}

fn cks(a: &Arena, cs: &[Ck]) -> String { cs.iter().map(|c| match c.k { CK::Un => format!("{}:un ", c.n), CK::Any => format!("{}:any ", c.n), CK::Int(t) => format!("{}:{} ", c.n, show(a, t, 6)), CK::Word(t) => format!("{}:word {} ", c.n, show(a, t, 6)), CK::Nil(t) => format!("{}:nil {} ", c.n, show(a, t, 6)), CK::Own { ob, off } => format!("{}:own {ob} + {} ", c.n, show(a, off, 6)) }).collect() }

/// Which part of `calls_x` refuses the node `h` at the site `s`, once `missed_call` has nothing to say.
pub fn missed_enter(us: &[Fun], s: &Site, c: &Stop, h: &x86::ef_walk::Hit) -> String {
    use vstd::prelude::*;
    use x86::ef_join::*;
    let (u, u2) = (&us[s.f], &us[s.to]);
    let mut a = Arena { ns: h.a.ns.clone() };
    let fs = &h.facts;
    let bs: Vec<usize> = (0..V_CUT).map(|k| var(&mut a, k)).collect();
    let Some((d, _)) = x86::ef_match::called_from(&a, &h.m) else { return "no return address".into() };
    // what the walk knows of the arguments there (`ef_beneath`)
    let fs = &x86::ef_beneath::beneath_x(Ghost::assume_new(), Ghost::assume_new(), u, &mut a, fs, &h.m, &h.st, c, d, u2.g.stk);
    let Some(e) = x86::ef_match::at_call(s, 0, c, d, u2.area.is_some(), x86::ef_bare::argc_x(&u2.g.gs), &mut a, &h.facts, &h.m, &h.st) else { return "no proposal".into() };
    if !x86::ef_enter::has_left_x(u, u2, s.to == s.f, d) { return format!("the stack: need {:x} of {:x}, at {d:x}, rec {:x}", u2.need, u.need, u2.rec); }
    let mut s2 = entry_ids(&mut a, h);
    s2.extend(e.ids2.iter());
    for r in 0..16 { if !term_same(&c.a, c.m.g[r], &s2, Ghost::assume_new(), &mut a, fs, h.m.g[r]) { return format!("the callee's register {r}"); } }
    let n = s.st.frs.len();
    for (i, f) in c.st.frs.iter().enumerate() { if !fr_join(&c.a, f, &s2, Ghost::assume_new(), &mut a, fs, &h.st.frs[n + i], &e.ps2) { 
        let g = &h.st.frs[n + i];
        let lk = |a: &Arena, st: &SSt, l: &LK| match l { LK::Pub(t, z, h) => format!("{z} at {}{}", show(a, *t, 6), if *h { ", alive" } else { "" }), LK::Priv(o) => format!("private, for {:x}: {}", st.obs[*o].pos, cks(a, &st.obs[*o].cs)) };
        for (k, (x, y)) in f.locs.iter().zip(&g.locs).enumerate() { if matches!(x, LK::Pub(..)) || matches!(y, LK::Pub(..)) { if std::env::var("SHOW").is_ok() { eprintln!("  LOCAL {k}: {} | {}; {}", lk(&c.a, &c.st, x), lk(&h.a, &h.st, y), wrote(&h.a, &h.m.log)); } } }
        return "the callee's activation".into(); } }
    for (i, o) in c.st.obs.iter().enumerate() { if e.ps2[i] >= h.st.obs.len() || !ob_join(&c.a, o, &s2, Ghost::assume_new(), &mut a, fs, &h.st.obs[e.ps2[i]], &e.ps2) { return format!("argument {i}: {} is not {}; in {} at {:x}: rdi {} rsi {} rdx {} rcx {}", cks(&c.a, &o.cs), h.st.obs.get(e.ps2[i]).map(|o| cks(&a, &o.cs)).unwrap_or_default(), c.st.frs[0].inst, c.m.pc, show(&a, h.m.g[7], 6), show(&a, h.m.g[6], 6), show(&a, h.m.g[2], 6), show(&a, h.m.g[1], 6)); } }
    for f in &c.facts { if !facts_join(&c.a, &vec![Fact { t: f.t, v: f.v }], &s2, Ghost::assume_new(), &mut a, fs) { return format!("the callee's fact {} = {:x}", show(&c.a, f.t, 8), f.v); } }
    if !x86::ef_cans::rds_join(&c.a, &c.cans, &s2, Ghost::assume_new(), &mut a, fs, &h.m.log) { return "what the callee may read".into(); }
    if !x86::ef_logs::logs_same(&mut a, fs, &h.m.log, &h.st.log, x86::ef_arrive::but_x(u)) {
        let l = |a: &Arena, l: &[Wr]| l.iter().map(|w| format!("{}@{} = {}", w.n, show(a, w.at, 5), show(a, w.t, 5))).collect::<Vec<_>>().join(", ");
        // the places that differ, of all of them
        let mut odd = vec![];
        for w in h.m.log.iter().chain(h.st.log.iter()) {
            let (x, y) = (x86::ef_logs::read(&mut a, fs, &h.m.log, w.at, w.n), x86::ef_logs::read(&mut a, fs, &h.st.log, w.at, w.n));
            if x.is_some() && x == y { continue; }
            if let (Some(x), Some(y), 1) = (x, y, w.n) { if super::trial::same(&mut a, fs, x, y, x86::ef_same::NEST) { continue; } }
            let one = |a: &Arena, t: Option<usize>| t.map(|t| show(a, t, 5)).unwrap_or("?".into());
            let t = format!("{}@{} = {} | {}", w.n, show(&a, w.at, 5), one(&a, x), one(&a, y));
            if !odd.contains(&t) { odd.push(t); }
        }
        if h.m.log.len() + h.st.log.len() > 12 {
            let far = |l: &[Wr]| l.iter().enumerate().filter(|(_, w)| x86::ef_match::past(&h.a, w.at, V_RSP).is_none()).map(|(i, w)| format!("{i}: {}@{} = {}", w.n, show(&h.a, w.at, 6), show(&h.a, w.t, 5))).collect::<Vec<_>>().join(", ");
            if std::env::var("SHOW").is_ok() { eprintln!("  KNOWN {}", fs.iter().map(|f| format!("{} = {:x}", show(&a, f.t, 6), f.v)).collect::<Vec<_>>().join("; ")); }
            if std::env::var("SHOW").is_ok() { eprintln!("  OFF THE FRAME, machine {}\n  OFF THE FRAME, MIR {}", far(&h.m.log), far(&h.st.log)); } return format!("the writes: {} and {} writes, {} places are not the same: {}", h.m.log.len(), h.st.log.len(), odd.len(), odd.iter().take(12).cloned().collect::<Vec<_>>().join(", ")); }
        return format!("the writes: {} | MIR {}", l(&a, &h.m.log), l(&a, &h.st.log));
    }
    let ar = match &e.ar { x86::ef_call::Place::Frame(o) => format!("frame {o:x}"), x86::ef_call::Place::Lent(o) => format!("lent {o:x}") };
    let mut s1 = bs.clone();
    s1.extend(e.ids.iter());
    let lent = u2.area.is_some();
    if std::env::var("SHOW").is_ok() {
        for f in &h.st.frs { for (k, l) in f.locs.iter().enumerate() { if let LK::Pub(t, z, live) = l { eprintln!("  SEEN {}:{k} {z} at {}{}", f.inst, show(&h.a, *t, 6), if *live { ", alive" } else { "" }); } } }
    }
    let part = {
        use x86::ef_enter::*;
        if !lends_x(&a, fs, u, u2, &e, &h.st) { "a local that others may see is not known to be beside the area lent" }
        else if !x86::ef_bared::bares_off_x(s, u, &a, fs, &h.st) { "a local that others may see is not known to be beside a bare place" }
        else if !places_x(&a, &bs, &h.m, e.d, &e.ar, lent) { "the place of the frame or of the area" }
        else if !mir_sizes_x(u, u2, s, c, &e, &h.st) { "the sizes of MIR's state" }
        else if !site_slots_x(u, s, &e) { "a slot" }
        else if !x86::ef_bared::bare_sizes_x(u, u2, s, &e) { "a bare place" }
        else if !args_sent_x(u2, s, &e, &h.m) { "the arguments on the stack" }
        else if !clear_x(u, u2, c, &e) { "the area lent may be in a hole, and the entry says that something is alive" }
        else if u2.area.is_some_and(|k| !area_in_x(u, e.d, &e.ar, k)) { "where the area lent is" }
        else if let (Some(k), x86::ef_call::Place::Frame(o)) = (u2.area, &e.ar) { if !area_clear_x(s, *o, k) { "a slot in the area lent" } else { "the rest" } }
        else if !mach_sizes_x(u, u2, s, c, &e, &h.m) { "the sizes of the machine's state" }
        else if !kepts_x(s, &s1, &bs, Ghost::assume_new(), &mut a, fs, &h.m) { "what is kept of the area" }
        else if !x86::ef_bared::bares_x(s, &s1, bs[V_RSP], Ghost::assume_new(), &mut a, fs, &h.m) { "what is in the bare places" }
        else { "the rest" }
    };
    format!("{part} (sizes): at {:x}, stk {:x}, pc {:x}, area {:x?} at {ar}, own {:x?} sees {}, slots {:x?}, kept {:x?}, still {} {}, vars {} {}, {} {}, holes {:x?}", e.d, u.g.stk, s.m.pc, u2.area, u.area, u.sees, s.m.stk.iter().map(|k| (k.off, k.n)).collect::<Vec<_>>(), s.kept.iter().map(|k| (k.off, k.n)).collect::<Vec<_>>(), u.still, u2.still, e.ids.len(), s.nv, e.ids2.len(), c.nv, u.hs.iter().map(|h| (h.off, h.n)).collect::<Vec<_>>())
}

fn wrote(a: &Arena, log: &Vec<x86::tv_sym::Wr>) -> String { log.iter().map(|w| format!("{}@{} = {}", w.n, crate::term(a, w.at), crate::term(a, w.t))).collect::<Vec<_>>().join(", ") }

/// Which part of `leaf_x` refuses the node `h` at the call `y` of a routine, `c2` the cut after it.
pub fn missed_leaf(c: &ctmir::sem_eff_xt::Cx, us: &[Fun], y: &Lc, c2: &Stop, h: &x86::ef_walk::Hit) -> String {
    use vstd::prelude::*;
    let (u, l) = (&us[h.f], &h.leaf.as_ref().unwrap().1);
    let mut a = Arena { ns: h.a.ns.clone() };
    let bs: Vec<usize> = (0..V_CUT).map(|k| var(&mut a, k)).collect();
    let (ids, ps) = x86::ef_match::at_cut(&y.c0, &mut a, &h.facts, &h.m, &h.st);
    let c1 = &y.y.c1;
    let mut based = h.facts.clone();
    based.push(Fact { t: bs[0], v: 0 });
    if !x86::ef_routine_x::rou_x(&a, &based, Ghost::assume_new(), &h.m, &l.args, y.k, y.r) {
        let of = |x: &x86::ef_callee::SV| x.cs.iter().map(|c| match c.k { CK::Int(t) | CK::Word(t) => super::show(&a, t, 8), CK::Own { ob, off } => format!("object {ob} at {}", super::show(&a, off, 5)), _ => "?".into() }).collect::<Vec<_>>().join(" ");
        let regs = [7, 6, 2, 1, 8, 9].map(|r| super::show(&a, h.m.g[r], 8)).join(", ");
        return format!("the registers are not the arguments: {} | {regs}", l.args.iter().map(of).collect::<Vec<_>>().join(", "));
    }
    if !x86::ef_left_x::comes_back_x(Ghost::assume_new(), u, &y.c0, c1, y.k, x86::ef_seg_leaf::need_x(y.r), Ghost::assume_new()) { return "the cut after the return".into(); }
    // as the walk asks: with what the area lent tells
    let fs = x86::ef_lent::off_lent(Ghost::assume_new(), Ghost::assume_new(), u, &mut a, h.facts.clone(), &h.m.log);
    if !x86::ef_arrive::joins_x(Ghost::assume_new(), u, &y.c0, &bs, &mut a, &fs, Ghost::assume_new(), &h.m, &h.st, &ids, &ps) {
        let e = missed(&y.c0, &a, &fs, &h.m, &h.st, &vec![]);
        if e.is_none() && !x86::ef_logs::logs_same(&mut a, &h.facts, &h.m.log, &h.st.log, x86::ef_arrive::but_x(u)) { return format!("the writes: {} | {}", wrote(&a, &h.m.log), wrote(&a, &h.st.log)); }
        if e.is_none() { return format!("the writes before: {} | {}", y.c0.m.log.len(), h.m.log.len()); }
        return format!("the cut before it: {e:?}");
    }
    if !x86::ef_dest_x::dest_x(c1, &bs, &mut a, &h.facts, &ids, &ps, &l.d, &y.y.d1) { return "where the result goes".into(); }
    let cs = match y.r { Rou::Dealloc | Rou::Free { .. } => vec![], Rou::Sys { .. } => vec![Ck { n: 8, k: CK::Int(c1.m.g[0]) }], _ => vec![Ck { n: 8, k: CK::Word(c1.m.g[0]) }] };
    let n = if cs.is_empty() { 0 } else { 8 };
    if !x86::ef_seg_leaf::place_x(c, &l.d, n) { return "the place of the result".into(); }
    if l.k.is_none() { return "it does not return".into(); }
    if x86::ef_dest_x::lands_x(Ghost::assume_new(), u, c1, c2, &y.y.d1, &cs, n, l.k.unwrap(), &y.y.bs, &y.y.ids, &y.y.ps).is_none() {
        // which part of it
        if std::env::var("MERGE").is_ok() {
            let mut a = Arena { ns: c1.a.ns.clone() };
            let to = x86::ef_put::put(&mut a, x86::ef_end::st_copy(&c1.st), &y.y.d1, &cs, n).and_then(|s| x86::ef_term::jump(s, l.k.unwrap()));
            eprintln!("  THEN {:?}", to.map(|to| missed(c2, &a, &c1.facts, &c1.m, &to, &c1.cans)));
        }
        return "the cut that follows".into();
    }
    "nothing".into()
}

/// Whether the machine gives the routine of the call `y`, made at the node `h`, what MIR gives it.
pub fn given(y: &Lc, h: &x86::ef_walk::Hit) -> bool {
    use vstd::prelude::*;
    let mut a = Arena { ns: h.a.ns.clone() };
    let mut based = h.facts.clone();
    based.push(Fact { t: var(&mut a, 0), v: 0 });
    x86::ef_routine_x::rou_x(&a, &based, Ghost::assume_new(), &h.m, &h.leaf.as_ref().unwrap().1.args, y.k, y.r)
}

/// Why the copy `y` does not take the node `h`.
pub fn missed_haul(z: &x86::ef_led::Wk, y: &x86::ef_haul_x::Hc, c2: &Stop, h: &x86::ef_walk::Hit) -> String {
    use vstd::prelude::*;
    let u = &z.t.funs[h.f];
    let mut a = Arena { ns: h.a.ns.clone() };
    let (bd, k) = x86::ef_block::here_x(&z.c, &h.st).unwrap();
    let y0 = x86::ef_haul_x::ends_in(&z.c, bd, k).unwrap();
    let Some((fs, vs)) = x86::ef_haul_x::three_x(z.rd, &mut a, &z.c, bd, &h.facts, &h.st, y0.src, y0.dst, y0.count, Ghost::assume_new()) else { return "the operands".into() };
    let n = ctmir::sem_eff_xt::x_szal(&z.c, ctmir::sem_eff_xt::x_pointee(&z.c, vs[0].ty).unwrap()).unwrap().0;
    let bs: Vec<usize> = (0..V_CUT).map(|k| var(&mut a, k)).collect();
    for (i, r) in [(0, 6), (1, 7)] { if !x86::ef_routine_x::passes_x(&a, &fs, &vs[i], true, h.m.g[r]) { return format!("operand {i}: {} | {}", vs[i].cs.iter().map(|c| match c.k { CK::Int(t) | CK::Word(t) => super::show(&a, t, 8), _ => "another".into() }).collect::<Vec<_>>().join(", "), super::show(&a, h.m.g[r], 8)); } }
    if !x86::ef_haul_x::sized_x(&mut a, &fs, &vs[2], n, h.m.g[2]) { return format!("the count: {} | {n}, {}", vs[2].cs.iter().map(|c| match c.k { CK::Int(t) => super::show(&a, t, 8), _ => "another".into() }).collect::<Vec<_>>().join(", "), super::show(&a, h.m.g[2], 8)); }
    let (ids, ps) = x86::ef_match::at_cut(&y.c0, &mut a, &fs, &h.m, &h.st);
    if y.k % 16 != 0 || u.still || u.keeps { return format!("k {}, still {}, keeps {}", y.k, u.still, u.keeps); }
    if !x86::ef_arrive::joins_x(Ghost::assume_new(), u, &y.c0, &bs, &mut a, &fs, Ghost::assume_new(), &h.m, &h.st, &ids, &ps) {
        let e = missed(&y.c0, &a, &fs, &h.m, &h.st, &vec![]);
        return format!("the cut before it: {e:?}; writes {} | {}", wrote(&a, &h.m.log), wrote(&a, &h.st.log));
    }
    if !x86::ef_left_x::comes_back_x(Ghost::assume_new(), u, &y.c0, &y.c1, y.k, 0, Ghost::assume_new()) { return "the cut after the return".into(); }
    if x86::ef_haul_x::homes_x(Ghost::assume_new(), u, z.rd, &z.c, bd, super::left_of(&z.c, bd, k).as_ref().unwrap_or(&k.terminator.kind), &y.c1, c2, &y.bs, &y.ids, &y.ps).is_none() { return "the cut that follows".into(); }
    "nothing".into()
}
