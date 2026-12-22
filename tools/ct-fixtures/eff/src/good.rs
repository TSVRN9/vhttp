//! Programs with a defined result: each `t_*` returns a digest, which `ctmir::sem_eff` must give as compiled code does.
use std::borrow::ToOwned;
use std::boxed::Box;
use std::collections::{BTreeMap, VecDeque};
use std::rc::Rc;
use std::string::{String, ToString};
use std::vec::Vec;
use core::mem::MaybeUninit;

#[inline(never)]
pub fn mix(h: u64, x: u64) -> u64 { let z = (h ^ x).wrapping_mul(0x100_0000_01b3); z << 5 | z >> 59 }

/// An opaque copy, so that rustc folds nothing.
#[inline(never)]
pub fn id<T>(x: T) -> T { x }

// ---------------------------------------------------------------- integers

macro_rules! arith {
    ($f:ident, $t:ty) => {
        #[inline(never)]
        fn $f(h: u64, a: $t, b: $t) -> u64 {
            let mut h = h;
            h = mix(h, a.wrapping_add(b) as u64);
            h = mix(h, a.wrapping_sub(b) as u64);
            h = mix(h, a.wrapping_mul(b) as u64);
            h = mix(h, match a.checked_add(b) { Some(x) => x as u64, None => 1 });
            h = mix(h, match a.checked_sub(b) { Some(x) => x as u64, None => 2 });
            h = mix(h, match a.checked_mul(b) { Some(x) => x as u64, None => 3 });
            h = mix(h, match a.checked_div(b) { Some(x) => x as u64, None => 4 });
            h = mix(h, match a.checked_rem(b) { Some(x) => x as u64, None => 5 });
            let (x, o) = a.overflowing_add(b);
            h = mix(h, x as u64 ^ o as u64);
            let (x, o) = a.overflowing_mul(b);
            h = mix(h, x as u64 ^ o as u64);
            h = mix(h, a.saturating_add(b) as u64);
            h = mix(h, a.saturating_sub(b) as u64);
            let s = (b as u32) % <$t>::BITS;
            h = mix(h, (a << s) as u64);
            h = mix(h, (a >> s) as u64);
            h = mix(h, (a & b) as u64);
            h = mix(h, (a | b) as u64);
            h = mix(h, (a ^ b) as u64);
            h = mix(h, (!a) as u64);
            h = mix(h, (a < b) as u64 + 2 * (a <= b) as u64 + 4 * (a == b) as u64 + 8 * (a > b) as u64);
            h = mix(h, match a.cmp(&b) { core::cmp::Ordering::Less => 7, core::cmp::Ordering::Equal => 8, core::cmp::Ordering::Greater => 9 });
            h = mix(h, a.count_ones() as u64);
            h = mix(h, a.swap_bytes() as u64);
            h = mix(h, a as u8 as u64 ^ a as i8 as u64);
            h = mix(h, a as u16 as u64 ^ a as i16 as u64);
            h = mix(h, a as u32 as u64 ^ a as i32 as u64);
            h = mix(h, a as u64 ^ (a as u128 >> 64) as u64);
            h = mix(h, a as i64 as u64 ^ (a as i128 >> 64) as u64);
            h
        }
    };
}
arith!(a_u8, u8);
arith!(a_u16, u16);
arith!(a_u32, u32);
arith!(a_u64, u64);
arith!(a_u128, u128);
arith!(a_usize, usize);
arith!(a_i8, i8);
arith!(a_i16, i16);
arith!(a_i32, i32);
arith!(a_i64, i64);
arith!(a_i128, i128);
arith!(a_isize, isize);

macro_rules! edges {
    ($h:ident, $f:ident, $t:ty) => {
        let e: [$t; 7] = [0, 1, <$t>::MAX, <$t>::MIN, <$t>::MAX / 2 + 1, 5, (0 as $t).wrapping_sub(3)];
        let mut i = 0;
        while i < 7 {
            let mut j = 0;
            while j < 7 {
                $h = $f($h, e[i], e[j]);
                j += 1;
            }
            i += 1;
        }
    };
}

pub fn t_unsigned() -> u64 {
    let mut h = 1;
    edges!(h, a_u8, u8);
    edges!(h, a_u16, u16);
    edges!(h, a_u32, u32);
    edges!(h, a_u64, u64);
    edges!(h, a_u128, u128);
    edges!(h, a_usize, usize);
    h
}

pub fn t_signed() -> u64 {
    let mut h = 2;
    edges!(h, a_i8, i8);
    edges!(h, a_i16, i16);
    edges!(h, a_i32, i32);
    edges!(h, a_i64, i64);
    edges!(h, a_i128, i128);
    edges!(h, a_isize, isize);
    h
}

pub fn t_unchecked() -> u64 {
    let (a, b) = (id(200u8), id(55u8));
    let (c, d) = (id(-100i32), id(7i32));
    unsafe { mix(mix(a.unchecked_add(b) as u64, a.unchecked_sub(b) as u64), mix(c.unchecked_mul(d) as u64, c.unchecked_sub(d) as u64)) }
}

pub fn t_bool_char() -> u64 {
    let (a, b) = (id(true), id(false));
    let c = id('\u{1F600}');
    let mut h = mix((a & b) as u64, (a ^ b) as u64);
    h = mix(h, (!a | b) as u64);
    h = mix(h, c as u64);
    h = mix(h, c.len_utf8() as u64);
    h = mix(h, char::from_u32(id(0xd800)).is_none() as u64);
    h = mix(h, char::from_u32(id(0x41)).map_or(0, |c| c as u64));
    h = mix(h, (id('a') < id('b')) as u64);
    h
}

// ---------------------------------------------------------------- enums and structs

#[derive(Clone, Copy, PartialEq, Debug)]
enum Dir { N, E, S, W }

#[derive(Clone, Copy)]
#[repr(i16)]
enum Neg { A = -5, B = 300, C = 7 }

enum Shape { Dot, Sq(u32), Rect { w: u16, h: u64 }, Two(u8, u8) }

#[inline(never)]
fn area(s: &Shape) -> u64 {
    match s { Shape::Dot => 1, Shape::Sq(x) => *x as u64 * *x as u64, Shape::Rect { w, h } => *w as u64 * *h, Shape::Two(a, b) => *a as u64 + *b as u64 }
}

#[inline(never)]
fn turn(d: Dir) -> Dir { match d { Dir::N => Dir::E, Dir::E => Dir::S, Dir::S => Dir::W, Dir::W => Dir::N } }

pub fn t_enums() -> u64 {
    let mut h = 3;
    let mut d = id(Dir::N);
    for _ in 0..6 {
        d = turn(d);
        h = mix(h, d as u64);
    }
    h = mix(h, (d == Dir::S) as u64);
    for n in &[Neg::A, Neg::B, Neg::C] { h = mix(h, id(*n) as i64 as u64); }
    for s in &[Shape::Dot, Shape::Sq(9), Shape::Rect { w: 3, h: 1 << 40 }, Shape::Two(250, 9)] { h = mix(h, area(s)); }
    let mut s = Shape::Sq(4);
    if let Shape::Sq(x) = &mut s { *x += 3; }
    h = mix(h, area(&s));
    s = Shape::Two(1, 2);
    mix(h, area(&s))
}

#[inline(never)]
fn opt3(x: Option<Option<Option<bool>>>) -> u64 {
    match x { None => 1, Some(None) => 2, Some(Some(None)) => 3, Some(Some(Some(false))) => 4, Some(Some(Some(true))) => 5 }
}

#[inline(never)]
fn nest(x: Result<Option<Dir>, Option<u8>>) -> u64 {
    match x { Ok(Some(d)) => 10 + d as u64, Ok(None) => 1, Err(None) => 2, Err(Some(b)) => 100 + b as u64 }
}

pub fn t_niche() -> u64 {
    let mut h = 4;
    for x in &[None, Some(None), Some(Some(None)), Some(Some(Some(false))), Some(Some(Some(true)))] { h = mix(h, opt3(id(*x))); }
    for x in &[Ok(Some(Dir::W)), Ok(None), Err(None), Err(Some(7))] { h = mix(h, nest(*x)); }
    let n = id(41u32);
    let r: Option<&u32> = id(Some(&n));
    let z: Option<&u32> = id(None);
    h = mix(h, r.map_or(9, |x| *x as u64 + 1));
    h = mix(h, z.is_none() as u64);
    let b: Option<Box<u32>> = id(Some(Box::new(77)));
    h = mix(h, match &b { Some(x) => **x as u64, None => 0 });
    h = mix(h, (core::mem::size_of_val(&b) + core::mem::size_of_val(&r) * 16) as u64);
    let nz = core::num::NonZeroU16::new(id(0));
    h = mix(h, nz.is_none() as u64);
    let c: Option<char> = id(None);
    let o: Option<core::cmp::Ordering> = id(Some(core::cmp::Ordering::Less));
    mix(h, c.is_none() as u64 + 2 * o.is_some() as u64)
}

#[derive(Clone, Copy, PartialEq)]
struct Pad { a: u8, b: u32, c: u16, d: u64, e: bool }

#[repr(C)]
#[derive(Clone, Copy)]
struct CPad { a: u8, b: u64, c: u8 }

#[inline(never)]
fn bump(p: &mut Pad) { p.b += 1; p.d ^= p.b as u64; p.e = !p.e; }

pub fn t_structs() -> u64 {
    let mut p = Pad { a: 1, b: 2, c: 3, d: 4, e: true };
    let q = p;
    bump(&mut p);
    let mut h = mix(p.a as u64 + p.b as u64, p.c as u64 ^ p.d);
    h = mix(h, (p == q) as u64 + 2 * p.e as u64);
    let c = [CPad { a: 9, b: 8, c: 7 }; 3];
    mix(h, c[id(1)].b + c[2].c as u64 + c[0].a as u64)
}

pub union Bits { a: u32, b: [u8; 4], c: f32 }

pub fn t_union() -> u64 {
    let mut u = Bits { a: id(0x0403_0201) };
    unsafe {
        let h = mix(u.b[0] as u64, u.b[3] as u64);
        u.b[1] = 0xff;
        mix(h, u.a as u64)
    }
}

// ---------------------------------------------------------------- arrays, slices, iterators

#[inline(never)]
fn ends(s: &[u32]) -> u64 {
    match s { [] => 0, [x] => *x as u64, [a, .., b] => *a as u64 * 1000 + *b as u64 }
}

#[inline(never)]
fn mid(s: &[u32]) -> u64 { match s { [_, m @ .., _] => m.len() as u64 * 7 + ends(m), _ => 99 } }

pub fn t_slices() -> u64 {
    let a = [5u32, 6, 7, 8, 9];
    let mut h = mix(ends(&a), ends(&a[..1]));
    h = mix(h, ends(&a[id(2)..id(2)]));
    h = mix(h, mid(&a));
    h = mix(h, mid(&a[..2]));
    let [x, y, .., z] = a;
    h = mix(h, (x * 100 + y * 10 + z) as u64);
    let mut m = [[0u16; 3]; 4];
    for i in 0..4 { for j in 0..3 { m[i][j] = (i * 10 + j) as u16; } }
    h = mix(h, m[id(3)][id(2)] as u64);
    let (l, r) = m.split_at_mut(2);
    core::mem::swap(&mut l[0], &mut r[1]);
    h = mix(h, m[0][1] as u64 + m[3][0] as u64);
    let mut b = [3u8, 1, 4, 1, 5, 9, 2, 6];
    b.reverse();
    b.copy_within(1..4, 4);
    b[0..2].fill(0xaa);
    h = b.iter().fold(h, |h, x| mix(h, *x as u64));
    h = mix(h, a.get(id(7)).is_none() as u64 + a.iter().position(|x| *x == 8).unwrap_or(0) as u64);
    h = mix(h, (a.contains(&6) as u64) + 2 * a.iter().rev().any(|x| *x == 5) as u64);
    mix(h, a.binary_search(&8).unwrap_or(50) as u64)
}

pub fn t_iters() -> u64 {
    let v = [1u64, 2, 3, 4, 5, 6, 7, 8, 9, 10];
    let mut h = v.iter().map(|x| x * x).filter(|x| x % 3 == 1).sum::<u64>();
    h = mix(h, v.iter().zip(v.iter().skip(1)).map(|(a, b)| a * b).max().unwrap_or(0));
    for (i, c) in v.chunks(3).enumerate() { h = mix(h, i as u64 * c.iter().sum::<u64>()); }
    for w in v.windows(4).step_by(2) { h = mix(h, w[0] ^ w[3]); }
    h = mix(h, v.iter().rev().take_while(|x| **x > 4).count() as u64);
    h = mix(h, (0..20u32).step_by(7).chain(100..103).map(|x| x as u64).sum());
    let e: Vec<u64> = v.iter().copied().flat_map(|x| 0..x % 3).collect();
    h = mix(h, e.len() as u64 * 100 + e.iter().sum::<u64>());
    h = mix(h, v.iter().any(|x| *x == 7) as u64 + v.iter().all(|x| *x < 10) as u64);
    h = mix(h, v.chunks_exact(4).map(|c| c[3]).fold(0, |a, b| a * 10 + b));
    mix(h, v.iter().min_by_key(|x| (**x as i64 - 6).unsigned_abs()).copied().unwrap_or(0))
}

// ---------------------------------------------------------------- the heap

struct Tick<'a>(&'a core::cell::Cell<u64>, u64);
impl Drop for Tick<'_> {
    fn drop(&mut self) { self.0.set(mix(self.0.get(), self.1)); }
}

pub fn t_vec() -> u64 {
    let mut v = Vec::new();
    for i in 0..50u32 { v.push(i * 3); }
    let mut h = mix(v.len() as u64, v[id(49)] as u64);
    v.truncate(20);
    v.insert(3, 1000);
    h = mix(h, v.remove(0) as u64 + v.swap_remove(2) as u64);
    let d: Vec<u32> = v.drain(2..7).collect();
    h = d.iter().chain(v.iter()).fold(h, |h, x| mix(h, *x as u64));
    v.retain(|x| x % 2 == 0);
    v.extend_from_slice(&[1, 2, 3]);
    v.dedup();
    let w = v.clone();
    h = mix(h, v.iter().eq(w.iter()) as u64 + v.pop().unwrap_or(0) as u64);
    let t = v.split_off(3);
    h = mix(h, t.len() as u64 * 100 + v.len() as u64);
    v.shrink_to_fit();
    let z = std::vec![7u8; 33];
    h = mix(h, z.iter().map(|x| *x as u64).sum());
    let zst = std::vec![(); 5];
    mix(h, zst.len() as u64)
}

pub fn t_drops() -> u64 {
    let c = core::cell::Cell::new(5);
    {
        let _a = Tick(&c, 1);
        let mut v = std::vec![Tick(&c, 2), Tick(&c, 3), Tick(&c, 4), Tick(&c, 5)];
        let b = Box::new(Tick(&c, 6));
        v.truncate(3);
        drop(v.remove(0));
        core::mem::forget(Tick(&c, 7));
        let o = Some(Tick(&c, 8));
        if id(true) { drop(o); }
        let _ = Tick(&c, 9);
        for t in v.into_iter().take(1) { c.set(mix(c.get(), t.1 * 100)); }
        drop(b);
        let mut r = Tick(&c, 10);
        r = Tick(&c, 11);
        let old = core::mem::replace(&mut r, Tick(&c, 12));
        c.set(mix(c.get(), old.1));
    }
    c.get()
}

struct Node { v: u32, next: Option<Box<Node>> }

pub fn t_box() -> u64 {
    let mut head = None;
    for i in 0..9 { head = Some(Box::new(Node { v: i, next: head })); }
    let (mut prev, mut cur) = (None, head);
    while let Some(mut n) = cur {
        cur = n.next.take();
        n.next = prev;
        prev = Some(n);
    }
    let mut h = 7;
    let mut p = &prev;
    while let Some(n) = p { h = mix(h, n.v as u64); p = &n.next; }
    let b: Box<[u16]> = std::vec![1u16, 2, 3].into_boxed_slice();
    let s: Box<str> = "boxed".into();
    mix(h, b.iter().map(|x| *x as u64).sum::<u64>() + s.len() as u64)
}

pub fn t_rc() -> u64 {
    let a = Rc::new(core::cell::RefCell::new(std::vec![1u32]));
    let b = Rc::clone(&a);
    b.borrow_mut().push(2);
    let w = Rc::downgrade(&a);
    let mut h = mix(Rc::strong_count(&a) as u64, a.borrow().len() as u64);
    h = mix(h, a.try_borrow_mut().is_ok() as u64);
    drop(a);
    h = mix(h, w.upgrade().map_or(0, |x| x.borrow().iter().map(|x| *x as u64).sum()));
    drop(b);
    h = mix(h, w.upgrade().is_none() as u64);
    let s: Rc<str> = Rc::from("shared");
    mix(h, s.len() as u64 + s.as_bytes()[id(2)] as u64)
}

pub fn t_strings() -> u64 {
    let mut s = String::new();
    for w in &["alpha", "βeta", "gamma"] {
        if !s.is_empty() { s.push(','); }
        s.push_str(w);
    }
    s.insert(0, '€');
    let mut h = s.bytes().fold(9, |h, b| mix(h, b as u64));
    h = mix(h, s.chars().count() as u64 * 100 + s.len() as u64);
    h = s.split(|c| c == ',').fold(h, |h, p| mix(h, p.len() as u64));
    h = mix(h, s.find(|c| c == 'g').unwrap_or(0) as u64);
    let t = s.replace(|c| c == 'a', "AA");
    h = mix(h, t.len() as u64);
    h = mix(h, "  12x".trim().parse::<u32>().is_err() as u64 + "-731".parse::<i32>().map_or(0, |x| -x as u64));
    h = mix(h, core::str::from_utf8(&[0xf0, 0x9f, id(0x98)]).is_err() as u64);
    let o = "tail".to_owned() + &s[id(0)..3];
    h = mix(h, o.len() as u64);
    s.pop();
    s.truncate(4);
    mix(h, s.as_bytes().last().copied().unwrap_or(0) as u64)
}

pub fn t_sort() -> u64 {
    let mut x = id(12345u32);
    let mut v: Vec<u32> = (0..20).map(|_| { x = x.wrapping_mul(1103515245).wrapping_add(12345); x >> 20 }).collect();
    let mut u = v.clone();
    v.sort();
    let mut h = v.iter().fold(11, |h, x| mix(h, *x as u64));
    u.sort_unstable_by(|a, b| b.cmp(a));
    h = u.iter().fold(h, |h, x| mix(h, *x as u64));
    let mut p: Vec<(u8, u32)> = u.iter().map(|x| ((x % 5) as u8, *x)).collect();
    p.sort_by_key(|p| p.0);
    p.iter().fold(h, |h, x| mix(h, x.0 as u64 * 1_000_000 + x.1 as u64))
}

pub fn t_btree() -> u64 {
    let mut m = BTreeMap::new();
    for i in 0..60u32 { m.insert((i * 37) % 61, i); }
    for i in 0..20 { m.remove(&(i * 3)); }
    let mut h = m.iter().fold(13, |h, (k, v)| mix(h, (*k as u64) << 32 | *v as u64));
    h = m.range(10..30).fold(h, |h, (k, _)| mix(h, *k as u64));
    if let Some(v) = m.get_mut(&40) { *v += 1; }
    *m.entry(200).or_insert(5) += 2;
    h = mix(h, m.len() as u64 * 1000 + m.get(&200).copied().unwrap_or(0) as u64);
    m.into_iter().rev().take(5).fold(h, |h, (k, v)| mix(h, (k + v) as u64))
}

pub fn t_deque() -> u64 {
    let mut q = VecDeque::with_capacity(4);
    let mut h = 17;
    for i in 0..30u32 {
        q.push_back(i);
        if i % 3 == 0 { q.push_front(1000 + i); }
        if i % 4 == 1 { h = mix(h, q.pop_front().unwrap_or(0) as u64); }
    }
    h = q.iter().fold(h, |h, x| mix(h, *x as u64));
    q.make_contiguous().reverse();
    q.rotate_left(3);
    mix(h, q[id(5)] as u64 + q.len() as u64)
}

// ---------------------------------------------------------------- raw memory

pub fn t_mem() -> u64 {
    let (mut a, mut b) = (id([1u32, 2, 3]), id([4u32, 5, 6]));
    core::mem::swap(&mut a, &mut b);
    let t = core::mem::take(&mut a[1]);
    let r = core::mem::replace(&mut b[2], 50);
    let mut h = mix(t as u64 * 10 + r as u64, a.iter().chain(&b).map(|x| *x as u64).sum());
    let mut u: [MaybeUninit<u16>; 6] = [const { MaybeUninit::uninit() }; 6];
    for (i, x) in u.iter_mut().enumerate().take(4) { x.write(i as u16 * 11); }
    unsafe {
        let p = u.as_mut_ptr() as *mut u16;
        core::ptr::copy(p, p.add(2), 4);
        h = mix(h, *p.add(3) as u64 * 1000 + *p.add(5) as u64);
        let mut raw = [0u8; 16];
        let q = raw.as_mut_ptr();
        core::ptr::write_unaligned(q.add(3) as *mut u32, 0xa1b2_c3d4);
        h = mix(h, raw[id(4)] as u64 + core::ptr::read_unaligned(q.add(5) as *const u16) as u64);
        core::ptr::write_bytes(q.add(8), 0x5a, 4);
        h = mix(h, raw[11] as u64 + raw[12] as u64);
        h = mix(h, q.add(9).offset_from_unsigned(q) as u64);
    }
    let w = u32::from_be_bytes([1, 2, id(3), 4]).to_le_bytes();
    h = mix(h, w[0] as u64 * 256 + w[3] as u64);
    let bits: u64 = unsafe { core::mem::transmute([1u32, id(2)]) };
    mix(h, bits)
}

pub fn t_layout_alloc() -> u64 {
    use std::alloc::{alloc, alloc_zeroed, dealloc, realloc, Layout};
    let l = Layout::from_size_align(id(24), 8).unwrap();
    unsafe {
        let p = alloc(l) as *mut u64;
        p.write(5);
        p.add(2).write(7);
        let q = realloc(p as *mut u8, l, 48) as *mut u64;
        q.add(5).write(9);
        let h = mix(q.read(), q.add(2).read() + q.add(5).read());
        dealloc(q as *mut u8, Layout::from_size_align(48, 8).unwrap());
        let z = alloc_zeroed(l);
        let s = z.add(23).read() as u64 + (z as usize % 8) as u64;
        dealloc(z, l);
        mix(h, s)
    }
}

pub fn t_closures() -> u64 {
    let mut n = id(3u64);
    let mut add = |x: u64| { n += x; n };
    let a = add(4) * add(5);
    let v: Vec<u64> = (0..5).map(|x| x * n).collect();
    let own = move |i: usize| v[i] + a;
    #[inline(never)]
    fn twice(f: impl Fn(usize) -> u64) -> u64 { f(1) + f(3) }
    mix(twice(&own), own(2))
}

#[inline(never)]
fn fib(n: u32) -> u64 { if n < 2 { n as u64 } else { fib(n - 1) + fib(n - 2) } }

pub fn t_recursion() -> u64 { fib(id(15)) }

// ---------------------------------------------------------------- vtables, code pointers, statics

pub trait Animal {
    fn legs(&self) -> u64;
    fn noise(&mut self) -> u64 { self.legs() * 2 }
}
pub struct Cat(pub u32);
struct Bug { n: u64, d: Vec<u8> }
impl Animal for Cat {
    fn legs(&self) -> u64 { 4 + self.0 as u64 }
}
impl Animal for Bug {
    fn legs(&self) -> u64 { 6 + self.d.len() as u64 }
    fn noise(&mut self) -> u64 { self.n += 1; self.n }
}
impl Drop for Bug {
    fn drop(&mut self) { self.n = 0; }
}

pub fn t_dyn() -> u64 {
    let mut zoo: Vec<Box<dyn Animal>> = std::vec![Box::new(Cat(1)), Box::new(Bug { n: 9, d: std::vec![1, 2, 3] }), Box::new(Cat(2))];
    let mut h = 19;
    for a in zoo.iter_mut() { h = mix(h, a.legs() * 100 + a.noise()); }
    h = mix(h, core::mem::size_of_val(&*zoo[1]) as u64 + core::mem::align_of_val(&*zoo[0]) as u64);
    drop(zoo.remove(1));
    let c = Cat(7);
    let r: &dyn Animal = &c;
    mix(h, r.legs())
}

fn dbl(x: u64) -> u64 { x * 2 }

pub fn t_fnptr() -> u64 {
    let k = id(5u64);
    let fs: [fn(u64) -> u64; 3] = [dbl, |x| x + 7, u64::swap_bytes];
    let mut h = fs.iter().fold(23, |h, f| mix(h, f(21)));
    let ds: [&dyn Fn(u64) -> u64; 2] = [&dbl, &|x| x * k];
    h = ds.iter().fold(h, |h, f| mix(h, f(3)));
    let mut b: Box<dyn FnMut(u64) -> u64> = { let mut t = 0; Box::new(move |x| { t += x; t * k }) };
    h = mix(h, b(1) + b(2));
    mix(h, [1u64, 2].map(dbl)[1])
}

static TAB: [u16; 5] = [1, 10, 100, 1000, 10000];
static NAMES: [&str; 3] = ["one", "three", "eleven"];
static COUNT: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(3);

pub fn t_statics() -> u64 {
    use core::sync::atomic::Ordering::*;
    let mut h = mix(TAB[id(3)] as u64, NAMES[id(2)].len() as u64 + NAMES[id(0)].as_bytes()[1] as u64);
    COUNT.store(3, Relaxed);
    h = mix(h, COUNT.swap(8, AcqRel) as u64);
    h = mix(h, COUNT.compare_exchange(8, 9, SeqCst, Relaxed).is_ok() as u64);
    h = mix(h, COUNT.compare_exchange(8, 10, SeqCst, Relaxed).unwrap_or_else(|x| x + 100) as u64);
    mix(h, COUNT.fetch_sub(1, SeqCst) as u64 * 10 + COUNT.load(Acquire) as u64)
}

/// Slices of bytes and of wider integers, equal, different at each end, and one a prefix of the other. The sign of
/// `compare_bytes` alone reaches the digest.
pub fn t_compare() -> u64 {
    let xs: [&[u8]; 6] = [&[], &[1, 2, 3], &[1, 2, 200], &[200, 2, 3], &[1, 2], &[1, 2, 3]];
    let mut h = 41;
    for a in id(&xs) {
        for b in id(&xs) { h = mix(h, (a == b) as u64 + 2 * (a < b) as u64 + 4 * (a.cmp(b) as i8 as u8 as u64)); }
    }
    let ys: [&[u32]; 3] = [&[1, 2], &[1, 3], &[1]];
    for a in id(&ys) { for b in id(&ys) { h = mix(h, (a == b) as u64); } }
    h = mix(h, id("alphabeta").find(id("eta")).unwrap_or(99) as u64);
    mix(h, ("abc" == id("abc")) as u64 + 2 * ("abd" > id("abc")) as u64)
}

pub fn t_format() -> u64 {
    let s = 12345u32.to_string() + &(-7i64).to_string();
    let t = std::format!("{:>6}|{:<4}|{:#x}|{:08b}|{}|{:?}", id(42), "ab", 255, 5, 'c', Some(Dir::E));
    s.bytes().chain(t.bytes()).fold(29, |h, b| mix(h, b as u64))
}

/// An integer read from the bytes of a pointer: its address (`EEnv::num`).
pub fn p_int_of_ptr() -> u64 {
    let x = id(7u64);
    let p = id(&x as *const u64);
    let a = unsafe { *(core::ptr::addr_of!(p) as *const usize) };
    (a == p.addr()) as u64
}

/// The two halves of two pointers, read as one.
pub fn p_half_ptrs() -> u64 {
    let (x, y) = (id([1u64, 2]), id(3u64));
    let ps = id([x.as_ptr(), &y as *const u64]);
    let q = unsafe { core::ptr::read_unaligned((core::ptr::addr_of!(ps) as *const u8).add(id(4)) as *const *const u64) };
    (q.addr() == (ps[0].addr() >> 32 | ps[1].addr() << 32)) as u64
}
