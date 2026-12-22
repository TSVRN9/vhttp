//! vstd's contracts, on the bodies of `core` and `alloc`: each `c_*` calls functions that the server's verified code calls
//! (`scripts/x86-mir.sh` lists them) and asserts what the `ensures` of vstd's `assume_specification` says, element by element
//! against arrays. The assertions run natively and in `ctmir::sem_eff`. It tests the contracts on these inputs; it proves none.
use crate::good::{id, mix};
use core::mem::MaybeUninit;
use std::boxed::Box;
use std::vec::Vec;

const EDGE: [u64; 9] = [0, 1, 2, 255, 0x7fff_ffff, 0x8000_0000, 0x7fff_ffff_ffff_ffff, u64::MAX - 1, u64::MAX];

pub fn c_ints() -> u64 {
    let mut h = 1;
    for i in 0..9 {
        for j in 0..9 {
            let (x, y) = (EDGE[i], EDGE[j]);
            let (a, b, m) = (x as u128, y as u128, u64::MAX as u128);
            assert!(id(x).wrapping_add(id(y)) as u128 == (a + b) % (m + 1));
            assert!(id(x).wrapping_sub(id(y)) as u128 == (a + (m + 1) - b) % (m + 1));
            assert!(id(x).saturating_add(id(y)) as u128 == if a + b > m { m } else { a + b });
            assert!(id(x).saturating_sub(id(y)) as u128 == if a < b { 0 } else { a - b });
            assert!(id(x).saturating_mul(id(y)) as u128 == if a * b > m { m } else { a * b });
            let (p, q) = (x as u32, y as u32);
            assert!(id(p).wrapping_add(id(q)) as u64 == (p as u64 + q as u64) % 0x1_0000_0000);
            h = mix(h, x.wrapping_add(y) ^ p as u64);
        }
    }
    h
}

/// `v` is the first `n` elements of `a`.
fn same<const N: usize>(v: &Vec<u64>, a: &[u64; N], n: usize) {
    assert!(v.len() == n);
    let mut i = 0;
    while i < n { assert!(v[i] == a[i]); i += 1; }
    let s = v.as_slice();
    assert!(s.len() == n);
    i = 0;
    while i < n { assert!(s[i] == a[i]); i += 1; }
}

fn upto(n: usize) -> Vec<u64> {
    let mut v = Vec::new();
    let mut i = 0;
    while i < n { v.push(i as u64 + 10); i += 1; }
    v
}

pub fn c_vec_edit() -> u64 {
    let mut h = 2;
    for n in 0..6usize {
        let a: [u64; 6] = [10, 11, 12, 13, 14, 15];
        same(&upto(n), &a, n);
        let mut v = upto(n);
        let last = v.pop();
        if n == 0 { assert!(last.is_none()); same(&v, &a, 0); } else { assert!(last.is_some() && last.unwrap() == a[n - 1]); same(&v, &a, n - 1); }
        for k in 0..8 {
            let mut v = upto(n);
            v.truncate(k);
            same(&v, &a, if k < n { k } else { n });
        }
        for k in 0..=n {
            let mut v = upto(n);
            v.insert(k, 99);
            let mut b = [0; 7];
            for i in 0..=n { b[i] = if i < k { a[i] } else if i == k { 99 } else { a[i - 1] }; }
            same(&v, &b, n + 1);
            assert!(v.remove(k) == 99);
            same(&v, &a, n);
            if k < n {
                let x = v.remove(k);
                assert!(x == a[k]);
                let mut b = [0; 6];
                for i in 0..n - 1 { b[i] = if i < k { a[i] } else { a[i + 1] }; }
                same(&v, &b, n - 1);
                h = mix(h, x);
            }
        }
        for k in 0..4 {
            let (mut v, mut w) = (upto(n), upto(k));
            let mut b = [0; 10];
            for i in 0..n + k { b[i] = if i < n { a[i] } else { a[i - n] }; }
            v.extend_from_slice(w.as_slice());
            same(&v, &b, n + k);
            same(&w, &a, k);
            v.truncate(n);
            v.append(&mut w);
            same(&v, &b, n + k);
            same(&w, &a, 0);
        }
    }
    h
}

pub fn c_vec_make() -> u64 {
    let mut h = 3;
    for n in 0..5usize {
        let v = std::vec![id(7u64); id(n)];
        same(&v, &[7; 5], n);
        let z = std::vec![id(0u64); id(n)];
        same(&z, &[0; 5], n);
        // elements that own memory, and ones whose clone is not a copy of bytes
        let w = std::vec![upto(2); id(n)];
        assert!(w.len() == n);
        for i in 0..n { same(&w[i], &[10, 11], 2); }
        let o: Vec<Option<Box<u64>>> = std::vec![None; id(n)];
        assert!(o.len() == n);
        for i in 0..n { assert!(o[i].is_none()); }
        let c = Vec::<u64>::with_capacity(id(n));
        same(&c, &[], 0);
        let t = upto(n).as_slice().to_vec();
        same(&t, &[10, 11, 12, 13, 14], n);
        let l = w.clone();
        assert!(l.len() == w.len());
        for i in 0..n { same(&l[i], &[10, 11], 2); same(&w[i], &[10, 11], 2); }
        h = mix(h, t.len() as u64);
    }
    let v: Vec<u64> = std::vec![id(3), id(1), id(4)];
    same(&v, &[3, 1, 4], 3);
    let mut u: Box<MaybeUninit<u64>> = Box::new_uninit();
    u.write(5);
    // SAFETY: written just above
    assert!(*unsafe { u.assume_init() } == 5);
    assert!(*Box::new(id(6u64)) == 6);
    h
}

pub fn c_vec_refs() -> u64 {
    let mut v = upto(4);
    v[2] = 50;
    same(&v, &[10, 11, 50, 13], 4);
    *(&mut v[0]) += 1;
    same(&v, &[11, 11, 50, 13], 4);
    v.as_mut_slice()[3] = 51;
    same(&v, &[11, 11, 50, 51], 4);
    let s: &[u64] = &v;
    assert!(s.len() == 4 && s[1] == 11);
    let mut it = upto(3).into_iter();
    for i in 0..3 { let x = it.next(); assert!(x.is_some() && x.unwrap() == i + 10); }
    assert!(it.next().is_none());
    for k in 0..=4 {
        let mut b: [u64; 4] = [1, 2, 3, 4];
        let (l, r) = b.split_at_mut(id(k));
        assert!(l.len() == k && r.len() == 4 - k);
        for i in 0..4 { assert!(if i < k { l[i] } else { r[i - k] } == i as u64 + 1); }
        if k > 0 { l[k - 1] = 70; }
        if k < 4 { r[0] = 80; }
        for i in 0..4 { assert!(b[i] == if i + 1 == k { 70 } else if i == k { 80 } else { i as u64 + 1 }); }
    }
    let (mut d, e): ([u64; 3], [u64; 3]) = ([1, 2, 3], [4, 5, 6]);
    d.copy_from_slice(e.as_slice());
    assert!(d[0] == 4 && d[1] == 5 && d[2] == 6 && e.as_slice().len() == 3 && e.as_slice()[2] == 6);
    let f = id([4u64, 5, 6]);
    assert!(f == e && f != [4, 5, 7]);
    v[0]
}

pub fn c_option() -> u64 {
    let mut h = 5;
    let all = [None, Some(0usize), Some(1), Some(usize::MAX)];
    for i in 0..4 {
        let x = all[i];
        let mut a = id(x);
        assert!(a.is_some() != a.is_none());
        match x { Some(y) => assert!(a.is_some() && a.unwrap() == y && *a.as_ref().unwrap() == y), None => assert!(a.is_none() && a.as_ref().is_none()) }
        for j in 0..4 {
            let y = all[j];
            let same = match (x, y) { (Some(p), Some(q)) => p == q, (None, None) => true, _ => false };
            assert!((a == y) == same);
        }
        let t = a.take();
        assert!(a.is_none() && t == x);
        h = mix(h, t.is_some() as u64);
    }
    let mut a = Some(upto(2));
    let t = a.take();
    assert!(a.is_none());
    same(&t.unwrap(), &[10, 11], 2);
    let (r, e): (Result<u64, u8>, Result<u64, u8>) = (id(Ok(3)), id(Err(4)));
    assert!(r.is_ok() && !r.is_err() && e.is_err() && !e.is_ok());
    h
}

pub fn c_swap() -> u64 {
    let (mut a, mut b) = (id(1u64), id(2u64));
    core::mem::swap(&mut a, &mut b);
    assert!(a == 2 && b == 1);
    let (mut a, mut b) = (upto(1), upto(3));
    core::mem::swap(&mut a, &mut b);
    same(&a, &[10, 11, 12], 3);
    same(&b, &[10], 1);
    let (mut a, mut b): ((u64, [u8; 33]), (u64, [u8; 33])) = ((1, [1; 33]), (2, [2; 33]));
    core::mem::swap(&mut a, &mut b);
    for i in 0..33 { assert!(a.1[i] == 2 && b.1[i] == 1); }
    assert!(a.0 == 2 && b.0 == 1);
    let mut p: Option<Box<u64>> = Some(Box::new(9));
    let mut q = None;
    core::mem::swap(&mut p, &mut q);
    assert!(p.is_none());
    *q.unwrap()
}
