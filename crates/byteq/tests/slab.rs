//! `avl::slab` run against `BTreeMap`: random inserts, removals, swaps, splits and joins of two trees in one slab.
use byteq::avl::slab::{Root, Slab};
use std::collections::BTreeMap;
use vstd::prelude::{Ghost, Tracked};

macro_rules! b {
    () => {
        Tracked::assume_new()
    };
}

fn drain(s: &mut Slab<Vec<u8>>, mut t: Root<Vec<u8>>) -> Vec<(u64, Vec<u8>)> {
    let mut out = Vec::new();
    while !t.is_empty(Ghost::assume_new()) {
        let (t2, k, v) = s.pop_min_b(t, b!());
        out.push((k, v));
        t = t2;
    }
    out
}

#[test]
fn against_btreemap() {
    const CAP: u32 = 64;
    let mut s: Slab<Vec<u8>> = Slab::new(CAP, b!());
    let mut t = [Root::empty(), Root::empty()];
    let mut m: [BTreeMap<u64, Vec<u8>>; 2] = [BTreeMap::new(), BTreeMap::new()];
    let mut x: u64 = 0x9E37_79B9_7F4A_7C15;
    for step in 0..60_000u64 {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        let i = (x >> 60) as usize & 1;
        let k = (x >> 8) % 97;
        let full = m[0].len() + m[1].len() == CAP as usize;
        match (x >> 32) % 7 {
            0 | 1 if !m[i].contains_key(&k) && !full => {
                let v = step.to_be_bytes().to_vec();
                t[i] = s.insert_b(t[i].take(), k, v.clone(), b!());
                m[i].insert(k, v);
            }
            2 => {
                let (a, mut c) = s.split_b(t[i].take(), k, b!());
                let mut got = None;
                if s.first_b(&c, b!()).map(|p| p.0) == Some(k) {
                    let (r, _, v) = s.pop_min_b(c, b!());
                    (c, got) = (r, Some(v));
                }
                t[i] = s.join2_b(a, c, b!());
                assert_eq!(got, m[i].remove(&k));
            }
            3 => {
                let (a, c) = s.split_b(t[i].take(), k, b!());
                assert_eq!(s.first_b(&c, b!()).map(|p| (p.0, p.1.clone())), m[i].range(k..).next().map(|p| (*p.0, p.1.clone())));
                t[i] = s.join2_b(a, c, b!());
            }
            4 => {
                assert_eq!(s.ge_b(&t[i], k, b!()), m[i].range(k..).next().map(|p| *p.0));
                if let Some(old) = m[i].get_mut(&k) {
                    let mut v = step.to_be_bytes().to_vec();
                    let new = v.clone();
                    s.swap_b(&mut t[i], k, &mut v, Ghost::assume_new(), b!());
                    assert_eq!(v, core::mem::replace(old, new));
                }
            }
            5 if step % 8 == 0 && !m[i].is_empty() => {
                let k = s.root_key(&t[i]);
                let (r, k2, v) = s.pop_root_b(t[i].take(), b!());
                t[i] = r;
                assert_eq!((k, Some(v)), (k2, m[i].remove(&k)));
            }
            _ => {
                let got = s.get_le_b(&t[i], k, b!()).map(|p| (p.0, p.1.clone()));
                assert_eq!(got, m[i].range(..=k).next_back().map(|p| (*p.0, p.1.clone())));
                assert_eq!(s.contains_b(&t[i], k, b!()), m[i].contains_key(&k));
            }
        }
    }
    for i in 0..2 {
        let got = drain(&mut s, t[i].take());
        assert_eq!(got, m[i].iter().map(|p| (*p.0, p.1.clone())).collect::<Vec<_>>());
    }
    // Every cell came back: the slab fills to its capacity again.
    let mut u = Root::empty();
    for k in 0..CAP as u64 {
        u = s.insert_b(u, k, vec![], b!());
    }
    s.free_b(u, b!());
}
