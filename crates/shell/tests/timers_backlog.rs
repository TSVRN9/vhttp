//! `TimerIndex` and `IdRing` against a plain model (sanity only, rule 10). The budget is erased in plain Rust.
use shell::backlog::IdRing;
use shell::timers::TimerIndex;
use std::collections::{BTreeSet, VecDeque};
use vstd::prelude::*;

#[test]
fn timers_match_a_model() {
    let cap = 102usize;
    let mut t = TimerIndex::new(cap, vstd::prelude::Tracked::assume_new());
    let mut model: Vec<Option<u64>> = vec![None; cap];
    let mut x = 12345u64;
    for _ in 0..20000 {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let s = ((x >> 33) % cap as u64) as u32;
        let d = (x >> 20) % 50;
        if (x >> 60) % 3 == 0 {
            t.remove(s, Tracked::assume_new());
            model[s as usize] = None;
        } else {
            t.set(s, d, Tracked::assume_new());
            model[s as usize] = Some(d);
        }
        let want = model.iter().enumerate().filter_map(|(i, d)| d.map(|d| (d, i as u32))).min();
        assert_eq!(t.earliest(), want);
    }
}

#[test]
fn ring_is_fifo_without_repeats() {
    let mut r = IdRing::new(8, vstd::prelude::Tracked::assume_new());
    let mut model: VecDeque<u32> = VecDeque::new();
    let mut inq = BTreeSet::new();
    let mut x = 7u64;
    for _ in 0..5000 {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        if (x >> 40) % 2 == 0 {
            let s = ((x >> 20) % 8) as u32;
            r.push(s, Tracked::assume_new());
            if inq.insert(s) {
                model.push_back(s);
            }
        } else {
            let got = r.pop(Tracked::assume_new());
            let want = model.pop_front();
            if let Some(w) = want {
                inq.remove(&w);
            }
            assert_eq!(got, want);
        }
        assert_eq!(r.is_empty(), model.is_empty());
    }
}
