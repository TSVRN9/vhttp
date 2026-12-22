//! Executable key intervals, and the set of keys a transaction has observed.
use crate::batch::*;
use crate::key::*;
use dbspec::bytes::*;
use vstd::prelude::*;

verus! {

/// `[lo, hi)`, unbounded above when `hi` is `None`. A `hi` at or below `lo` makes it empty.
pub struct KeyRange {
    pub lo: Vec<u8>,
    pub hi: Option<Vec<u8>>,
}

impl KeyRange {
    pub open spec fn has(&self, k: Bytes) -> bool {
        in_range(k, self.lo@, val_view(self.hi))
    }
}

pub fn copy_opt(a: &Option<Vec<u8>>) -> (r: Option<Vec<u8>>)
    ensures
        val_view(r) == val_view(*a),
{
    match a {
        Some(v) => Some(copy(v)),
        None => None,
    }
}

impl KeyRange {
    /// The interval holding `k` alone.
    pub fn point(k: &[u8]) -> (r: KeyRange)
        ensures
            forall|x: Bytes| #[trigger] r.has(x) <==> x == k@,
    {
        let r = KeyRange { lo: copy(k), hi: Some(succ_of(k)) };
        proof {
            broadcast use group_key;

            assert forall|x: Bytes| #[trigger] r.has(x) <==> x == k@ by {
                lemma_succ(x, k@);
            }
        }
        r
    }

    /// Whether `k` lies below the upper end.
    pub fn below(&self, k: &[u8]) -> (b: bool)
        ensures
            b == (val_view(self.hi) matches Some(h) ==> lex_lt(k@, h)),
    {
        match &self.hi {
            Some(h) => matches!(cmp(k, h), Ord3::Less),
            None => true,
        }
    }
}

/// The observed keys, as intervals; a scan that continues where the last one stopped extends it.
pub struct ReadSet {
    pub spans: Vec<KeyRange>,
}

impl ReadSet {
    pub open spec fn has(&self, k: Bytes) -> bool {
        exists|i: int| 0 <= i < self.spans@.len() && #[trigger] self.spans@[i].has(k)
    }

    pub open spec fn view(&self) -> ISet<Bytes> {
        ISet::new(|k: Bytes| self.has(k))
    }

    pub fn new() -> (r: ReadSet)
        ensures
            r.view() == ISet::<Bytes>::empty(),
    {
        let r = ReadSet { spans: Vec::new() };
        proof {
            assert(r.view() =~= ISet::<Bytes>::empty());
        }
        r
    }

    /// Adds `[lo, hi)`; it may add more, never lose any.
    pub fn add(&mut self, r: KeyRange)
        ensures
            forall|k: Bytes| #[trigger] final(self).view().contains(k) <==> old(self).view().contains(k) || r.has(k),
    {
        let ghost s0 = self.spans@;
        let n = self.spans.len();
        if n > 0 {
            let joins = match &self.spans[n - 1].hi {
                Some(h) => matches!(cmp(h, &r.lo), Ord3::Same) && matches!(cmp(&self.spans[n - 1].lo, h), Ord3::Less)
                    && match &r.hi {
                    Some(e) => matches!(cmp(h, e), Ord3::Less),
                    None => true,
                },
                None => false,
            };
            if joins {
                let last = self.spans.pop().unwrap();
                let ghost rv = r;
                let ghost lv = last;
                let j = KeyRange { lo: last.lo, hi: r.hi };
                self.spans.push(j);
                proof {
                    broadcast use group_key;

                    assert forall|k: Bytes| #[trigger] j.has(k) <==> lv.has(k) || rv.has(k) by {
                        lemma_lex_total(k, rv.lo@);
                    }
                    let s1 = self.spans@;
                    assert forall|k: Bytes| #[trigger] self.view().contains(k) <==> old(self).view().contains(k) || rv.has(k) by {
                        if self.has(k) {
                            let i = choose|i: int| 0 <= i < s1.len() && #[trigger] s1[i].has(k);
                            if i < n - 1 {
                                assert(s0[i].has(k));
                            } else {
                                assert(s0[n - 1].has(k) || rv.has(k));
                            }
                        }
                        if old(self).has(k) {
                            let i = choose|i: int| 0 <= i < s0.len() && #[trigger] s0[i].has(k);
                            assert(s1[i].has(k));
                        }
                        if rv.has(k) {
                            assert(s1[n - 1].has(k));
                        }
                    }
                }
                return;
            }
        }
        let ghost rv = r;
        self.spans.push(r);
        proof {
            let s1 = self.spans@;
            assert forall|k: Bytes| #[trigger] self.view().contains(k) <==> old(self).view().contains(k) || rv.has(k) by {
                if self.has(k) {
                    let i = choose|i: int| 0 <= i < s1.len() && #[trigger] s1[i].has(k);
                    if i < n {
                        assert(s0[i].has(k));
                    }
                }
                if old(self).has(k) {
                    let i = choose|i: int| 0 <= i < s0.len() && #[trigger] s0[i].has(k);
                    assert(s1[i].has(k));
                }
                if rv.has(k) {
                    assert(s1[n as int].has(k));
                }
            }
        }
    }
}

} // verus!
