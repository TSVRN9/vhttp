//! `Pile`: a list that can grow with the data. Each entry needs a place in memory (`meter::Room`), and only a `Meter` gives out
//! places and counts them, so a list that nobody declared does not verify. A place is linear: it is in one list, or in the hand of
//! the code that was given it, or lost, and then it stays counted. So `Work::peak` is not understated, whatever the code does.
//!
//! A `Vec` of rows would escape this. `tests/memory.rs` finds each one in the sources; those left are listed there with the reason.
use crate::meter::*;
use vstd::prelude::*;

verus! {

pub struct Pile<T> {
    v: Vec<T>,
    #[allow(dead_code)]
    room: Tracked<Room>,
}

/// The list of no rows, which holds nothing.
pub fn nothing<T>() -> (r: Vec<T>)
    ensures
        r@ == Seq::<T>::empty(),
{
    Vec::new()
}

impl<T> View for Pile<T> {
    type V = Seq<T>;

    closed spec fn view(&self) -> Seq<T> {
        self.v@
    }
}

impl<T> Pile<T> {
    /// It has a place for each entry.
    #[verifier::type_invariant]
    spec fn has_room(&self) -> bool {
        self.room@.n() == self.v@.len()
    }

    pub fn new() -> (r: Self)
        ensures
            r@ == Seq::<T>::empty(),
    {
        let r = Pile { v: Vec::new(), room: Tracked(Room::none()) };
        assert(r@ =~= Seq::empty());
        r
    }

    pub fn len(&self) -> (n: usize)
        ensures
            n == self@.len(),
    {
        self.v.len()
    }

    pub fn at(&self, i: usize) -> (x: &T)
        requires
            i < self@.len(),
        ensures
            *x == self@[i as int],
    {
        &self.v[i]
    }

    /// The entries, to be read.
    pub fn all(&self) -> (v: &Vec<T>)
        ensures
            v@ == self@,
    {
        &self.v
    }

    /// Adds `x`, which takes a place.
    pub fn push(&mut self, x: T, Tracked(r): Tracked<&mut Room>)
        requires
            old(r).n() > 0,
        ensures
            final(self)@ == old(self)@.push(x),
            final(r).n() == old(r).n() - 1,
    {
        // a call on a field could unwind with the invariant broken, so the list is taken out for it
        let mut t = Pile::new();
        core::mem::swap(self, &mut t);
        proof {
            use_type_invariant(&t);
        }
        let Pile { v: mut w, room: Tracked(q) } = t;
        proof {
            q.join(r.split(1));
        }
        w.push(x);
        *self = Pile { v: w, room: Tracked(q) };
    }

    /// Puts `x` in the place of the `i`-th entry.
    pub fn set(&mut self, i: usize, x: T)
        requires
            i < old(self)@.len(),
        ensures
            final(self)@ == old(self)@.update(i as int, x),
    {
        let mut t = Pile::new();
        core::mem::swap(self, &mut t);
        proof {
            use_type_invariant(&t);
        }
        let Pile { v: mut w, room: Tracked(q) } = t;
        w.set(i, x);
        *self = Pile { v: w, room: Tracked(q) };
    }

    /// Takes the last entry off, and its place.
    pub fn pop(&mut self, Tracked(r): Tracked<&mut Room>) -> (x: Option<T>)
        ensures
            old(self)@.len() == 0 ==> x is None && final(self)@ == old(self)@ && final(r).n() == old(r).n(),
            old(self)@.len() > 0 ==> x == Some(old(self)@.last()) && final(self)@ == old(self)@.drop_last() && final(r).n() == old(r).n() + 1,
    {
        let mut t = Pile::new();
        core::mem::swap(self, &mut t);
        proof {
            use_type_invariant(&t);
        }
        let Pile { v: mut w, room: Tracked(q) } = t;
        proof {
            if w@.len() > 0 {
                r.join(q.split(1));
            }
        }
        let x = w.pop();
        *self = Pile { v: w, room: Tracked(q) };
        x
    }

    /// Moves all of `o` to the end of this.
    pub fn append(&mut self, o: Pile<T>)
        ensures
            final(self)@ == old(self)@ + o@,
    {
        let mut t = Pile::new();
        core::mem::swap(self, &mut t);
        proof {
            use_type_invariant(&t);
            use_type_invariant(&o);
        }
        let Pile { v: mut v, room: Tracked(p) } = t;
        let Pile { v: mut w, room: Tracked(q) } = o;
        proof {
            p.join(q);
        }
        v.append(&mut w);
        *self = Pile { v, room: Tracked(p) };
    }

    /// Drops the entries before the `lo`-th and all but `n` after, and gives back their places.
    pub fn cut(self, lo: usize, n: usize, Tracked(r): Tracked<&mut Room>) -> (p: Pile<T>)
        requires
            lo <= self@.len(),
            n <= self@.len() - lo,
        ensures
            p@ == self@.subrange(lo as int, lo + n),
            final(r).n() == old(r).n() + self@.len() - n,
    {
        proof {
            use_type_invariant(&self);
        }
        let Pile { v: mut w, room: Tracked(q) } = self;
        let mut t = w.split_off(lo);
        t.truncate(n);
        assert(t@ =~= self@.subrange(lo as int, lo + n));
        proof {
            let k = q.n();
            r.join(q.split((k - n) as nat));
        }
        Pile { v: t, room: Tracked(q) }
    }

    /// Drops the entries and gives back their places.
    pub fn free(self) -> (r: Tracked<Room>)
        ensures
            r@.n() == self@.len(),
    {
        proof {
            use_type_invariant(&self);
        }
        self.room
    }

    /// The entries as a plain list, for whoever called the statement. Their places are not given back, so they stay counted.
    pub fn hand_over(self) -> (v: Vec<T>)
        ensures
            v@ == self@,
    {
        self.v
    }
}

} // verus!
