//! The input-cost gate's fixture library.
/// Stands in for Verus's `verus!`. The gate does not read it: a budget is exempt only in a crate scripts/rlimit-gate.sh
/// verifies (the fixture's stand-in names fx_lib), so a shell-local `macro_rules! verus` gains nothing (demo).
macro_rules! verus {
    ($($t:tt)*) => { $($t)* };
}

pub mod budget;
pub mod budgeted;

use std::marker::PhantomData;

/// The fixture's ghost-parameter wrapper (Verus's `Tracked`).
pub struct Tracked<T>(PhantomData<T>, T);

impl<T> Tracked<T> {
    pub fn new(t: T) -> Tracked<T> {
        Tracked(PhantomData, t)
    }
}

/// A buffer that never grows past its capacity: `push` is the fixture's listed GROW wrapper.
pub struct CapVec<T> {
    v: Vec<T>,
}

impl<T> CapVec<T> {
    pub fn with_capacity(n: usize) -> CapVec<T> {
        CapVec { v: Vec::with_capacity(n) }
    }

    pub fn push(&mut self, x: T) {
        if self.v.len() < self.v.capacity() {
            self.v.push(x);
        }
    }
}

/// Another buffer with a `push` of the same name.
pub struct Other {
    pub v: Vec<u8>,
}

/// A recursive type: dropping or cloning it walks the whole chain.
#[derive(Clone)]
pub struct Node {
    pub next: Option<Box<Node>>,
    pub val: u8,
}

/// A value with a ghost-like field: PhantomData owns nothing.
pub struct Marked {
    pub v: Vec<u8>,
    pub g: PhantomData<Node>,
}

pub struct Item {
    pub v: Vec<u8>,
}

impl Clone for Item {
    fn clone(&self) -> Item {
        Item { v: self.v.clone() }
    }
}

pub fn add_one<T: Copy>(v: &mut Vec<T>, x: T) {
    v.push(x);
}

pub fn push_one(v: &mut Vec<u8>) {
    v.push(1);
}
