//! A stand-in for the shell's `Server::turn`: mints once, outside any cycle, and pays one tick.
use byteq::budget::{mint, tick};
use vstd::prelude::*;

verus! {

pub struct Server<'a> { pub n: &'a u64 }

impl<'a> Server<'a> {
    #[inline(never)]
    pub fn turn(&mut self) {
        let Tracked(mut bud) = mint(Ghost(5));
        tick(Tracked(&mut bud), 1);
    }
}

} // verus!
