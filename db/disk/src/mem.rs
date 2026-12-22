//! A device in memory: a verified `Disk`, so the contract can be met. It loses everything with the process.
#[allow(unused_imports)]
use crate::disk::*;
use vstd::prelude::*;

verus! {

pub struct MemDisk {
    blocks: Vec<Vec<u8>>,
    #[allow(dead_code)]
    media: Ghost<Media>,
    #[allow(dead_code)]
    trace: Ghost<Seq<Media>>,
}

impl MemDisk {
    #[verifier::type_invariant]
    spec fn ok(&self) -> bool {
        &&& self.media@.cur.len() == self.blocks@.len()
        &&& self.blocks@.len() <= u64::MAX
        &&& forall|b: int| 0 <= b < self.blocks@.len() ==> (#[trigger] self.blocks@[b])@ == self.media@.cur[b]
    }

    /// `n` blocks of zeros.
    pub fn new(n: usize) -> (r: MemDisk)
        ensures
            r@.ready(),
            r@.blocks() == n,
            !r@.faulty,
    {
        let mut blocks: Vec<Vec<u8>> = Vec::new();
        while blocks.len() < n
            invariant
                blocks@.len() <= n,
                forall|b: int| 0 <= b < blocks@.len() ==> (#[trigger] blocks@[b])@.len() == BLOCK,
            decreases n - blocks@.len(),
        {
            let z = vec![0u8; BLOCK];
            blocks.push(z);
        }
        let ghost cur = Seq::new(blocks@.len(), |b: int| blocks@[b]@);
        let ghost m = Media { cur, may: Seq::empty(), loose: Seq::new(cur.len(), |b: int| false) }.flushed();
        MemDisk { blocks, media: Ghost(m), trace: Ghost(Seq::empty()) }
    }
}

impl Disk for MemDisk {
    closed spec fn view(&self) -> DiskState {
        DiskState { media: self.media@, dead: false, faulty: false, trace: self.trace@ }
    }

    fn blocks(&self) -> (n: u64) {
        proof {
            use_type_invariant(self);
        }
        self.blocks.len() as u64
    }

    fn read(&self, b: u64) -> (r: Result<Vec<u8>, IoError>) {
        proof {
            use_type_invariant(self);
        }
        let _n = self.blocks.len();
        assert(b < _n);
        let r = self.blocks[b as usize].clone();
        assert(r@ =~= self.media@.cur[b as int]);
        assert(near_at(r@, r@, 0));
        proof {
            lemma_cur_image(self.media@);
            assert(self.media@.shows(b as int, r@));
        }
        Ok(r)
    }

    fn write(&mut self, b: u64, data: &[u8]) -> (r: Result<(), IoError>) {
        let mut t = MemDisk {
            blocks: Vec::new(),
            media: Ghost(Media { cur: Seq::empty(), may: Seq::empty(), loose: Seq::empty() }),
            trace: Ghost(Seq::empty()),
        };
        core::mem::swap(self, &mut t);
        proof {
            use_type_invariant(&t);
        }
        let mut v: Vec<u8> = Vec::with_capacity(BLOCK);
        v.extend_from_slice(data);
        assert(v@ =~= data@);
        let ghost m = t.media@.write(b as int, data@);
        let mut blocks = t.blocks;
        let _n = blocks.len();
        assert(b < _n);
        blocks.set(b as usize, v);
        *self = MemDisk { blocks, media: Ghost(m), trace: Ghost(t.trace@.push(m)) };
        Ok(())
    }

    fn flush(&mut self) -> (r: Result<(), IoError>) {
        let mut t = MemDisk {
            blocks: Vec::new(),
            media: Ghost(Media { cur: Seq::empty(), may: Seq::empty(), loose: Seq::empty() }),
            trace: Ghost(Seq::empty()),
        };
        core::mem::swap(self, &mut t);
        proof {
            use_type_invariant(&t);
        }
        let ghost m = t.media@.flushed();
        let blocks = t.blocks;
        *self = MemDisk { blocks, media: Ghost(m), trace: Ghost(t.trace@.push(m)) };
        Ok(())
    }
}

} // verus!
