//! A disk in memory: a verified `Disk`, so the premise can be met. It loses everything with the process.
use dbspec::disk::*;
use vstd::prelude::*;

verus! {

pub struct MemDisk {
    blocks: Vec<Vec<u8>>,
    #[allow(dead_code)]
    trace: Ghost<Seq<DiskState>>,
}

impl MemDisk {
    #[verifier::type_invariant]
    spec fn ok(&self) -> bool {
        &&& self.trace@.len() > 0
        &&& self.trace@.last().blocks.len() == self.blocks@.len()
        &&& self.blocks@.len() <= u64::MAX
        &&& forall|b: int| 0 <= b < self.blocks@.len() ==> (#[trigger] self.blocks@[b])@ == self.trace@.last().blocks[b]
        &&& disk_wf(self.trace@.last())
    }

    /// `n` blocks of zeros.
    pub fn new(n: u32) -> (r: MemDisk)
        ensures
            !r.failed(),
            r.trace().len() == 1,
            r.trace().last().blocks.len() == n,
    {
        let mut blocks: Vec<Vec<u8>> = Vec::new();
        while blocks.len() < n as usize
            invariant
                blocks@.len() <= n,
                forall|b: int| 0 <= b < blocks@.len() ==> (#[trigger] blocks@[b])@.len() == BLOCK,
            decreases n - blocks@.len(),
        {
            let z = vec![0u8; BLOCK];
            blocks.push(z);
        }
        let ghost s = DiskState { blocks: Seq::new(blocks@.len(), |b: int| blocks@[b]@), dirty: Set::empty() };
        let ghost t = seq![s];
        MemDisk { blocks, trace: Ghost(t) }
    }

    fn none() -> (r: MemDisk) {
        let ghost t = seq![DiskState { blocks: Seq::empty(), dirty: Set::empty() }];
        MemDisk { blocks: Vec::new(), trace: Ghost(t) }
    }
}

impl Disk for MemDisk {
    closed spec fn trace(&self) -> Seq<DiskState> {
        self.trace@
    }

    closed spec fn failed(&self) -> bool {
        false
    }

    fn len(&self) -> (n: u64) {
        proof {
            use_type_invariant(self);
        }
        self.blocks.len() as u64
    }

    fn read(&self, i: u64) -> (r: Result<Vec<u8>, IoError>) {
        proof {
            use_type_invariant(self);
        }
        let _n = self.blocks.len();
        assert(i < _n);
        let r = self.blocks[i as usize].clone();
        assert(r@ =~= self.trace@.last().blocks[i as int]);
        Ok(r)
    }

    fn write(&mut self, i: u64, b: &[u8]) -> (r: Result<(), IoError>) {
        let mut v: Vec<u8> = Vec::with_capacity(BLOCK);
        v.extend_from_slice(b);
        assert(v@ =~= b@);
        let mut t = MemDisk::none();
        core::mem::swap(self, &mut t);
        proof {
            use_type_invariant(&t);
        }
        let ghost s = t.trace@.last();
        let ghost s1 = DiskState { blocks: s.blocks.update(i as int, b@), dirty: s.dirty.insert(i as int) };
        let mut blocks = t.blocks;
        let _n = blocks.len();
        assert(i < _n);
        blocks.set(i as usize, v);
        *self = MemDisk { blocks, trace: Ghost(t.trace@.push(s1)) };
        Ok(())
    }

    fn sync(&mut self) -> (r: Result<(), IoError>) {
        let mut t = MemDisk::none();
        core::mem::swap(self, &mut t);
        proof {
            use_type_invariant(&t);
        }
        let ghost s1 = DiskState { blocks: t.trace@.last().blocks, dirty: Set::empty() };
        let blocks = t.blocks;
        *self = MemDisk { blocks, trace: Ghost(t.trace@.push(s1)) };
        Ok(())
    }
}

} // verus!
