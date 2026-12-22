# Review of db/btree (phase-db-btree at d42ecce6), by the disk session

What was read: `store.rs`, the public contracts and `rooted`/`holds`/`step`/`kept`, `node`'s format, `update`'s contracts,
the tests, both design documents. Method: each claim marked *checked* was run through Verus or the tests in a scratch copy.

**Can the log and the pages provide `store::PageStore`? Yes, checked.** The adapter at the end implements the trait over `dbpager::vol::Vol`
(which is `db_disk::{wal, page}`): its 4 functions verify, no escape hatch. No soundness bug was found in the tree. The findings
are about what its statements leave out.

## Findings

### 1. High: the documented recovery from an error gives an invalid handle

`btree.rs` (`Error::Store`), interface.md and design.md 8 say: the handle is unchanged on an error; roll the store back and it is valid again.
The layer below cannot roll back one call. It drops the *batch*.

Run: `Kv::apply([put a, put b])` on tree `m0`. `put a` is `Ok`, so the handle now says `m0 + a`. `put b` returns `Err` (a read fails, or
the entry is `TooBig`). The buffer is dropped, the pages are `p0` again, the handle still says `m0 + a`. *Checked*, by `lemma_unique`:

    requires t0.inv(p0), t1.root == t0.root, t1@ != t0@    ensures !t1.inv(p0)

The same happens with no error from the tree at all, when `Vol::commit` refuses the finished batch as `TooBig` and `Kv::apply`
must then have changed nothing. It is a dead end for a proof, not wrong code: `root` is the only field that exists at run time.
The tests miss it because they save the store just before the failing call, never at the start of a batch.
Fix: say that the handle must be rebuilt with `BTree::open(t.root, Ghost(p0), Ghost(m0), Ghost(foot0))` from ghost copies taken when the
batch began, or offer `rollback(&mut self, Ghost(m0), Ghost(foot0))`.

### 2. High: entries over 1018 bytes are left to a layer that does not exist

interface.md: "Longer values: the layer above splits them over keys." No layer does, and none mentions the limits (511 for a key, 1018 for
key and value): not `dbspec::seams::Kv`, not `db/txn` (`TooBig` does not occur in it), not `db/query`, not architecture.md.

Run: `INSERT` of a row with an 1100-byte text. `KvTxn::write` buffers it and answers `Ok`; the statement succeeds; the limit is first met in
`Kv::apply` at `COMMIT`, which fails and takes the whole transaction with it. An index on a text of 512 bytes fails likewise; so
does a shorter one with zero bytes in it, since `codec::esc` lengthens those. `Kv::apply`'s contract does not say when `TooBig` is allowed,
so nothing above can check beforehand.
Fix: overflow pages here, or the limits as constants in `dbspec` with a check in `KvTxn::write`; until then, listed in
architecture.md under "Not claimed".

### 3. Medium: `PageStore` says nothing of a crash, and the prose does

`store.rs`: "inside one atomic batch". No clause mentions atomicity, a batch, or durability, so every theorem of `BTree` is about a run
without a crash. `MemStore` is proved against the same trait and loses everything at a crash.

State: an implementer that writes through to `db_disk::page::PageStore` can meet every clause of the trait. `put` overwrites the root in
place; until the next flush the root is unsettled, and a crash then leaves that page as anything (`None`, or worse, a mix with a valid
checksum). The whole map is lost, no clause having been violated. Overwriting in place is safe only because `Vol` puts the batch in the log first.
Fix: one sentence in `store.rs` and interface.md: *nothing here speaks of crashes; the implementer must make all writes between two
commits atomic, and `BTree` promises nothing about a crash itself*. Atomicity is then `Vol::commit`'s theorem, lifted by `lemma_unique`.

### 4. Medium: `scan` may return one entry per call

The comment promises "at most one leaf of them", interface.md "one batch, at most a leaf", design.md "a full-range read costs a descent
per leaf". The ensures says only that a batch with a `next` is not empty.

*Checked*: with `scan` changed to return the first entry of the leaf and `next` = the second key, the crate still verifies (164 verified,
0 errors). A full scan of `n` entries is then `n` descents, up to `n (2 lg n + 2)` reads: with 100 entries to a leaf, 100 times
the cost described. That product is the only bound for a full scan that follows from the contract. Nor is there an upper bound on
the size of a batch, which a caller needs to bound its memory.
Fix: ensure that the entries are all of the leaf's in range, or at least a bound such as `entries.len() <= CAP / 4` and, for a
`next`, that the scan advances past a whole node.

### 5. Medium: the table's "page reads" and "page writes" are counts of calls

`reads()` counts calls of `read`. An implementer whose `alloc` reads a page may not count it: `alloc` must leave `reads()` unchanged. The pager's
design (architecture.md, decision 4) links free pages through the file, so taking one reads it, and freeing one writes it and page 0.

Run: a `put` that splits a full root leaf calls `read` twice and `alloc` twice; with a free list that is four pages read. No bound
is shown to be exceeded here, but the bounds as stated are not about page I/O. Also outside them: each dirty page is written twice (log, then file at
the checkpoint) and each commit flushes twice.
Fix: head the columns "calls", or let `alloc` and `free` add to `reads()` and restate the bounds.

### 6. Low: a page between `alloc` and `write`

`alloc` leaves the content unspecified, its length too, yet `read` must return exactly `pages()[id]`. In `Vol` a page never stored is `None` and
reads as anything, so an implementer has to put a page image in its buffer at `alloc`; an empty one (as `MemStore` does) meets the trait
but not `Vol::commit`, which requires `PAGE` bytes. The tree itself always writes after an `alloc` that succeeds.
Fix: a sentence for the implementer, or `pages()[id].len() == PAGE` in `alloc`'s ensures.

### 7. Low: `destroy` consumes the handle on an error

"On `Error::Store(e)` the handle is unchanged" fails for `destroy(self, ..)`: after `free` fails there is no handle. The caller can reopen by
`open` only if it kept `root` and the ghosts. `destroy` also requires an empty map, so dropping a table is a `delete` per entry; in one transaction
that is one batch with every page of the table in it, which `Vol::commit` refuses once it is larger than the log.
Fix: `&mut self`, or say so; state the second as a limit.

### 8. Low: an error needs no cause

`Err` is always allowed: a store whose `read` always fails meets the trait, and then every ensures of `get` about `Ok` is empty. `db-disk`
does say it (`Err` implies the ghost constant `faulty`), and `PageStore` drops it. architecture.md lists this as not claimed, so it is a
gap in strength, not a false statement. A `spec fn faulty(&self)` with `r is Err ==> faulty` on `read` and `write` would keep it.

### 9. For the merge

The lead renamed the trait to `PageTxn` and has its own `unique.rs`; this branch has `PageStore` and `lemma_unique` in `btree.rs`. Merging conflicts
in `store.rs` and interface.md, and the merged tree keeps both proofs. `PageTxn` is the better name: `db_disk::page::PageStore` is something else, and
the pager uses both.

## Looked for and not found

- **Vacuity.** `inv` is satisfiable (`create` ensures it), `MemStore` and the adapter below meet the trait, and no `requires` contradicts another.
- **Recovery.** `open` needs `holds` of what is on disk, which nothing checks at run time. That is covered: `Vol::open` returns one of the crash's
  outcomes, `lemma_unique` makes the map and the pages functions of it, and TRUSTED.md says what holds of files this database did not write.
- **Missing premises.** None from this crate. Decoding relies on `read` returning exactly what was written; that rests on premise 4 of TRUSTED.md.
  The recursion of `update` is at most `lg n` deep ("enough stack").
- **Error clauses.** Every fallible call says what holds on `Err`, the cost bounds included. A failed call can leave fresh pages
  allocated; dropping the batch frees them.
- **Reuse of a freed page in the same batch** is allowed by `alloc` and harmless with a redo log.
- **`&self` in `Kv::get` against `&mut S` here** composes: the adapter holds `&Vol`. The price is that no page cache can be kept from one
  `get` to the next, so each reads and checks `h + 1` pages from the file or the log's copy.

## The adapter

Page allocation is a counter here, not the free list; with that replaced this is the pager's missing piece. `alloc` must buffer `PAGE` bytes in
real use (finding 6). It was verified against the lead's tree at `c4bf21cd` with this branch's `db/btree`.

```rust
/// A batch over the pager's volume: writes stay in memory until `Vol::commit`.
pub struct Buf<'a, L: Disk, P: Disk> {
    pub vol: &'a Vol<L, P>,
    pub buf: Vec<Option<Vec<u8>>>,
    pub next: u64,
    pub dom: Ghost<Set<u64>>,
    pub r: Ghost<nat>,
    pub w: Ghost<nat>,
}

pub open spec fn val(b: Option<Vec<u8>>, p: Option<Seq<u8>>) -> Seq<u8> {
    match b { Some(v) => v@, None => p->0 }
}

impl<'a, L: Disk, P: Disk> Buf<'a, L, P> {
    pub open spec fn at(&self, x: u64) -> Seq<u8> {
        val(self.buf@[x as int], self.vol.pgs()[x as int])
    }
    pub open spec fn ok(&self) -> bool {
        &&& self.vol.inv()
        &&& !self.vol.dead()
        &&& self.buf@.len() == self.vol.pgs().len()
        &&& self.next <= self.buf@.len()
        &&& forall|x: u64| #[trigger] self.dom@.contains(x) ==> x < self.next && (self.buf@[x as int] is Some || self.vol.pgs()[x as int] is Some)
    }
}

impl<'a, L: Disk, P: Disk> PageStore for Buf<'a, L, P> {
    type Err = DbError;
    open spec fn wf(&self) -> bool { self.ok() }
    open spec fn pages(&self) -> Map<u64, Seq<u8>> { Map::new(self.dom@, |x: u64| self.at(x)) }
    open spec fn reads(&self) -> nat { self.r@ }
    open spec fn writes(&self) -> nat { self.w@ }

    fn read(&mut self, id: u64) -> (r: Result<Vec<u8>, DbError>) {
        self.r = Ghost(self.r@ + 1);
        assert(self.dom@.contains(id));
        assert(self.pages() =~= old(self).pages());
        assert(self.pages()[id] == self.at(id));
        assert(id < self.buf.len());
        let b: &Option<Vec<u8>> = &self.buf[id as usize];
        if let Some(d) = b {
            let c = copy(d);
            assert(self.buf@[id as int] == Some(*d));
            return Ok(c);
        }
        assert(self.buf@[id as int] is None);
        self.vol.read(id)
    }
    fn write(&mut self, id: u64, data: Vec<u8>) -> (r: Result<(), DbError>) {
        self.w = Ghost(self.w@ + 1);
        assert(self.dom@.contains(id));
        self.buf.set(id as usize, Some(data));
        assert(self.pages() =~= old(self).pages().insert(id, data@));
        Ok(())
    }
    fn alloc(&mut self) -> (r: Result<u64, DbError>) {
        self.w = Ghost(self.w@ + 1);
        if self.next >= self.buf.len() as u64 {
            assert(self.pages() =~= old(self).pages());
            return Err(DbError::Full);
        }
        let id = self.next;
        assert(!self.dom@.contains(id));
        self.buf.set(id as usize, Some(Vec::new()));
        self.next = id + 1;
        self.dom = Ghost(self.dom@.insert(id));
        assert(self.pages() =~= old(self).pages().insert(id, self.pages()[id]));
        Ok(id)
    }
    fn free(&mut self, id: u64) -> (r: Result<(), DbError>) {
        self.w = Ghost(self.w@ + 1);
        self.dom = Ghost(self.dom@.remove(id));
        assert(self.pages() =~= old(self).pages().remove(id));
        Ok(())
    }
}
```
