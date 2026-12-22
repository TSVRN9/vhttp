# Questions for the owner

**Awaiting the owner.** Used by the proofs, in the contract of `Disk` or in `Media::crashes_to`, and not said in the words of `TRUSTED.md`. They were there from
the start (`reviews/spec.md`, S4); nothing new depends on them. No premise is added to `TRUSTED.md`
without the owner, so it is silent about them until then.

1. *Closed: no longer used.* That two reads of a byte in flight at a crash agree. `Media::loose` marks the blocks not written since a crash;
   each read of one may find another mix of what was in flight, and a flush changes nothing about that (`disk/design.md`).
2. **A crash changes neither a device's size nor which file has the name** (`crashes_to`: `post.may.len() == self.may.len()`). A file created
   with `db-disk-file` has both made durable before `create` returns. *Accept?*
3. **The next process finds one of the contents the model allows.** `crashes_to` itself, the hypothesis of every statement about a
   crash. It is premises 1 to 3 put together. *Say so in `TRUSTED.md`?*
4. **Damage beyond premise 4 does not happen**: silent damage wider than 4 bytes in a block, a write lost after a flush that
   succeeded, an old copy of a sector. `TRUSTED.md` says that such damage is not promised to be noticed. *A block in the wrong place is no longer
   part of this:* each checksum covers the block's number, and that such a block is refused is proved (`crc::lemma_place`,
   `dbpager::place::lemma_refused`). What is left:
   - *An old page in its place* has a right checksum. To refuse it, what version is expected must be known from elsewhere, for each page. See
     "Old blocks" below.
   - *A lost write of the log's last flag* ends the log early with no error (`reviews/disk.md`).
5. **What the adapter does beyond its contract's words.** `open` no longer trusts that `POSIX_FADV_DONTNEED` drops clean pages: it compares each block
   it reads with what `O_DIRECT` reads. *Left:* that `O_DIRECT` reads the drive, and that `FileDisk::grow` leaves the old blocks alone. *Name them under
   "The adapter"?*
6. **What an error and an end mean** (`reviews/kvdb.md`, K7). A failed write changes nothing but its block; a process that ends, or a handle dropped
   after `Io`, leaves the device as a crash would; memory that runs out ends the process. The adapter does so; `TRUSTED.md` does not say it. *Accept?*
7. **Two pieces of code that run and are not on the list.** `vstd`'s lock (`std`'s atomics and `vstd`'s cells, trusted inside Verus' library) is under every
   database since the page cache, not only under threads; and `db-guard`, plain Rust, passes on what `commit` answers: no proof rests on it, but its caller
   does. *Name both?*
8. **One flush a commit** needs the premise that a torn record fails its checksum, which SQLite takes and `TRUSTED.md` refuses (`bench.md`). Not used. *Take it?*

## Old blocks

What it would take to refuse a page that is in its place and old, because the drive lost a write it had acknowledged. Not built.

- **The page's version goes under its checksum**, as its number does now (`crc::stamp`): it takes no room, and one wrong version is refused for
  certain. The version is the number of the checkpoint that wrote the page.
- **The version expected must come from another block**, or an old page brings its own proof. A table of versions, four bytes a page, one block
  for about 1000 pages, in two copies: checkpoint `c` writes the copy `c mod 2` whole and flushes it with the pages, and emptying the log makes it
  the one that counts. Each table block is stamped with `c`, so a lost write of the table is noticed too. The copies stand among the pages, one pair
  before each 1000, so that a file can still be made longer.
- **`c` itself** must change in the same moment as the log is emptied, and neither may be torn from the other. That is a change to the log's commit
  rule, the one place where atomicity is made (`disk/design.md`), and the largest part of the work.
- **Cost:** 0.2 % of the file; at each checkpoint a read and a write of one block for each 1000 pages of the file, changed or not; one more block read
  for a page whose table block is not in the cache. *Worth it?* ZFS pays for the like, with each block's checksum kept in its parent.
