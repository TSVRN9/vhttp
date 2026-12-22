# Questions for the owner

**Awaiting the owner.** Used by the proofs, in the contract of `Disk` or in `Media::crashes_to`, and not said in the words of
`TRUSTED.md`. They were there from the start (`reviews/spec.md`, S4); nothing new depends on them. No premise is added to `TRUSTED.md`
without the owner, so it is silent about them until then. `phase-db-onefile` works on needing 1, 2 and 4 less; what it removes goes from this list.

1. **After a crash the contents are settled.** Two reads of a byte that was in flight at the crash agree. `Media::cur` is one
   value, `PageStore::open` flushes but does not rewrite, so the page file stands on this. A half-programmed flash page need not
   behave so. *Accept it, or have recovery rewrite each page the log covers before it is trusted?* A page in flight is always still in
   the log, so the second costs one checkpoint at each open after a crash and no change of format. `open` now writes back every page it takes
   from the page file, through the log, so from its return on nothing stands on this; `open_known` does not, and the proofs of what `open` itself finds do.
2. **A crash changes neither a device's size nor which file has the name** (`crashes_to`: `post.may.len() == self.may.len()`). A file created
   with `db-disk-file` has both made durable before `create` returns. *Accept?*
3. **The next process finds one of the contents the model allows.** `crashes_to` itself, the hypothesis of every statement about a
   crash. It is premises 1 to 3 put together. *Say so in `TRUSTED.md`?*
4. **Damage beyond premise 4 does not happen**: silent damage wider than 4 bytes in a block, a write lost or put elsewhere after a flush that
   succeeded, an old copy of a sector. Most is noticed, nothing is proved about it, and one kind ends the log early with no error
   (`reviews/disk.md`). `TRUSTED.md` now says that such damage is not promised to be noticed. *Accept, or ask for detection (a checksum of the
   log's length elsewhere, page numbers in the page checksum)?*
5. **What the adapter does beyond its contract's words.** `open` no longer trusts that `POSIX_FADV_DONTNEED` drops clean pages: it compares each block
   it reads with what `O_DIRECT` reads. *Left:* that `O_DIRECT` reads the drive, and that `FileDisk::grow` leaves the old blocks alone. *Name them under
   "The adapter"?*
6. **What an error and an end mean** (`reviews/kvdb.md`, K7). A failed write changes nothing but its block; a process that ends, or a handle dropped
   after `Io`, leaves the device as a crash would; memory that runs out ends the process. The adapter does so; `TRUSTED.md` does not say it. *Accept?*
7. **Two pieces of code that run and are not on the list.** `vstd`'s lock (`std`'s atomics and `vstd`'s cells, trusted inside Verus' library) is under every
   database since the page cache, not only under threads; and `db-guard`, plain Rust, passes on what `commit` answers: no proof rests on it, but its caller
   does. *Name both?*
8. **One flush a commit** needs the premise that a torn record fails its checksum, which SQLite takes and `TRUSTED.md` refuses (`bench.md`). Not used. *Take it?*
