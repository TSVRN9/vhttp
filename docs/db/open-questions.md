# Questions for the owner

**Awaiting the owner.** Used by the proofs, in the contract of `Disk` or in `Media::crashes_to`, and not said in the words of `TRUSTED.md`. They were there from
the start (`reviews/spec.md`, S4); nothing new depends on them. No premise is added to `TRUSTED.md`
without the owner, so it is silent about them until then.

1. *Closed: no longer used.* That two reads of a byte in flight at a crash agree. `Media::loose` marks the blocks not written since a crash;
   each read of one may find another mix of what was in flight, and a flush changes nothing about that (`disk/design.md`).
2. **A crash changes neither a device's size nor which file has the name** (`crashes_to`: `post.may.len() == self.may.len()`). A file created
   with `db-disk-file` has both made durable before `create` returns. The root has the size: `open` refuses a device
   that is smaller than it was, by any cause but a crash too. *Accept?*
3. **The next process finds one of the contents the model allows.** `crashes_to` itself, the hypothesis of every statement about a
   crash. It is premises 1 to 3 put together. *Say so in `TRUSTED.md`?*
4. **Damage beyond premise 4 does not happen**: silent damage wider than 4 bytes in a block, a write lost after a flush that
   succeeded, an old copy of a sector. `TRUSTED.md` says that such damage is not promised to be noticed. *Blocks in the wrong place, old blocks and lost writes are no longer
   part of this* (`dbpager::place`, `disk/design.md`, "Old blocks and lost writes"): a page that is not the version the tables say is an error, a table that is not
   the one the root leads to makes `open` refuse the file, and a lost write of the log's last flag loses nothing (in a file with two flushes a commit, the default; with one see `pager/interface.md`). **What is left, and no code in the file can do:**
   - *Everything old at once.* If the whole device goes back to what it was, pages, tables and root together, it is a database, of then. To tell, something outside the
     device must remember the generation. *Should `open` return it, so that a caller can keep it?*
   - *The number comes round* after 2^31 - 1 checkpoints: a block exactly that old would pass.
5. **What the adapter does beyond its contract's words.** `open` no longer trusts that `POSIX_FADV_DONTNEED` drops clean pages: it compares each block
   it reads with what `O_DIRECT` reads. *Left:* that `O_DIRECT` reads the drive, and that `FileDisk::grow` leaves the old blocks alone. *Name them under
   "The adapter"?*
6. **What an error and an end mean** (`reviews/kvdb.md`, K7). A failed write changes nothing but its block; a process that ends, or a handle dropped
   after `Io`, leaves the device as a crash would; memory that runs out ends the process. The adapter does so; `TRUSTED.md` does not say it. *Accept?*
7. **Two pieces of code that run and are not on the list.** `vstd`'s lock (`std`'s atomics and `vstd`'s cells, trusted inside Verus' library) is under every
   database since the page cache, not only under threads; and `db-guard`, plain Rust, passes on what `commit` answers: no proof rests on it, but its caller
   does. *Name both?*
   The destructor of the page cache (`dbpager::cache`) is plain Rust too, since Verus lets none take a lock: one call of a verified function without a precondition, on a value that is going. Without it the program would keep that memory.
8. *Closed: not needed.* **One flush a commit** was thought to need the premise that a torn record fails its checksum. `db_disk::ring` does it without: each byte says whether it is new (`engine.md`).
