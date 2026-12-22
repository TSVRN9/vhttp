# Questions for the owner

Used by the proofs, in the contract of `Disk` or in `Media::crashes_to`, and not said in the words of `TRUSTED.md`. They were there from
the start (`reviews/spec.md`, S4); nothing new depends on them. Until they are answered, `TRUSTED.md` is silent about them.

1. *Closed: no longer used.* That two reads of a byte in flight at a crash agree. `Media::loose` marks the blocks not written since a crash;
   each read of one may find another mix of what was in flight, and a flush changes nothing about that (`disk/design.md`).
2. **A crash changes neither a device's size nor which file has the name** (`crashes_to`: `post.may.len() == self.may.len()`). A file created
   with `db-disk-file` has both made durable before `create` returns. *Accept?*
3. **The next process finds one of the contents the model allows.** `crashes_to` itself, the hypothesis of every statement about a
   crash. It is premises 1 to 3 put together. *Say so in `TRUSTED.md`?*
4. **Damage beyond premise 4 does not happen**: silent damage wider than 4 bytes in a block, a write lost or put elsewhere after a flush that
   succeeded, an old copy of a sector. Most is noticed, nothing is proved about it, and one kind ends the log early with no error
   (`reviews/disk.md`). `TRUSTED.md` now says that such damage is not promised to be noticed. *Accept, or ask for detection (a checksum of the
   log's length elsewhere, page numbers in the page checksum)?*
5. **The two files belong together.** A page file restored from a backup beside the present log meets no contract. One file for both
   (`one-file`) ends this; until then `TRUSTED.md`'s last section excludes it.
6. **`POSIX_FADV_DONTNEED` drops clean pages** when `FileDisk::open` asks (`reviews/disk.md`, D4). *Name it under "The adapter"?*
