# Review of db/disk and db/disk-file (at 066d8ca7)

Worst first. `Status` is as of the end of branch `phase-db-review`; each fix is a commit after this file. Findings about the wording of `docs/db/TRUSTED.md` are in `spec.md`.

## D1. The theorem over a run was silent about a crash between two calls

`history::run` promises what recovery yields from the states a call *adds* to the trace. The state a call starts in is the last
one of the call before, and for that one only the earlier, weaker promise was made. Run: `[Append(a), Sync, Append(b)]`, `Sync`
returned `Ok`, the power fails during the second `Append`, which touches no device. The window of that call is empty, and
the last state of `Sync`'s window promises only "`a` or nothing". So the headline theorem allowed an acknowledged record to be lost.
`Wal::lemma_quiet` does rule it out; the theorem did not say so.

Status: **fixed**. `run` also returns the state each call starts in, ties it to the trace, and promises there exactly the
acknowledged records.

## D2. The same theorem allowed half a batch

`durable_prefix` allowed any prefix from the acknowledged records to all appended ones, at any time. Run:
`[Append(a), Append(b), Sync]`, crash in `Sync`: `[a]` alone was allowed, and with no call running so was `[a, b]`.
`interface.md` says "all of a batch or none of it"; `wal_yields` proves it. The pager uses `wal_yields`, so nothing above was wrong.

Status: **fixed**. `legal` is now: the acknowledged records; during `Sync` also all of the appended ones; during `Reset` also none.

## D3. `FileDisk::open` took the length before the lock

Run: process A is in `create(path, 1000)` and has written 10 blocks, so the file is 40960 bytes long. B calls `open`, reads that
length, and is descheduled. A finishes, writes its database, exits, and the lock is free. B locks, and has a device of 10 blocks
that is really 1000. If it is the log, recovery runs off its end (`Corrupt`); if it is the page file, pages are missing.
In the other direction, between A's `create_new` and its lock, B can lock the empty file, and A's `create` fails and leaves it.

Status: **fixed**: the length is read under the lock; an empty file is refused; a failed `create` removes what it made.

## D4. After a failed flush, a reopened file could break premise 1

Linux marks a page clean when its write-back fails, and reports the error once. Run: the flush of a checkpoint fails (`EIO`); the
program drops the database and opens it again. The new device reads those pages from the cache, its first flush finds nothing
to write and returns `Ok`, so the contract calls them durable; the drive never had them. `TRUSTED.md` told the *user* to reboot
first; nothing checked. No loss was found end to end (recovery rewrites every log block it accepts, and the pages in question are
still in the log), but the proof then stands on a false premise.

Status: **fixed** as far as an adapter can: `open` flushes and then has the kernel drop the file's cached pages
(`posix_fadvise(DONTNEED)`), so reads come from the drive. That call is advice: that it drops clean pages is still trusted (tried on ext4: 100 cached
pages, none after).
`FileDisk` now also refuses all calls after a failed write or flush, as `ready` demands of verified callers.

## D5. Creating a file was not atomic, and nothing offered to make it so

`Wal::create` and `FileDisk::create` say to work "where nothing looks for it yet", but no function moved the result into place.
Run: the power fails half way through `create("db.log", n)`: a file of whole blocks of zeros is there. The next `create` fails
since it exists, the next `open` returns `Corrupt`. There is no way on but deleting by hand.

Status: **fixed**: `FileDisk::publish(from, to)` renames and makes the directory durable; it does not replace a file that is there.
`interface.md` gives the order for a pair of files: the log last.

## D6. `Wal::open` did not say how much room is left

After `create` and `reset`, `room()` is known; after `open` nothing was. A caller could not show that any `append` succeeds
without a `reset` first. Status: **fixed**: `room()` is the device less its head and the pages recovered.

## D7. Costs left out

- Recovery holds the log three times (pages, their concatenation, records), so a 1 GiB log needs about 3 GiB. **Documented.**
- Recovery writes and flushes every block of the log at every open, a clean shutdown included. Stated in `design.md`; `reset`
  before closing avoids it.

## The crash model

| what may happen | allowed? | where |
|---|---|---|
| writes reach the medium in any order, or not at all | yes | `may`, each byte on its own |
| a write torn at any byte | yes | `may` |
| several writes to one block in flight, mixed | yes | `write` inserts into `may` |
| the OS writes early | yes | `may` keeps both |
| crash inside a write or a flush | yes | images of the state after contain those before |
| crash of the process alone, then of the machine | yes | `crashes_to` |
| a crash during recovery, any number of times | yes | `lemma_crash_again`, `recover` |
| a failed write or flush, in any state | yes | `Err` leaves `may` open; the device is dead |
| a read error, once or for ever | yes | `faulty`; recovery then returns `Err` |
| damage on read within 4 bytes in a row | yes, noticed | `near`, `lemma_burst` |
| a flush that lies | no | premise 1 |
| a sector in flight lost or filled with something else | no | premise 2; `design.md` says what allowing it costs |
| a write that harms bytes beside it | no | premise 3 |
| wider silent damage, lost or misdirected writes, old sectors | no | premise 4, but not named: `spec.md` S4 |
| contents that change from read to read after a crash | no | not stated: S4 |
| a crash that changes the file's length or loses the file | no | not stated: S4 |

On wide damage: the checksum notices most of it, but nothing is proved. The one kind it cannot notice is in the flag, which is
outside the checksum: if bytes 4084 to 4088 of an inner block read as 0, two of three copies are gone, and the log ends there with no
error, acknowledged batches after it lost. A checksum over the flag would not help: a torn flag must stay readable.

## What `db/disk-file` is trusted for

1. `pread`, `pwrite` and `fdatasync` do what `read`, `write` and `flush` say, `std`'s loops for short transfers and `EINTR` included.
2. `fdatasync` returns `Ok` only when all earlier writes *through the page cache of this file* are on stable storage (premise 1).
3. The filesystem keeps the file's length, block map and name through a crash once `create` or `publish` returned, and
   rewrites a block without harm to others. On copy-on-write filesystems a rewrite can also fail for want of space: an `Err`.
4. `open` returns the device `crashes_to` describes: the same number of blocks, each byte one the last run could have left.
5. `flock` keeps out other processes that use this crate. It does not stop other programs, and on some network filesystems nothing.
6. `POSIX_FADV_DONTNEED` drops clean pages (D4), and the declaration of `posix_fadvise` matches the platform's.
7. `b * 4096` does not overflow, and `data` has 4096 bytes: both follow from the contract's `requires`.

How it can shrink: opening with `O_DIRECT` takes the page cache out of 1, 2 and 6 (it needs aligned buffers and a filesystem that
supports it), and a block device in place of a file takes out 3. A Verus specification of the three system calls would move the
index arithmetic and the dead flag into proof, but needs `assume_specification`, which this project does not allow; the trait
contract is that specification already. So the crate should stay this small.
