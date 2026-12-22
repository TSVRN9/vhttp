# db-disk: public interface

Crate `db/disk` (`db_disk`). Specs quoted here in short; the source is authoritative.

## Devices: `db_disk::disk`

- `trait Disk { view() -> DiskState; blocks(); read(&self, b); write(&mut self, b, &[u8]); flush(&mut self) }`, blocks of
  `BLOCK = 4096` bytes. Implementations: `mem::MemDisk` (verified, volatile), `db_disk_file::FileDisk` (unverified adapter).
- `DiskState { media: Media, dead, faulty, trace: Seq<Media> }`, `Media { cur, may, loose }`. `media.crash_image(img)`: `img` can be
  on the medium after a crash now. Every byte written since the last flush falls on its own. `loose[b]`: `b` was not written since a crash, and
  each read of it may find another of its crash images (`shows`); `firm(b)`: all reads find the same.
- `steps(pre, post, p)`: a crash anywhere between `pre` and `post` leaves an image satisfying `p`. **Every operation below
  says what a crash in its middle does this way**, on `Err` too. Compose with `lemma_steps_trans` and `lemma_steps_weaken`.
- `faulty` is a ghost constant: every `Err(Io)` and every failed checksum of good data implies it, so on a device that is not
  faulty every operation succeeds.
- After a failed write or flush the device is `dead`: later calls return `Err`; reopen from the device.

## Parts: `db_disk::part::Part { lo, n }`

Blocks `lo .. lo + n` of a device. The log and the page store hold a `Part`, not the device: every call gets `&mut D` (reads `&D`), and
`inv(d)` ties the object to the device's present state `d`. So several of them share one file.

- `part.steps(pre, post, p)`: `steps`, for work on the part: a crash inside leaves of the part an image satisfying `p`, and of every other
  block what a crash before could have left. `part.on(d)`: what the part holds.
- After work on another part, `lemma_calm(a, b)` of the object keeps its `inv`; `Part::lemma_apart` gives `calm` for disjoint parts.
- No call may be made on a dead device.

## Pages: `db_disk::page`, `PAGE = 4092` usable bytes

`PageStore`; `on(d)` is `PagesView { pages: Seq<Option<Seq<u8>>>, settled: Seq<bool>, gives }`; `None`: no valid page there, or none that
every read finds. `gives[p]`: what a read of `p` can find.

- `new(part)`: the pages as they are; those a crash can still change are not settled. After a crash a flush does not settle them; a write does.
- `read(&self, &dev, p) -> Result<Vec<u8>, PageError>`: `Ok(d)` and `pages[p] == Some(x)` give `d == x`.
- `write(&self, &mut dev, p, d)` (`d.len() == PAGE`): page `p` is unsettled until the next flush.
- `flush(&self, &mut dev)`: all settled.
- Crash: a settled page that is not being written survives (`keeps`). **An unsettled page is lost**: it may read as anything,
  even with a valid checksum. So never overwrite in place a page whose old or new contents the log cannot give back.

## Write-ahead log: `db_disk::journal`

`Journal`, view `WalView { synced: Seq<Seq<u8>>, buffered: Seq<Seq<u8>> }`. It has two logs on its part (`even(part)`: an even number of blocks) and uses them in turn. The first record
of each names its generation, in its first 4 bytes; the rest of it is the user's, and changes in one atomic step with the other records.

- `create(part, &mut dev)` makes two empty logs. A `turn` must follow.
- `open(part, &mut dev) -> Result<(Journal, Vec<Vec<u8>>), WalError>`: recovery, which returns the records. A `turn` must follow too; until then the journal is not `settled()`.
- `turn(&mut self, &mut dev, &recs)`: from now on the records are `recs`, all at once. `recs[0]` must begin with `next(gen())`. It empties the log after a checkpoint, and settles it after `open`.
- `append(&mut self, rec)`: buffers; `Err(Full)` when it does not fit, nothing changed. `sync(&mut self, &mut dev)`: every buffered record is durable. All of them or none survive a crash
  (group commit), so one batch is also an atomic unit.
- `free()` is `room()`, the blocks no synced record uses, of `cap()`. `fits(n)` (spec) says when `append` accepts a record of `n` bytes.
- Crash: during `sync` recovery yields `synced` or `synced + buffered`; during `turn` the old records or the new; otherwise `synced` (`lemma_quiet`). These are
  `journal_yields(img, a, b)` over `steps`. During `open` it yields nothing new (`journal_reopens`), so recovery can be repeated.
- `lemma_lost`: if the device did not make the write of the last flag and said nothing, recovery still finds every record.

`db_disk::wal::Wal` is one of the two logs.

## One flush a commit: `db_disk::ring`

`Ring` has the calls of `Journal` and the same view. `create`, `append`, `free`, `waiting`, `idle`, `sync`, `turn`, `open` ensure the same with `ring_yields`, `ring_turns`, `ring_reopens`, `ring_sure`, `ring_could` for those of the
journal, and `ring::holds_ring(part)` for `even(part)`. The differences:

- `sync` writes the blocks of the batch and flushes once: `blocks_for(bytes) + 1` calls, none if nothing waits.
- `open` leaves the log `settled()`: it can grow without a `turn`. It writes every block of the part but the slot not in use and flushes four times, at most `part.n + 3` calls; `create` at most `part.n`.
- The generation is in the blocks, so the records of a `turn` may be any; the first need not name it.
- **There is no `lemma_lost`.** If the device loses a write of the log and says nothing, the log ends before that commit; if it loses the last write of a `turn`, `open`
  may find the log from before it. Neither is noticed.
- A block holds `LOAD = 3509` bytes of records, a log as many blocks as one of the journal on the same part (`lane::cap_of`).

## The theorem: `db_disk::history`

- `run(&mut journal, &mut dev, &ops)`: for any `ops` (append, sync, turn), every state of the device in which operation `k` begins or which it
  passes through promises `legal`: recovery succeeds and yields exactly the acknowledged records; if a sync was under way, those
  or all appended ones; if a turn was, those or the new ones.
- `recover(part, &mut dev, m, l)`: `dev` is the device after a crash in state `m`, from which `l` was promised. It returns records `l` allows, fails
  only if the device is faulty, and keeps the promise at every step, so any number of crashes during recovery are covered.

To use the log under your own invariant, take the `steps` clause of the operation and `promises`; `lemma_promises` shows how.

## Files: `db_disk_file::FileDisk` (unverified)

`FileDisk::create(path, blocks)` and `FileDisk::open(path)`. `create` returns with the zeros and the directory entry durable.
`open` takes the length under the lock and refuses an empty file, so it cannot see a file `create` is still making.

`open` flushes, then has the kernel drop the file's cached pages, so a page whose write-back failed earlier is read from the drive,
not from the cache. After a failed write or flush the device refuses every call, reads too.

`FileDisk::grow(path, blocks)` makes a closed file longer, durably; the blocks it had are not touched. That it is so is trusted as the rest of the adapter is,
and matters only to who calls it. A part of a block at the end, from a `grow` cut short, is ignored by `open`.

`Draft::new(path, blocks)` is how a database is made: a new file under a temporary name, `path-unfinished`, with its lock. `publish` gives it the name, which must be free; `replace(old)` puts it in the place of the file `old`, if that still has the
name; dropped, it is gone. On opening, a missing file means that creation did not finish.

**Names** (`names.rs`). Rules that all calls keep, so that programs that create, open and compact one file at once do no harm:
- A file under the temporary name is written, renamed or removed only by who has locked it and has seen *after that* that the name is still its own. What a crash left there is used again.
- Before such a file is written its directory is flushed: it may have had the database's name a moment ago, and a power cut would bring that back, with zeros.
- `open` locks the file, looks whether it still has the name, and flushes the directory: who gave it the name may have died before that was durable, and commits made from then on would go with the name.

That these are enough is not proved but visited: `model.rs` runs `names.rs` itself on a file system in memory, every order of the calls of two processes with one failing call, and of three without; a kill or a power cut between any two; and, where nobody compacts, somebody who deletes the database. In
every state, and after a power cut in every state, what has the name is whole and has every commit that was told, and one process alone can go on. It found the second and the third rule. Taking any of these rules out of the code makes it fail. A proof would need the same
model as a premise, and speak of a copy of the code.

