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
  even with a valid checksum. So never overwrite in place a page whose old or new contents the WAL cannot give back.

## Write-ahead log: `db_disk::wal`

`Wal`, view `WalView { synced: Seq<Seq<u8>>, buffered: Seq<Seq<u8>> }`: records since the last reset.

- `create(part, &mut dev) -> Result<Wal, IoError>` formats the part.
- `open(part, &mut dev) -> Result<(Wal, Vec<Vec<u8>>), WalError>`: recovery; the records are `synced`.
- `append(&mut self, rec: &[u8]) -> Result<(), WalError>`: buffers; `Err(Full)` when it does not fit, nothing changed.
- `sync(&mut self, &mut dev) -> Result<(), IoError>`: on `Ok` every buffered record is synced. All of a batch or none of it survives a
  crash (group commit), so one batch is also an atomic unit.
- `reset(&mut self, &mut dev) -> Result<(), IoError>`: empties the log atomically, after a checkpoint. Keeps `buffered`.
- `free()` is `room()`, the blocks no synced record uses; `open` says what it is, too.
- `fits(n)` (spec) says when `append` accepts a record of `n` bytes; `sync` and `reset` say how `room()` changes.
- Crash: during `sync`, recovery yields `synced` or `synced + buffered`; during `reset`, `synced` or nothing; otherwise
  `synced` (`lemma_quiet`). These are `wal_yields(img, a, b)` over `steps`.
- During `open` a crash leaves an image that yields nothing new (`wal_reopens`), so recovery can be repeated.

## The theorem: `db_disk::history`

- `run(&mut wal, &mut dev, &ops)`: for any `ops` (append, sync, reset), every state of the device in which operation `k` begins or which it
  passes through promises `legal`: recovery succeeds and yields exactly the acknowledged records; if a sync was under way, those
  or all appended ones; if a reset was, those or none.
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

`FileDisk::publish(from, to)` gives a finished file its name, atomically, and never replaces a file. To make a database:
remove a leftover of the temporary name, create and format the file under it, publish it. On opening, a missing file means that
creation did not finish.
