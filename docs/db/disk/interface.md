# db-disk: public interface

Crate `db/disk` (`db_disk`). Specs quoted here in short; the source is authoritative.

## Devices: `db_disk::disk`

- `trait Disk { view() -> DiskState; blocks(); read(&self, b); write(&mut self, b, &[u8]); flush(&mut self) }`, blocks of
  `BLOCK = 4096` bytes. Implementations: `mem::MemDisk` (verified, volatile), `db_disk_file::FileDisk` (unverified adapter).
- `DiskState { media: Media, dead, faulty, trace: Seq<Media> }`, `Media { cur, may }`. `media.crash_image(img)`: `img` can be
  on the medium after a crash now. Every byte written since the last flush falls on its own.
- `steps(pre, post, p)`: a crash anywhere between `pre` and `post` leaves an image satisfying `p`. **Every operation below
  says what a crash in its middle does this way**, on `Err` too. Compose with `lemma_steps_trans` and `lemma_steps_weaken`.
- `faulty` is a ghost constant: every `Err(Io)` and every failed checksum of good data implies it, so on a device that is not
  faulty every operation succeeds.
- After a failed write or flush the device is `dead`: later calls return `Err`; reopen from the device.

One file per component, as in SQLite: the WAL and the page file are two devices. An operation on one leaves the other's
state alone, so a crash state of the pair is a crash state of the one in motion and an unchanged other.

## Pages: `db_disk::page`, `PAGE = 4092` usable bytes

`PageStore<D>`, view `PagesView { pages: Seq<Option<Seq<u8>>>, settled: Seq<bool> }`; `None`: no valid page there.

- `open(dev) -> Result<PageStore<D>, (IoError, D)>`; everything settled.
- `read(&self, p: u64) -> Result<Vec<u8>, PageError>`: `Ok(d)` and `pages[p] == Some(x)` give `d == x`.
- `write(&mut self, p: u64, d: Vec<u8>)` (`d.len() == PAGE`): page `p` is unsettled until the next flush.
- `flush(&mut self)`: all settled.
- Crash: a settled page that is not being written survives (`keeps`). **An unsettled page is lost**: it may read as anything,
  even with a valid checksum. So never overwrite in place a page whose old or new contents the WAL cannot give back.

## Write-ahead log: `db_disk::wal`

`Wal<D>`, view `WalView { synced: Seq<Seq<u8>>, buffered: Seq<Seq<u8>> }`: records since the last reset.

- `create(dev) -> Result<Wal<D>, (IoError, D)>` formats the device (do it under a temporary name).
- `open(dev) -> Result<(Wal<D>, Vec<Vec<u8>>), (WalError, D)>`: recovery; the records are `synced`.
- `append(&mut self, rec: &[u8]) -> Result<(), WalError>`: buffers; `Err(Full)` when it does not fit, nothing changed.
- `sync(&mut self) -> Result<(), IoError>`: on `Ok` every buffered record is synced. All of a batch or none of it survives a
  crash (group commit), so one batch is also an atomic unit.
- `reset(&mut self) -> Result<(), IoError>`: empties the log atomically, after a checkpoint. Keeps `buffered`.
- `free()` is `room()`, the blocks no synced record uses; `open` says what it is, too.
- `fits(n)` (spec) says when `append` accepts a record of `n` bytes; `sync` and `reset` say how `room()` changes.
- Crash: during `sync`, recovery yields `synced` or `synced + buffered`; during `reset`, `synced` or nothing; otherwise
  `synced` (`lemma_quiet`). These are `wal_yields(img, a, b)` over `steps`.
- During `open` a crash leaves an image that yields nothing new (`wal_reopens`), so recovery can be repeated.

## The theorem: `db_disk::history`

- `run(&mut wal, &ops)`: for any `ops` (append, sync, reset), every state of the device in which operation `k` begins or which it
  passes through promises `legal`: recovery succeeds and yields exactly the acknowledged records; if a sync was under way, those
  or all appended ones; if a reset was, those or none.
- `recover(dev, m, l)`: `dev` is the device after a crash in state `m`, from which `l` was promised. It returns records `l` allows, fails
  only if the device is faulty, and keeps the promise at every step, so any number of crashes during recovery are covered.

To use the log under your own invariant, take the `steps` clause of the operation and `promises`; `lemma_promises` shows how.

## Files: `db_disk_file::FileDisk` (unverified)

`FileDisk::create(path, blocks)` and `FileDisk::open(path)`. `create` returns with the zeros and the directory entry durable.
`open` takes the length under the lock and refuses an empty file, so it cannot see a file `create` is still making.

`open` flushes, then has the kernel drop the file's cached pages, so a page whose write-back failed earlier is read from the drive,
not from the cache. After a failed write or flush the device refuses every call, reads too.

`FileDisk::publish(from, to)` gives a finished file its name, atomically, and never replaces a file. To make a database of two
files: remove leftovers of the temporary names, create and format both under those, publish the page file, then the log. On
opening, a missing log means that creation did not finish: remove the page file and begin again.
