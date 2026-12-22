# db-disk: public interface

Crate `crates/db-disk` (`db_disk`). Specs quoted here in short; the source is authoritative.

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
- Crash: during `sync`, recovery yields `synced` or `synced + buffered`; during `reset`, `synced` or nothing; otherwise
  `synced`. `history` states this over a whole run: a prefix of what was appended that includes everything acknowledged.
