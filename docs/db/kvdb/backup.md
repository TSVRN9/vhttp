# Backup and compaction (`dbkv::copy`, `dbkv::session::copy`, `dbkv::shared::copy`, `db_cli::backup`)

A backup is a new database with what the source had committed at one moment. It is made in steps, and between two of them the source is used as always.
Compaction is a backup that takes the place of the file.

```text
let s = Snap::begin(&mut src)?;             // SqlSnap::begin(&mut sql, connection) for SQL
let mut to = s.copier(device, log)?;        // a new database on another device
while !s.step(&mut src, &mut to, 1000)? {}  // anything may happen to src between two steps
s.end(&mut src);
let copy = to.finish();                     // SqlSnap::finish(to), before its end, gives an Sql
```

From many threads, with `db_guard::Db`:

```text
let copy = db.backup(device, log, 1000)?;   // others read and commit meanwhile
```

or, to do something between the steps, `Txn::copier`, `Txn::copy_step` until it says `true`, `Txn::commit`, and then `Copier::finish`.

`copy_all` is the first in one call. `db_cli::backup::{backup, compact, Backup}` do it for files; in `dbsh` it is `.backup FILE` and `.compact`.

## What is proved

- **The copy is the snapshot.** `finish` gives a database only if all was copied. It then holds exactly the map that was committed when `begin` ran, and so does
  whatever a crash leaves of its device from then on (`is_copy`). By the theorem of the source that map is what its transactions committed so far lead to, one after the
  other. For SQL: the copy has the same tables, and a crash leaves what `Sql::open` asks for, with the same tables.
- **The source is as it was**, but for one more transaction in its history, which only read (`one_reader`, `only_read`). Whatever others do between two steps, the
  snapshot stays (`Snap::lemma_kept`; for SQL the contract of `Sql::run`).
- **During the copy** the new database holds the entries before the key reached, and nothing else, all durable (`Copier::on_track`).
- **A crash of the new device during the copy**, also in the middle of a step, leaves a database that opens, with a beginning of the snapshot in key order
  (`Copier::theorem`). This holds from the return of `copier`; before that there may be no database yet.
- **Errors.** `Stop::Source` and `Stop::Dest` say which side failed. A batch that does not fit is halved, so `Full` or `TooBig` means that the next entry
  does not fit in a transaction by itself, or that 2^64 transactions were made (`stuck`). After any error but `Io` or `Closed` the copy can go on.
- **From many threads** (`dbkv::shared::copy`) the snapshot is a handle, `shared::Txn`, and the copy is of what the handle sees: `snap()`, if it wrote nothing. By `Txn::fresh` that is
  the state of the common history when it began. A step has two halves: `Txn::read_for` reads as `read_scan` does, with the lock taken for each page and only for reading, and `Copier::add` writes the
  copy with no lock of the source held. `copy_step` is both, with the contract of `Snap::step` (`stepped`). The handle asked for ranges and did nothing else (`read_more`).
- **It ends**: each step that returns `false` leaves fewer entries to copy (`todo`).

## What is not

- **A half-made copy looks whole.** It is a valid database, and nothing in it says that entries are missing. Only the name tells: `db_cli` writes `FILE-unfinished` and gives it
  the name `FILE` after `finish`. Who uses `dbkv::copy` directly has to do the same.
- **A copy cannot be taken up again** after a crash or once the snapshot ended. Begin a new one.
- **The snapshot is a transaction or connection of the source.** The contract speaks of a copy only if nobody else uses that number.
- **Memory.** The number of entries of a step is bounded by a contract. That a step stops reading at about 1 MiB (`ENOUGH`), or after one long value, is in the
  code but in no contract. And while the snapshot is open the source keeps in memory the old versions of all that others change.
- **How small a copy is.** `db::lemma_space` bounds the pages of any database by one for 490 bytes of its entries. That is the worst case, about six times what a copy takes; the table
  shows measured sizes. `db_cli` guesses the size of the file and, if the guess was too low, starts again from the same snapshot with a file half as large again.
- **The files.** Names, sizes, permissions and `compact` are plain Rust, tested only. A backup gets the permissions of the original, not its owner; after `compact` the file has both as before.
- **`db-guard`** is plain Rust: it hands what `read_for` read to the copier that it was read for, waits while the device of the source is out for a flush (so nobody sees `Busy`), and holds its gate only for the
  first half of a step. Writers wait while that much is read, at most `most` entries or about 1 MiB.
- **A copy ahead of its source.** Others see a commit before it is durable (`commit_lazy`, and any commit in `db-guard`), so a snapshot can have one that a crash of the source then takes back. `Db::backup` ends the
  snapshot with `commit`, which waits until all it read is durable, and gives no copy if that fails; `db_cli::backup` does the same. Who takes the steps alone has to call `commit`, or `sync` with `dbkv::copy`.
  No contract says this.

**A file in use, in one call:** `db_guard::file::SqlFile::backup_to(path)`, plain Rust around `Sql::backup`. The copy is as long as the source, as SQLite's is, with the same log and kind; it has its name once it is whole. If the source is made longer or compacted meanwhile
the snapshot is gone, and the copy begins anew; that time growth and `compact` wait for it, or a fast writer would never let it finish.

## Compaction

A file never gets shorter by itself: pages freed are used again. `compact(path)` opens the file, which locks it, and fails if it is in use. It makes the whole copy as
`path-unfinished`, renames it over `path` and flushes the directory, and only then lets go of the old file. So a crash at any point leaves one of two whole databases with the same
contents under the name; `path-unfinished` may be left over, and the next `compact` or backup to that name uses it up. So no file of anybody's should have such a name. Whoever opened the old file by its name at
the wrong moment finds it locked, or then no longer under its name, and is refused. If the copy is not smaller the file stays. It needs room on the drive for both.

**While the program goes on using it** (`db_guard::file::SqlFile::compact`, and `compact_with` for a longer log after `TooBig`): the same, inside `Sql::reopen`, so sessions and clones stay good and their calls wait, as in SQLite's `VACUUM`: 4 to 10 us for a short row, 35 for one of a KiB, 440 for one of
20 KiB, and half of that to find that there is nothing to gain; open transactions and readers end. The lock goes from file to file without a gap: the new one is locked since it was made. The copy is not opened again, it *is* the database that goes on (`SqlSnap::finish`: its tables are proved to be those of the
snapshot, and nobody can commit between). *If `replace` fails,* the rename may have happened and only the flush after it failed. To go on with the old file then would put commits into a file without a name; to go on with the new one before the name is
durable would lose them in a power cut. So `Held::settle` asks which file has the name and flushes; until it answers the database is closed, and `SqlFile::again` asks once more. `model.rs` visits that with errors at up to four calls, beside others that open, create and compact.

The new file has the old one's mode, owner and group before anything is in it, or there is no compaction; a backup has the mode, and belongs to who makes it. Of a file with several hard links only the one name gets the new file: the others keep the
old one, which is another database from then on.

The new file has room for an eighth more and a MiB; `FileDisk::grow` adds more.

## Measured

`cargo run --release -p db-cli --example copies`: pages of 4 KiB up to the last one in use, in the source and in the copy; what the entries would take without any
room between them; the speed of the copy, on the shared machine this was written on, 1000 entries a step.

| source | pages | copy | entries | MiB/s |
|---|---|---|---|---|
| 200,000 of 100 bytes, in order | 7519 | 7519 | 5517 | 15 |
| the same, in any order | 8131 | 7519 | 5517 | 15 |
| the same, then 9 of 10 deleted | 8114 | 756 | 551 | 12-16 |
| 50,000 of 900 bytes, in any order | 17387 | 16914 | 11145 | 22-25 |
| 5,000 of 10,000 bytes, in any order | 15172 | 15170 | 12222 | 44-45 |

Entries of a copy come in key order. A tree that cuts each full page in the middle would leave all of them half full, and copies were a third larger than a source filled in any
order; so the tree cuts at the end when the new entry is the last (`btree/design.md`, 15).

## Tested

`db/cli/tests/backup.rs`: a copy while others write, compared entry by entry with the snapshot; power cuts of the new device at 60 random points; a device or a log too
small; reads of the source that fail; a file copied while another thread writes it; a file smaller after deletes; a backup of tables and an index while rows are deleted. `db/cli/tests/shell.rs`: the two commands.
`db/guard/tests/backup.rs`: copies beside four writers that keep a sum, on a source with slow flushes and a cache of 32 pages, each compared with a scan by the same handle; a source whose reads fail, whose flush
fails, whose device panics; a copy whose device is too small or fails. The crash points of
`compact` between its calls on files are visited by `db/disk-file/src/model.rs`. `db/guard/tests/file_compact.rs`: compaction in use, fifteen times beside four writers, one of them lazy; a longer and a shorter log; a file that was moved; a link.
