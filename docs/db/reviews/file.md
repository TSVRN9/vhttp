# `SqlFile`, attacked

By a reviewer who had not written it, on 6bcf29a4: `db_guard::file`, `reopen` after its last review, `compact_with`. All of this is plain Rust: tests and this review are what there is.
The tests are `db/guard/tests/{file_harder,sql_harder}.rs` and `db/cli/tests/compact.rs`.

| | finding | answer |
|---|---|---|
| N1 | **An acknowledged commit was lost** when two created the same file at once and a cut-off creation had left its temporary file: one removed the other's file by name, or published it | *Fixed.* `FileDisk::draft`: only who has locked the file that has the temporary name may write it, publish it or take the name away. 1200 rounds of 4 threads lose nothing |
| N2 | A file renamed or deleted while open was closed by the first `Full`, for good | *Fixed.* `Held` keeps the file open and locked; it grows wherever it is |
| N3 | At `Growth::most` each `Full` ended everybody's transactions and readers | *Fixed.* The file is made longer while the database is open; only after that it is closed for a moment |
| N4 | Growth hid `Reopened::Short`: `sync` said `Ok` for a lazy commit that was gone | *Fixed.* `SqlFile::sync` says `Io` once to each clone |
| N5 | Growth on a full drive took all that was left | *Fixed.* The file is cut to its old length |
| N6 | After a crash inside `publish` both names were one file, and `compact` and `adopt` said "in use" for ever | *Fixed.* `file::disk` takes the second name away |
| N7 | A database that somebody had called `X-new` was deleted when `X` was created | *Said.* The name is `X-unfinished` now, and `backup.md` says that it is not for others. A whole but unpublished file cannot be told from a database |
| N8 | `set_cache` was forgotten at each growth | *Fixed* |
| N9 | The file grows for a statement that is `TooBig` afterwards | *Said* in `Session`. It ends |
| N10 | A ROLLBACK waited for others' commits | *Fixed* |
| N11 | A session that lost nothing got an `Io` after a `Short` | *Fixed* |
| N12 | `open` of a pipe never returned; wrong words for a file in use, one that exists and a device that failed | *Fixed* |

## Second round, on 4e2af156

The fixes, attacked by the same reviewer. `db/guard/tests/{file_meet,sql_owes}.rs`, `db/disk-file/tests/writeback.rs`.

| | finding | answer |
|---|---|---|
| N13 | **The whole database was lost**, by the fix of N2: `again` during a growth counted blocks of zeros that the growth, on a full drive, then cut off | *Fixed.* `Held::open` and `Held::grow` exclude each other |
| N14 | A `Draft` whose last flush of the directory failed removed a name that was another's by then: N1 again | *Fixed.* A draft takes the name away only from its own file |
| N15 | `compact` put its copy in the place of a database that it had never opened, if somebody had moved files meanwhile. Older than all this | *Fixed* but for the moment between the look and the rename |
| N16 | `owes` was forgotten after a `run_lazy` that said `Closed`; a `sync` during a `reopen` said `Ok` too early | *Fixed.* What is lost is written down before anybody can use the new database, in `Sql` itself |
| N17 | A creation without room left its file, and a full drive | *Fixed* |
| N18 | One loss was told by `again` and by `sync` | *Fixed.* Who hears `Short` hears no `Io` for it |

A write-back that really fails (ext2 on a loop device whose drive is full) is told to whoever must hear it, in each order of `flush`, `grow`, drop and `Held::open`, and the lost block never comes from the cache.

## What the model found

Both reviewers' lists of what they had not checked named crashes between two file calls. `db/disk-file/src/model.rs` visits them all (`disk/interface.md`, "Names"), and found two faults that nobody had seen:

| | finding | answer |
|---|---|---|
| N19 | **An acknowledged commit was lost**: a creation or a `compact` died after it gave the file its name and before that was durable; another opened the file and committed; then the power failed, and the name went | *Fixed.* `open` flushes the directory |
| N20 | A draft left by a cut-off `publish` was filled with zeros while the removal of the database, the same file, was not durable: after a power cut the database was there again, all zeros | *Fixed.* The directory is flushed before a draft is written, not after |

Found sound: the rule for what `run` says in an open transaction (1900 answers, each compared with what a crash at that moment leaves), no statement run twice, 72 kills while creating, filling and growing, 60 during `.compact`.
Not checked: power loss on a real drive, write-back that fails on other file systems than ext2, network file systems, systems other than Linux.
