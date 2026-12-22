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

Found sound: the rule for what `run` says in an open transaction (1900 answers, each compared with what a crash at that moment leaves), no statement run twice, 72 kills while creating, filling and growing, 60 during `.compact`.
Not checked: power loss on a real drive, network file systems, systems other than Linux.
