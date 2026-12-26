# The database

An embedded database in one file: keys and values with serializable transactions, and a subset of SQL on top, written in Rust and
verified with [Verus](https://github.com/verus-lang/verus). There is no server, and no `unsafe` but one call of the operating system in the file layer. It is young: nobody has run it in production,
and its limits are listed below.

## From Rust

`dbkv` (`db/kvdb`) is the database, `db-disk-file` (`db/disk-file`) the file under it, `db-query` (`db/query`) has the values. `cargo test -p dbkv` compiles
and runs the program below as it stands here.

For a program with threads, and a file that grows by itself, take `db_guard::file::SqlFile` (`db/guard`); `db/guard/examples/accounts.rs` is a whole program. The one below uses the verified handle alone, on one thread.

```rust
use db_disk_file::{Draft, FileDisk};
use db_query::exec::Out;
use db_query::val::{Val, Value};
use dbkv::session::{Fail, Sql};
use dbspec::seams::DbError;

fn text(s: &str) -> Value {
    Val::Text(s.as_bytes().to_vec())
}

/// Runs one statement on connection `c`.
fn run(db: &mut Sql<FileDisk>, c: usize, sql: &str, params: Vec<Value>) -> Result<Out, String> {
    db.run(c, sql.as_bytes(), &params).map_err(|e| match e {
        Fail::Sql(_) => "the statement is wrong, or its data refuses it".into(),
        Fail::Store(DbError::Conflict) => "conflict".into(),
        Fail::Store(DbError::Full) => "no room: close the database, make the file longer, open it again".into(),
        Fail::Store(e) => format!("the store: {e:?}"),
        Fail::Limit => "the transaction would keep more than it may".into(),
        Fail::RolledBack => "an earlier error ended this transaction: send ROLLBACK".into(),
        Fail::Closed => "the device failed earlier: open the database again".into(),
        Fail::NoConn => "no such connection".into(),
    })
}

/// Moves `n` from one account to another. `false`: there is not enough.
fn pay(db: &mut Sql<FileDisk>, c: usize, from: &str, to: &str, n: i64) -> Result<bool, String> {
    loop {
        run(db, c, "BEGIN", vec![])?;
        let found = run(db, c, "SELECT balance FROM account WHERE name = $1", vec![text(from)])?;
        let enough = matches!(&found, Out::Rows(_, rows) if matches!(rows[..], [ref r] if matches!(r[0], Val::Int(b) if b >= n)));
        if !enough {
            run(db, c, "ROLLBACK", vec![])?;
            return Ok(false);
        }
        run(db, c, "UPDATE account SET balance = balance - $1 WHERE name = $2", vec![Val::Int(n), text(from)])?;
        run(db, c, "UPDATE account SET balance = balance + $1 WHERE name = $2", vec![Val::Int(n), text(to)])?;
        match run(db, c, "COMMIT", vec![]) {
            // on the drive, whole
            Ok(_) => return Ok(true),
            // somebody else changed what this transaction was told: nothing of it happened, so do it again
            Err(e) if e == "conflict" => continue,
            Err(e) => return Err(e),
        }
    }
}

fn main() -> Result<(), String> {
    let dir = std::env::temp_dir().join(format!("dbkv-readme-{}", std::process::id()));
    std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
    let path = dir.join("bank.db");

    // A file of 2000 blocks of 4 KiB, 200 of them for the log. It gets its name when it is whole.
    let (draft, file) = Draft::new(&path, 2000).map_err(|e| e.to_string())?;
    let mut db = Sql::create(file, 200).map_err(|e| format!("{e:?}"))?;
    draft.publish().map_err(|e| e.to_string())?;

    let c = db.connect();
    run(&mut db, c, "CREATE TABLE account (name TEXT PRIMARY KEY, balance INT NOT NULL)", vec![])?;
    run(&mut db, c, "INSERT INTO account VALUES ('ann', 100), ('bob', 20)", vec![])?;
    assert!(pay(&mut db, c, "ann", "bob", 70)?);
    assert!(!pay(&mut db, c, "ann", "bob", 70)?);
    drop(db);

    // Later, or after a crash.
    let file = FileDisk::open(&path).map_err(|e| e.to_string())?;
    let mut db = Sql::open(file).map_err(|e| format!("{:?}", e.why))?;
    let c = db.connect();
    let Out::Rows(_, rows) = run(&mut db, c, "SELECT name, balance FROM account", vec![])? else { panic!() };
    let rows: Vec<_> = rows.iter().map(|r| match &r[..] {
        [Val::Text(n), Val::Int(b)] => (String::from_utf8_lossy(n).into_owned(), *b),
        _ => panic!(),
    }).collect();
    assert_eq!(rows, [("ann".to_string(), 30), ("bob".to_string(), 90)]);

    drop(db);
    std::fs::remove_dir_all(&dir).map_err(|e| e.to_string())
}
```

- **Connections** are numbers. Each has at most one transaction open. A `session::Sql` is for one thread.
- **A statement outside BEGIN and COMMIT** is a transaction by itself, on the drive when `run` returns.
- **An error of SQL** changes nothing, and an open transaction goes on. An error of the store ends the transaction.
- **A conflict** is met by running the transaction again, as `pay` does; with threads, `Session::transact(|t| ..)` does it: BEGIN, your function, COMMIT; again from the start if others were faster or the file was made longer; rolled back if the function returns an `Err` or
  panics; and an error that ended the transaction cannot be taken for success. The function should do nothing outside of the database that must not happen twice. `Db::transact` is the same for keys and values. A transaction that wrote nothing never has one.
- **What a transaction keeps.** It holds its statements and a copy of their answers in memory until it ends, 64 MiB at most; `Sql::set_limit` sets another
  limit. A transaction that only read may go on reading past the limit and then keeps nothing. One that has written, or writes after that, gets
  `Fail::Limit` and is rolled back. A limit of 0 is for a transaction that only reads. Send ROLLBACK or COMMIT when done.
- **A longer file.** After `Full` delete something, or: drop the database, `FileDisk::grow(&path, blocks)`, open again. `db_guard::file::SqlFile` does it by itself.
- **The short way, with threads:** `db_guard::file::SqlFile::open_or_create(path, size, growth)`. It makes the file whole or not at all, refuses one that is in use, damaged or something else, and makes it longer when it is full, up to a limit; a statement
  outside of BEGIN and COMMIT is then run again and nobody notices, open transactions are rolled back and can be run again, and a `reader` says `Closed` and is taken anew. `again(turn)` opens it after `Io`. `compact` makes the file as short as its contents allow, and `compact_with(log)` gives it a longer log after `TooBig`; both while the program goes on, whose calls wait meanwhile. All else is as in the next points.
- **A backup while the database is in use:** `dbkv::copy` (keys and values) and `dbkv::session::copy` (SQL) copy a snapshot in steps, with other
  transactions between them, and `backup` of `db_guard::Db` and `db_guard::sql::Sql` beside other threads; `SqlFile::backup_to(path)` does it for a file in use, `db_cli::backup` for one that is not, and `compact` puts a small copy in the place of a file. The copy is proved to be the snapshot, what
  is around it is tested: `kvdb/backup.md`.
- **Commits with one flush instead of two:** `create_as(.., Flushes::One)` of `Sql`, `Database` and `SqlFile`, or `dbsh --one-flush`, when the file is made and for as long as it lives. A commit takes 0.5 to 0.75 of the time, half of it
  where a flush is slow (`bench.md`). All guarantees below stay on the premises below. What goes is a help beyond them: if the drive loses one write of the log though it said it was flushed, a file with two flushes still has all commits or is refused; one
  with one flush may be refused too, but may also open without the commits since that write, or since the last checkpoint, and say nothing. Opening it writes the whole log.
- **Memory for pages:** 8 MiB, or what `set_cache(pages)` or `dbsh --cache-mib` says, and the pages that are in the log, at most as many as it has blocks. What `commit_lazy` or `run_lazy` left waiting for a `sync` is there twice, so at worst twice the log.
- **After `Io`** the database is dead. Open it again to see whether the last commit is in it: it is there whole or not at all.
- **SQL from many threads:** `db_guard::sql::Sql`. Each thread takes a `session`, whose `run` is the one above, or a `reader`: a snapshot for any number of statements that only read, with every commit that
  anybody was told of before. Readers run side by side and beside whoever writes, however long a SELECT takes, and go on while a COMMIT flushes, as long as what they read is in memory; the statements of
  sessions wait for the flush. Commits made at the same time share flushes. `run` returns when all that its answer rests on is on the drive; `run_lazy` does not wait, and `sync` does it later. That the
  answers are right, that all threads together are serializable, and that nothing a landed flush has covered is lost again, is proved (`dbkv::session::many`). The wrapper, which waits for the right flush,
  makes threads sleep and gives handles back, is plain Rust and tested (`kvdb/threads.md`).
- **When it is full or its device failed, with many threads:** `db_guard::sql::Sql::reopen(open)` flushes and closes the database, calls `open`, which may make the file longer before it opens it, and goes on: sessions and clones stay good,
  their calls wait meanwhile, and a transaction that was open is known to be gone (`RolledBack` until ROLLBACK). It says `Short` if that last flush failed: what `run_lazy` committed and nobody synced may then be gone, and the sessions that
  did it get one `Io`. If many threads see the same failure, let them call `reopen_since(turn, open)`: one opens it.
- **Keys and values without SQL:** `dbkv::api`, and from many threads `db_guard::Db`: there reads run also while a commit flushes, and commits share flushes.
- **By hand:** `cargo run --release -p db-cli --bin dbsh -- FILE` (`cli.md`). The SQL itself: `query/semantics.md`.

## What is guaranteed

Proved for the code that runs, by Verus, from the premises below:

- **Serializable.** The transactions that committed give the answers and the final contents that they would give one after the other, each after those that had
  committed before it began. No anomaly is left to the application.
- **Durable and whole.** What a COMMIT that returned `Ok` wrote is there after any crash, also after a crash while recovering from a crash. A transaction
  that had not committed leaves nothing. One whose COMMIT was cut short is there whole or not at all. So the tables are at any time what the transactions kept since
  `Sql::create`, over all crashes and opens, lead to, one after the other, and each gives the answers its client got (`dbkv::sqllives::theorem_sql_lives`; for keys and values
  `dbkv::lives::theorem_lives`).
- **The right answer.** Each statement does what `query/semantics.md` and `db/query/src/sem.rs` say, on the data its transaction sees: the same
  rows in the same order, or the same error. The indexes and the plan show in no answer.
- **Errors mean what they say.** `Conflict`: the transaction wrote, and one of its answers would now be another. `Full`: there were no more free pages than the
  transaction may need, or 2^64 transactions were made. `TooBig`: a statement, which is one of
  the transaction's, would make an entry (a row, a schema, a key of an index) longer than the store takes, or the whole transaction does not fit the log, of which it needs a block of 4 KiB for each page it changes or frees (a seventh more with one flush a commit): `db_cli::backup::compact_with` (`.compact N` in the shell) and `SqlFile::compact_with` make the file anew with a longer one. `Limit`: it has written
  and would keep more than the limit. `Io`, `Read` and `Corrupt`: only if the device may fail; the last two name the page or table.
- **Space comes back.** What was deleted or replaced leaves pages at worst thinly filled, never lost, however long the database has been in use: of the file's pages (all
  blocks but the header, the log, twice, and four in 512 for tables) at most one is in use for each 490 bytes of what is stored now, and one more. Stored are entries, keys and values in their encoded
  form, a row and each of its index entries for itself, 5 bytes more counted for each (`Sql::lemma_space`, `dbkv::db::lemma_space`). A page holds 4088 bytes, so this is the
  worst case; usually it is more than half full. The file itself gets shorter only by `compact`, of a file nobody has open, or in use by `SqlFile::compact`.
- **`Full` is said early to a large transaction.** Before a COMMIT there must be as many free pages as it could change at worst, about 5 for each level of the tree and entry written.
  In practice one of 200 rows filled a file as far as single rows did, but no contract says so. A full database can be emptied by DELETE (tested).
- **Known work.** How many entries a statement reads and writes and how many rows it compares is bounded by a formula of its text and the data (`dbkv::text::costs`).
  A COMMIT runs each statement once more at most, only if the transaction wrote, and never a third time.
- **No panic, no endless loop** (memory that runs out ends the process, which counts as a crash), and any file at all can be given to `dbkv::db::open` or `dbkv::api::open`: the answer is a whole database or an error.

## On which premises

`TRUSTED.md` has them in full. In short:

- **The drive.** What was flushed stays (if a drive breaks that for one block, an old page is refused rather than returned: `disk/design.md`; the log of a file with one flush a commit does not always notice: `pager/interface.md`). A crash leaves of each byte written since the last flush an old or a new value, in any mixture, and all other bytes alone. A read
  gives back what is there or fails, except for damage of up to 4 bytes in a row in a block, which is noticed. Not assumed: that a block is written in one piece, or in order.
- **Nobody else writes the file** while it is open. `db-disk-file` locks it, so a second program that uses `db-disk-file` is refused; one that ignores locks (`cp`, an editor, another library) is not.
- **`db-disk-file`** does with the file what its contract says. It is plain Rust, about reading, writing and flushing.
- **Verus, the Rust compiler, the processor and the memory** work, and the specifications say what you want. `TRUSTED.md` lists which to read.

What else the owner may have to add to that list is in `open-questions.md`.

## What is not guaranteed

- **A lost write in a file with one flush a commit** (`Flushes::One`, not the default): commits may be gone without a word, as above.
- **Everything old at once.** In a file with two flushes, one old or lost block is noticed, but if the drive returns the whole file as it was some time ago, that is a database, of then
  (`open-questions.md`, 4).
- **That an open finds damage.** `Sql::open` takes the time the log needs, not the file, and looks at no page; a damaged one is `Read` or `Corrupt` when a statement reads it.
  `Sql::check` (`.check` in the shell) reads the pages of an open database and names the damaged ones. `Sql::open_checked` reads and rewrites every page first. `dbkv::api::Database::open` does so too, `open_own` does not.
- **`Sql::open` on a file that another program made** or that holds keys and values without tables: it does not look, and what it then answers means nothing. Use it on files that
  `Sql::create` made. (Block 0 says what a file was made for, `dbpager::duo::made_for`, and `dbsh` refuses one for keys and values; but a file can lie.) For any other there is `db_cli::adopt::adopt` (`dbsh --adopt`): it makes the same tables anew in a second file, and `Sql::adopt` takes the first only if it holds the same
  entries. What it takes is proved to hold tables; that it takes every file that does is tested.
- **Time.** The bounds count entries, not pages or seconds. A
  transaction can conflict again and again.
- **Memory** besides what a transaction keeps for its COMMIT: the rows of one answer and of a sort are held in memory, and so is what was changed since the oldest open
  transaction began.
- **That a call that refuses had to.** What an answer says is proved, and so is the cause of each error of a store and of a statement. But that a `reader` which says `Closed` or `ReadOnly` was closed, or was asked to write, is only tested, and so is
  that a `session` which says `Closed` was; and that `end` gives back what a reader held.
- **What becomes of files when several programs create, open and compact one at once** is not proved but visited: the code runs on a model of the file system in every order of the calls of up to three processes, with a kill or a power cut
  between any two, and for two also with a call that fails (`db/disk-file/src/model.rs`). A program that ignores the locks is no part of that: `compact` looks whether the file still has its name, and a file moved there a moment later is overwritten.
- **`db-guard`**, `dbsh` and what gives a backup its size and name are plain Rust around the verified calls.

## More

`architecture.md`: the layers, the decisions and their reasons. `reviews/`: what others found when they tried to break it, with `reviews/answers.md`. `bench.md`: how
fast it is. `stress.md`: the comparison with SQLite under power cuts.
