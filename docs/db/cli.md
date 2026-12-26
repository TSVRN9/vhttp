# The shell (`db/cli`, `dbsh`)

`cargo build --release -p db-cli`, then `target/release/dbsh FILE`. Plain Rust on `dbkv::session::Sql`; nothing proved rests on it.
The SQL is that of `query/semantics.md`; statements end with a semicolon.

- `dbsh FILE 'SQL; SQL' ..` runs texts; without them it reads standard input, with a prompt at a terminal. The database is made if it
  is not there, under the name `FILE-unfinished` until it is whole.
- `--log-mib N`, `--pages-mib N`: sizes of a new database (4 and 64), written out in full. The log's bounds one
  transaction, about 250 changed pages a MiB (215 with `--one-flush`), and only `.compact N` changes it, to N MiB. `--grow-mib N` adds room for pages when a commit has said `Full`.
- `--one-flush`: a new database whose commits take one flush and not two. A drive that loses a write it said was done can then take away unnoticed all commits since the last checkpoint, which are up to as many as the log holds, and opening writes the whole log
  (`pager/interface.md`). The file remembers it, and so do its backups.
- `--mode list|quote|table`: `list` is the `sqlite3` shell's default (`|` between values, NULL as nothing), `quote` writes SQL literals, `table`
  has names and is the default at a terminal.
- `--check`: read every page in use before anything else, and refuse the file if one is damaged. Without it a damaged page is an error when a statement reads it, and opening takes the time
  the log needs, not the file. That is the default because the shell makes its files itself.
- `--adopt`: the file comes from elsewhere. It is taken only if it is whole and holds tables and nothing else (`Sql::adopt`); this reads all of it and needs room for a second file beside it.
- `--stats` or `.stats on`: after each statement its time and the calls on the device, by part of the file.
- `.conn N`: another connection, with a transaction of its own, so conflicts can be tried by hand. `.open` closes and opens again, which
  is what an `Io` error asks for.
- `.backup FILE`: what is committed now, as a new database `FILE`, which must not exist. Open transactions go on. `.compact`: the file
  is replaced by a copy with little room to spare, if that is smaller; open transactions end. Both are in `kvdb/backup.md`.
- `.check`: reads every page in use from the drive, while all else goes on as it is, and names the damaged ones (an error, so the status is 1); `ok` if there is none.
  Pages that only the log has so far are not read, and it says how many.
- Answers go to standard output, errors to standard error. The status is 0, or 1 if a statement failed (`--bail` stops at the first), or 2 if
  the database could not be opened.

Decisions:

- **It decides nothing about SQL.** It finds where a statement ends, by the lexer's rules for quotes and comments, and hands the text to
  `Sql::run`.
- **A file that does not begin as a database does is refused before `Sql::open` sees it.** `open` takes any bytes but may write to them
  (`pager/interface.md`, "Opening any file"), and the name may be of somebody's notes. What is in a database is
  not looked at without `--adopt`: `Sql::open` has the precondition that the file holds tables.
- **`Shell` is generic in the devices**, so the stress run drives the same code on devices that lose power.
- **A file made for keys and values is refused**, by a byte in block 0 that says who made it (`dbpager::duo::made_for`), not what it holds. `--adopt` takes it if it holds tables; the byte stays, so that is needed each time. `.backup`
  from there makes a file for tables.
- `.schema` prints the statements that make the tables and indexes. No statement reads the catalogue, so it reads the entries of a snapshot (`db_cli::adopt::schemas`). A table comes after those that its foreign keys name; a CHECK is written as it is stored, so `BETWEEN` and `IN` come out as comparisons.
