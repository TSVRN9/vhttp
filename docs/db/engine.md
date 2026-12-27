# The engine: what is left, by `phase-db-engine`

Judged as someone choosing a database would. In this order; each line is true when it says *done*.

| what | state |
|---|---|
| reads of many threads at once (`kvdb/threads.md`, "Reads side by side") | *done* |
| reads while a commit flushes: the device is lent out of the database for the flush, the rest answers from memory; commits of many threads share flushes (`kvdb/threads.md`) | *done* |
| commits and loads: whole ranges instead of single bytes, the checksum by eight bytes (`disk/src/crc.rs`); a load takes 10 us an entry, was 18 | *done* |
| the page cache in 16 parts, as large as `set_cache` says | *done* |
| online backup, also from many threads beside readers and writers; compaction of a file, closed or in use, also with another length of log (`SqlFile::compact`, `kvdb/backup.md`) | *done* |
| space: no page is ever lost, and `Full` only when all pages but what the transaction may need hold 490 bytes each (`dbkv::db::lemma_space`, `dbtree::space`) | *done*; that need is a worst case, far above what is taken |
| opening bounded by the log, not by the file: 11 ms for 20000 rows, was 81 (`disk/design.md`, `Sql::open`) | *done* |
| an online check in steps (`Sql::check`), damage named by page and kind; block 0 says whether a file holds tables or keys and values (`pager/interface.md`) | *done*; no version number for the user, which a table of their own does better |
| log records that hold what changed in a page, not all of it (`pager/interface.md`): a commit of one row writes 15 KiB, was 28; SQLite 9 | *done* |
| the log is emptied during a flush, outside the lock (`kvdb/threads.md`) | *done* |
| one flush a commit without a new premise (below) | *done*: `create_as(.., Flushes::One)`, `dbsh --one-flush`. Two stays the default, since with one a lost write of the log can take the commits since the last checkpoint unnoticed (`pager/interface.md`) |
| SQL from many threads: snapshots that read beside each other and beside whoever writes (`kvdb/threads.md`, "SQL") | *done* |
| SQL commits that share flushes, and flush while others read; `Told::safe` says what no crash takes back (`kvdb/threads.md`, "SQL") | *done* |
| a full or failed database goes on without a restart of the program, with its sessions (`db_guard::sql::Sql::reopen`) | *done* |
| a file that grows by itself, and is made, opened and refused in one place (`db_guard::file::SqlFile`) | *done*, and attacked (`reviews/file.md`) |
| a backup of a file in use in one call, and a transaction as a function that is run again when it must be (`SqlFile::backup_to`, `Session::transact`) | *done*, plain Rust, tested |
| throughput against SQLite, one thread and many (`bench.md`) | *done* |
| a file from anywhere as a SQL database, or a refusal (`dbkv::session::adopt`, below) | *done* |
| what a reader of `README.md` could believe that `dbkv::db::theorem` does not say (below) | *done* |

**State** (whoever picks this up): a commit with a line `Ready: <sha>` passed the gate on five seeds; what is after it may not have. Last: `9e9563584` (all crates).  Verify whole crates after a change to a trait of `dbspec::seams` or `db_txn::store`, not only the modules touched.

**Left, and why:**

- *A scan of a whole table takes 12 times SQLite's time* (0.3 us a row). No single part is large: about six small allocations and three copies a row, across the layers. To skip the columns that nobody asked for would save some 15 %; more needs rows that borrow from the page,
  through every contract from the tree to the evaluator.
- *One writer beside readers that never pause* gets half its commits or less (`bench.md`). It waits for the readers in the gate twice a commit.
- *Opening* writes the log's records anew, with one flush a commit the whole log: 5 to 90 ms at the default size.
- *A file with one flush a commit* could notice that the choice of slot was lost (`pager/interface.md`); it does not.
- *`db-guard`, `db-disk-file` and the shell are plain Rust*: tested, attacked, and the order of the file calls visited state by state, not proved.

## What the README says and no theorem said

Found by reading each sentence of `README.md` and asking which `ensures` it is:

- *"There after any crash, also after a crash while recovering"* was a theorem for keys and values only. Now `dbkv::sqllives::theorem_sql_lives` says it for SQL, and `example::sql_three_lives` runs through it.
- *BEGIN, ROLLBACK and a statement inside a transaction commit nothing*: `Sql::answered` said that the tables stay, not that the log gets no new transaction, one that changes nothing for example. It says so now.
- *"On the drive when `run` returns"*, for a statement outside BEGIN and COMMIT: `run` said that its `Ok` changed the tables, not that the device had not failed, nor that the statement joined the log. Both are in
  `Sql::answered` now, and `Sql::one_more` says that a call commits one transaction at most, after all others.
- *"What was deleted leaves no page lost"* and how much fits: `lemma_space`, tied to the size of the file by its header (`sized`).
- Said by no theorem, and said so in the README: that `Full` is not said too early in practice, that a full database can be emptied, time, what `db-guard`, the backup's file handling and the shell do.

- *"`run` returns when all that its answer rests on is on the drive"*: false after a lazy BEGIN, found by a review of the threads and fixed. `sync` and `depart` promised that everything in the log they returned was safe,
  not that this log had what was committed before. No theorem spoke of a crash while a shared flush is out. All three are contracts now (`kvdb/threads.md`, "SQL").
- Said by no contract, and said so in the README now: that a `Reader` answers at all, and does not say `Closed` or `ReadOnly` to a good SELECT; that `end` ends anything. `Closed` depends on who else has the handle; for `ReadOnly` the map of a statement
  (`db_query::map`) would have to say which calls it got, for a mistake that any test would show.

## A SQL file that nobody vouches for

`Sql::open` requires that the file holds tables, which plain Rust cannot be made to keep. A verified check of the layout would need a decoder of schemas, rows and index entries proved right on any bytes, and
each clause of `table_wf` checked. Instead: a reader that nobody trusts turns the entries into ordinary statements, a new database (the model) runs them, and `Sql::adopt` compares both entry by entry, each way.
The model holds tables because every `Sql` does, so the file does too if they are equal. That is some 100 lines of proof, and stays right when the layout changes. It works because the layout is canonical
(`rel::lemma_same_map`): the same tables are the same entries, whatever statements led to them. The price is time and a second file. Opening one's own files stays as fast as it is.

## One flush a commit, on the premises there are

`disk/design.md` says that one flush needs trust in checksums. It does not, if a byte can say by itself that it is new: write 7 bits in each byte and let the eighth be the
phase, which changes each time a place in the log is written again. After a crash each byte is old or new (premise 2), so a record is whole exactly if every byte has the new phase. Price: 7/6 of the
bytes; a place must be known to hold the old phase before it is written, so what lies behind the log's end after a crash is cleaned ahead. Built and proved: `db_disk::ring` with
`mark` (the block code) and `lane` (the format). A database says at `create` which log it has, and keeps it (`pager/interface.md`, "One flush a commit, or two").

**Damage that looks like a tear.** Damage of 4 bytes (premise 4) can turn the phase of a durable byte. If all bytes with the wrong phase in a block lie within 4, it may be either, and the block must be
repaired: refusing it would refuse what a crash may leave, dropping it would lose a commit silently. If they lie further apart it is a tear, and the log ends there. The repair needs no odds:

- Split a block's bytes into four classes by position mod 4. A tear within 4 bytes, and damage, each touch a class at most once.
- Keep for each class three plain sums over its lines `i` from 1: of `b_i`, `i * b_i` and `i * i * b_i`, six 7-bit digits each, 72 bytes a block, in the same classes. The first gives back a missing byte. Then the
  block is encoded again, and must be what was read wherever the phase is right.
- Any two contents differ in 4 bytes of some class, digits included (`mark::lemma_far`). So no order of the bytes in the block matters.
- *Two sums, as first planned, make it 3 bytes, enough for the decoder but not for `open`.* A block read as whole may lack bytes in two places, one torn and one that damage hid. `open` writes the block back. If a crash could also leave a
  third byte of another content there, then written back in part it would be neither. That no such byte exists follows from "every image recovers" only with 4.
- No CRC is needed.

So for a block `y` written over a block `o` of the other phase, whatever mixture `x` a crash left and whatever is read near `x`, the decoder says one of three things. *Whole*: then the content is `y`'s. *Torn*: then `x` is not `y`.
*Damaged*: then the device damaged something.

**A ring.** The log lies in one ring of blocks, each written once a pass; the phase is the parity of the pass, so nothing has to be kept for each block. A block has its place and its log's generation in its content. Opening
reads from where the log starts while blocks are whole and of its generation, and ends at the last one that ends a commit. A new log (`turn`) is written behind the old one. A log takes at most half of the ring, so it always fits.

**Where the log starts** is in one of two slots, and block 0 says which, in three copies of one byte. *Two copies of a header, the later one counting, do not work*: after a crash in the middle of writing one, it holds bytes of both phases, and
whatever is written there next mixes with bytes of its own phase, so a second crash can leave a block that nobody wrote. A slot that does not count may hold anything. A single byte is not torn.

**Opening** writes back the slot and the choice, flushes, writes back the log, flushes, ends the log with one block of the old phase, flushes, writes all other blocks of the ring, flushes. *It cannot leave out those that read as wholly old*: a
block in flight at a crash may read as old now and as new later (`loose`), and nobody knows how long the last batch was. The block at the end goes alone, so that no crash joins what lies behind to the log.

**What it cannot do.** A drive that loses the write of the last commit and says nothing leaves exactly what a crash before that write leaves. With two flushes the mirrors notice that (`Vol::lemma_lost`); with
one nothing can. So it does not replace the log there is, which would weaken a theorem: it is a choice at `create`. With many threads, flushes shared by commits gain more, and that is done.
A write lost further back ends the log there too, and the ring does not notice, though it could: if each block said where its batch began, a block found behind the end whose batch began later would prove it.
And if the write that changes the choice of slot is lost, the log from before that `turn` is found, as long as nothing is written over it, and the
commits since are gone in silence. A drive that keeps premises 1 and 2 never shows either: after a sync every crash leaves the last state (`Ring::lemma_quiet`, `Vol::lemma_durable`). To notice the lost choice, `open` could look
behind the end: a whole batch of the next generation there, with another behind it, is what no crash leaves, since the second is written only after the choice is durable. That must become part of what is known of every image
(`lane::sound`), and hold while `open` writes. Not done.

**Costs**, in blocks written and flushes, on 2002 blocks: a commit of 100 bytes 1 and 1 (the journal 3 and 2), of 40,000 bytes 12 and 1 (12 and 2), of 400,000 bytes 114 and 1 (101 and 2); a turn to one small record 3 and 2 (6 and 3); an
open 2001 and 4, all of the ring (the journal, twice its log: 119 and 5); `create` 2000 and 1 (4 and 2). A log has as many blocks as one of the journal on as long a part, of 3509 bytes and not 4076.
