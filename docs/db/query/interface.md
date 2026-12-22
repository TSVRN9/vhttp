# Query layer: interface

Crate `db/query`. Verus-checked, no trusted item of its own (no `assume`, `admit`,
`external_body`, `assume_specification`), depends on `vstd` only. What statements mean: `semantics.md`.

## What it gives

All in `exec.rs`; `M: OrderedMap` is one open transaction.

| item | what it says |
|---|---|
| `execute(m, sql, params, Ghost(db)) -> Result<Out, DbErr<M::Error>>` | runs a text; needs `ready(*m, db)` |
| `execute_stmt(m, &Stmt, params, Ghost(db))` | the same for a tree from `parse_stmt::parse`: parse once, run often |
| | both of these also give a ghost `Work`, what a `Meter` around the map counted from zero, with `paid(no_work(), it, cost, result)` |
| `execute_on(m: &mut Meter<M>, &Stmt, ..)`, `execute_text_on` | the same on a map that counts: also `paid`, the work is within `cost::cost(stmt, params, db)` |
| `Session { map, db, bill }`, `empty`, `run(sql, params)` | the same with the ghost database kept inside, callable from plain Rust; `bill` is the `Work` of the last statement |
| `ready(m, db)` (`store.rs`) | `m.inv() && !m.failed() && stores(m.view(), db)` |
| `layout::stores(view, db)` | the map holds exactly the database `db`; `lemma_stores_empty`: the empty map, the empty one |
| `sem_text(sql, params, db)`, `sem::sem(stmt, params, db)` | the meaning: `Ok((db after, result))` or `Err(SqlErr)` |
| `blind::lemma_indexes_do_not_show` | only CREATE INDEX and DROP INDEX can tell which indexes there are, UNIQUE ones apart |
| `lemma_sem_wf` | a statement keeps `db_wf`: rows fit their schema, and keys and what is UNIQUE are unique |

The contract, `ran(m0, m1, db, meaning, result)`:

- `Ok(out)`: the meaning is `Ok((db2, out@))` and `ready(m1, db2)`.
- `Err(DbErr::Sql(e))`: the meaning is `Err(e)`, `m1.view() == m0.view()`, and the transaction can go on.
- `Err(DbErr::Store(e))`: the map failed (`m1.failed()`). Nothing is said of its content: abort the transaction.

In every case `m1.base() == m0.base()`.

The cost: `Meter::new(&mut m)`, `execute_on`, then `Meter::finish()` gives the map back and the count (`exec::execute_stmt` is just that, and has the same bound). `work()` is what was
spent, and `paid(before, after, cost, result)` bounds it, also when the map fails. `semantics.md`, "Cost", says what the numbers are.

BEGIN, COMMIT and ROLLBACK are parsed (`Stmt::Begin`, ..), and running them is the error `TxnControl`: whoever owns transactions
looks at the parsed statement first. The database `db` is a ghost: a layer that commits views keeps, next to each committed view,
the database it stores, and `stores` carries over because it speaks of the view only.

## What it needs from below: `map::OrderedMap`

One open transaction, seen as a `Map<Seq<u8>, Seq<u8>>` ordered lexicographically by byte (`val::bytes_cmp`: a proper
prefix comes first). Operations: `get`, `chunk` (the next entries of a range, at most so many), `put`, `delete`, and `seek`
(first entry at or after a key), which nothing here calls any more: it has no end, so what it passes over has no bound. The exact contract is the trait in `map.rs`; the points an implementer must know:

- `view` includes the transaction's own writes.
- A failed operation is final: `failed()` holds afterwards, the view is unspecified, and the transaction must be aborted.
  `failed()` holds only after an `Err`. Size limits, I/O errors and serialization conflicts are all failures.
- `base()` is whatever the implementer wants to say of the rest of the store; no operation changes it, failed or not.
- Reads take `&mut self` (read sets, cursors, caches) and leave `view` unchanged.
- A scan is a `cursor::Cursor`: `Cursor::new(from, to)`, then `next(m)` for each entry. It makes one `chunk` for a batch of
  entries (4 at first, then twice as many each time, 256 at most) and none while entries are at hand, so at most one for each
  `next`. It goes on by key and the map keeps nothing for it, so a caller may write behind it (`lemma_written`; DROP TABLE
  does). `store::next_row` is `next` with the row decoded. Give the cursor its end (`cap_exec` of the prefix all keys share,
  the upper bounds included): it reads ahead, but never past `to`.
- The check of a UNIQUE index is one `chunk` of one entry over exactly the keys that begin with the new row's columns.
- A serializable implementation must count the whole range that a `chunk` answers for as read, gaps included, or phantoms
  appear. That is `[from, next)`, or `[from, to)` when there is no `next`.
- The query layer owns the whole key space of the map it is given. An implementation that wants other data in the same
  store must put it behind its own prefix.
- `refmap::RefMap` is a verified in-memory implementation, for tests and to show that the contract is satisfiable.

## Checking

`db/query/check.sh 5` verifies the crate under 5 seeds at rlimit 4 (about 100 s on 4 CPUs); `check.sh 1 scan exec` only those
modules. `cargo test -p db-query`; `cargo build -p db-query --example shell && tests/sqlite_diff.py SHELL SEED COUNT` (from the
crate's directory) compares the semantics with SQLite's.
