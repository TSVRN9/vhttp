# Review of db/spec, the end-to-end statements and TRUSTED.md (at c4bf21cd)

`db/spec`, `db/pager`, `architecture.md` and `TRUSTED.md` are the lead's: nothing there is changed on this branch. Each finding says
what to change. Worst first.

## S1. The end-to-end theorem does not exist yet, and no statement covers two lives

`db_txn`'s theorem is about one `TxnDb` from `init()`. Run: `commit(t)` returns `Ok`; crash; `open` in a second process; crash in
that `open`; `open` again. That `t` is there in the third needs: (a) a crash image of the devices is in `hist().last()`;
(b) the next devices satisfy `crashes_to`; (c) the volume opened is one of those outcomes; (d) its map is `init()` of the
next life; (e) (a) to (c) again for each moment of `open`. (a) could not even be stated before T3 (`txn.md`). `architecture.md`
T3 says the chain follows; it is not written anywhere as a lemma.

Do: in `kvdb`, a sequence of lives `(h_i, init_i, state_i)`, each `init_(i+1)` left by a crash at some moment of life `i` or of
the opens between, and the theorem that every transaction synced in life `i` is in `init_(i+1)`.

## S2. `durable` and `atomic` hold of a record that says nothing

`durable(h, s)` is `h.len() > 0` and "every outcome in `h.last()` is `s`". Run: a `Kv` whose `hist()` is `seq![ISet::empty()]` for ever,
and which keeps its map in memory. `lemma_wf` holds, `atomic` holds, `TxnDb` over it satisfies its whole theorem, and a crash loses
everything. The trait cannot know about disks, but it can refuse an empty set, which no device state gives.

Do: add `h.last().contains(Some(s))` to `durable`, and to `atomic` that each new moment has an outcome. The pager gets both from
`lemma_cur_image`; `lift` keeps them. And `kvdb` must state `hist` as a function of the devices' traces, which T3 now permits.

## S3. A failed `open` has no clause

`Wal::open` and `PageStore::open` say on `Err` what a crash then leaves. `Duo::open` and `Vol::open` drop the devices and the clause.
Run: after a crash, `open` has rewritten some of the log's blocks and gets `EIO` on the next; it returns `Err(Io)`. The power
fails. Is the database still there? The layer below proved it, the pager does not say it, and T3 ("a crash during `open` recovers to
a state a crash before it could have") claims it.

Do: give `Vol::open` an `Err((DbError, L, P))` with the moments passed through and the same clause as on `Ok`.

## S4. Premises used but not in TRUSTED.md

Each is ruled out by the contract, or by `crashes_to`, and a reader of `TRUSTED.md` would not know:

1. **After a crash the contents are settled**: two reads of a byte that was in flight agree. A half-programmed flash page need not.
   `Media::cur` is one value, and `PageStore::open` flushes but does not rewrite, so the page file stands on this.
2. **A crash changes neither the size of the device nor which file has the name** (`crashes_to`: `post.may.len() == self.may.len()`).
3. **`crashes_to` itself**: the next process finds one of the contents the model allows. It is the `requires` that `history::recover`
   and T3 start from.
4. **Damage beyond premise 4 does not happen**, rather than being noticed: wider silent damage, a write lost after a good flush, one
   that went to another place, an old copy of a sector. "Nothing is assumed about checksums" is true and easily read as "all
   corruption is noticed". `disk.md` has the case that ends a log early without an error.
5. **The two files belong together.** Run: restore the page file from a backup and keep the log: the log's pages are
   applied to a file they were not made for. Nothing in either names the other.

Proposed text, to follow point 5 of "The disk":

> 6. **After a crash the device has the size and the names it had, and its contents are fixed**: one of those 1 to 3 allow, the same
>    at every read (up to 4). This is `Media::crashes_to`.
>
> So these are assumed not to happen, and are not promised to be noticed: silent damage wider than 4 bytes, a write lost or
> misplaced after a flush that succeeded, an old copy of a sector, bytes that read differently each time.

And under "The adapter", since `disk.md` D4 is fixed: "`open` drops the file's cached pages, so that a page whose write-back
failed is read from the drive; that `POSIX_FADV_DONTNEED` does so is trusted. The list is in `docs/db/reviews/disk.md`."

## S5. "Any file this database wrote" is not true during creation

"Files this database did not write" says the `requires` of `open` holds of any file this database wrote. Run: the power fails in
`Vol::create`: the log is zeros or half a head. No caller can tell, and `open` then has an unmet `requires`, so by the letter it
may do anything short of unsafe memory; in fact it returns `Corrupt`.

Do: say "any pair of files on which `create` returned"; in `kvdb`, create under a temporary name and use `FileDisk::publish`, log last.
Better: let `Vol::open` promise `Err` or a database for *every* image, as `Wal::open` does, and keep the `requires` for the crash
clause only.

## S6. T1 is stronger than what was proved, and at one point than what is true

"Between calls a crash recovers exactly `kv`" was not implied by `crash_consistent` (T1 in `txn.md`, fixed there: use
`lemma_crash_exact`). It is false after `commit_lazy` over a store that defers its flush. Do: "exactly `kv`, if every commit
was synced; else a state the serial order passed through no earlier than the last sync".

## S7. `db/pager` does not compile

`cargo build -p dbpager` fails (E0432): `vol.rs:8` imports `db_disk::log::chunks_len`, a spec function that a plain build erases.
Verus accepts the crate, so its proofs pass while no program can use it; `db/verify.sh` for all crates stops there.

Do: import it under `#[cfg(verus_only)]`, as `architecture.md` says, or with a `*`. Its proofs hold unchanged over this branch's `db-disk`.

## S8. Smaller

- `serial.rs` says "every commit is legal at the committed map of that moment"; read-only transactions are legal at their
  snapshot (`architecture.md` adopted this). `serial`, `serial_end` and `lemma_after_writes` have no user.
- `KvTxn` has no `seek`, so SQL on it reads to the end of the range for each row, the cost `Kv::seek` was added to avoid.
- `DbError` cannot say "a read failed, nothing changed" (T6 in `txn.md`).
- `Kv`'s reads may return `Err(Conflict)` or `Err(Full)` by the contract. Harmless, but callers must handle it.
- Not claimed anywhere, rightly said so: bounds on time, space, progress, or that a healthy disk never gives `Err`.

## Answers (lead, on the merged tree)

| finding | answer |
|---|---|
| S1 | **Proved.** `dbkv::lives::theorem_lives`: any number of lives, crashes while opening and failed opens among them. `example::three_lives` is the run of this finding |
| S2 | **Fixed.** `durable` and `atomic` ask for an outcome at every moment (`possible`); `disk::steps` says every device state has a crash image, proved in `db-disk` for each call; `lift`, `settled`, `covered`, `crash_safe` and `reopens` carry it |
| S3 | **Fixed.** `Duo`, `Vol`, `Pager`, `TreeKv` and `dbkv::db::open` return `NotOpened` on `Err`: the devices, and every state they were in, none worse than the first |
| S4 | **Asked.** These are premises, so the owner's: `../open-questions.md` |
| S5 | **Corrected** in `TRUSTED.md`, and how to create atomically is in `kvdb/interface.md`. `open-any-file` removes the precondition |
| S6 | **Corrected** in `architecture.md`, and proved: while no call failed with `Io`, a crash between calls leaves exactly the committed state (`dbkv::db::theorem`) |
| S7 | **Fixed** (`#[cfg(verus_only)]`); `db/verify.sh` builds every crate without Verus |
| S8 | `serial.rs` says what it is and has only what is used; `KvTxn::seek` added; `DbError::Read` says "nothing changed"; the last point stands |
