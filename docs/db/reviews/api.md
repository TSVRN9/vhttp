# Review of phase-db-api: the checked API, the database for threads, db-guard

At `cfbc7c3e`: `kvdb/src/{api,shared,past}.rs`, `db/guard`, `docs/db/kvdb/threads.md`. Worst first; the owner is `phase-db-api` unless said.

**Verdict.** The best stated part of the database. `Past` is the right form for a claim about threads: evidence that can be compared, not a
statement about a state nobody can look at. What is not proved is listed honestly in `threads.md`. `db-guard` was read line by line: no bug found.

## Findings

### A1. Medium: `lemma_power` forgets the committed state, so it allows an old value (T1 of `txn.md` again)

`left_by(h, init, s)` is `exists es, now: in_flight(es) && crash_consistent(h + es, init, now, s)`. `now` is any map. `crash_consistent` names the
committed state for one reason: without it, two overlapping transactions that only write may be put in either order. Run:

    t1, t2 begin.  t1: x = 1.  t2: x = 2.  commit(t1), commit(t2): both Ok, both synced.  state() is {x: 2}. Nobody reads x.
    t3 writes y; the power fails inside its commit.

`lemma_power` allows `{x: 1}` afterwards: take the order `t2, t1` and `now = {x: 1}`. `lemma_kept` does not exclude it: both transactions are "in"
the state. `db::lemma_power_in_call` excludes it, since it names `a.state()` and `b.state()`. The code is right; the statement for
threads is weaker than the one for a single caller.

Checked with Verus in a scratch copy of `past.rs`, for the history `h` of the first line (both begin, both write, both commit, `Sync`):
`strictly_serializable(h, {}, {x: 2})`, `synced(h, t1)`, `synced(h, t2)` and `left_by(h, {}, {x: 1})` all hold.

Do: keep the committed state in the log (`Step::Said(e, state)`, or `Went(set, now)`), and in `left_by` let `now` be the state before the call or after it.

### A2. Low: errors without a reason

The run is an implementation that verifies. `Database::begin` always `Err(Full)`: verifies. `Database::get` always `Err(Read)`: verifies. Also: `Shared::is_closed` has no `ensures`, and its prose ("it stays so") is a claim; `commit` may
return `Read`, `Corrupt`, `Full` or `TooBig` with no condition; `Read` stands for `Conflict` and `Full` of the layer below (S8). Most of it needs
`faulty` from below: K1, K10. Owners: `phase-db-lead`, then `phase-db-api`.

### A3. Low: "those of `Database` have none"

The head of `api.rs` says that the methods have no preconditions. `create` and `open` have (`ready`, and for `open` that every outcome of a crash
is a database). A plain Rust program cannot know the second. `phase-db-open` removes it: after that merge `api::open` must call the
checked `open`, not `open_known`, or the sentence stays false. Owner: whoever merges.

### A4. Low: trusted parts of `vstd`

`threads.md` says it: the lock and the ghost resources are verified over `std`'s atomics and `vstd`'s cells. `TRUSTED.md` should have the
line, since the theorem for one thread does not need them. Owner: `phase-db-lead`.

### A5. Low: costs and waiting

One call at a time, a commit's flush included: with `k` threads that commit, each waits for `k` flushes. A dropped `shared::Txn` keeps old versions for ever;
only `db-guard` aborts it. Both are written down. They are limits, not mistakes.

## Mutants

One at a time, one seed. Two fail a proof: `Txn::commit` that does not flush; `Txn::abort` that does nothing. Two verify: A2.
