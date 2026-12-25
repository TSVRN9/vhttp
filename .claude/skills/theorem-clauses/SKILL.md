---
name: theorem-clauses
description: Use when stating or proving a clause about a whole run, history, log or life (crates/shell master.rs, accounts, accounted_by, step relations, invariants over logs), when lifting a proved ensures of quic, quictls or tls to the server's own lives, or when changing master.rs.
---

# Clauses of the master theorem

`master::accounts` (crates/shell/src/master.rs) states the server against the RFCs. `accounts_proved` holds the conjuncts that boot, turn,
part and stop ensure of the server's own lives. docs/master-theorem.md has a row per clause with what is left.

## Lift a clause
1. The layer below ensures it of its step or its log. If it only has it in an invariant, add the ensures there first.
2. The shell has it over the run (`server_ok_run`).
3. The lives are one spec fn of the run (exact.rs: `led_of`, `lives_are`), so a lemma takes the run's clause to master.rs's own clause.
   lifted.rs and numbers.rs are short examples. One new module per clause.
4. Split a clause proved alone out of `life_ok`, as `life_timed` was; `life_ok` still includes it. Add it to `accounts_proved`,
   and to `life_proved` (critic/get/whole.rs), or the critics' lawful history no longer meets it.
5. Ask what makes the clause true today. `goaways_ok`'s "read before the stop" held only because no life had a read yet: say so in the
   area's doc, and prove it when the acts come (parted.rs, early.rs).
6. A clause must outlive the connection's Open phase and its slot: a step fact stated only "while Open" (`h3s_told_kept` was) is
   lost at the close, and a life whose slot is gone keeps only what the predicate itself carries (`parted::stayed`: the same acts, or `Gone` after them).

A clause about what one turn does more than once ("no other Retry of its turn"): a turn takes one datagram, so two datagrams received have two
clock reads (`once::lemma_one_a_turn`). The other thing is then not there at all, and nothing has to be proved of its bytes.
A new conjunct of `accounts_proved` also goes into `critic::get::whole::life_proved` with its lemma (both accepted histories, `critic/retried.rs` and `critic/get`, take it from there) and
`lifted::lemma_accounts_proved`.

## Three ways a statement says too little
- **None missing.** "Every entry is right" is met by leaving entries out. Say that each thing that happened has its entry, too.
  "Each packet in the list opened" (`walk_ok`) is met by an empty list: let the list be a function of the state and the datagram (`qs_drops::opened_by`), not a bound variable.
- **Free witness.** An `exists` or an unbound variable claims nothing. Name the witness from the views before and after the step
  (docs/rca/2026-12-23-free-witness-closes.md).
- **Wide excuse.** For each "or it was dropped, gone, full", ask what a server that always takes that way out gets past.

## Three ways it says too much
Until someone tries the proof nothing shows that our own server breaks a clause. For each duty ask what a lawful server does with:
- **a packet late or twice there**: its ID is retired, its keys are gone, its connection too; or it is a copy of a client's first.
- **a packet for another**: a second connection ID in one datagram, a reset token beside a packet that opened.
- **nothing it can do**: the amplification limit, no ID to send with, the client's credit. Use the same excuse in every duty (`may_answer`).
Never ask for what holds but by chance (HMAC without collisions, random IDs that differ across turns): it cannot be proved.

## Change master.rs
A number or a place kept in a `Life` says nothing until a clause ties it to the bytes (docs/rca/2026-12-24-master-refused-and-let-through.md).
A comment that says what the server does is not a clause: look for the one that says it.
`stopped`, `was_drawn` and other `exists` over the history make `act_ok`'s users slow: prove them in a lemma of their own.
It is what a reader must trust. Show the lawful history it refuses or the bad one it accepts, fix it from the RFC's text, and add a
lemma in crates/shell/src/critic that refuses the bad history. Check that some history meets the critic's premises. Moving a clause must
leave `accounts` as strong as it was. For a clause that was too strict, name the lemma after the old rule it
refuses (`lemma_every_number_kept_rejects`): tools/proof_callers.py wants a caller for every other name. Push such a change by itself, with the clause in the subject.
A lemma that puts an accepted history together: no `hide` (each adds an axiom over every spec fn, see verus-proof-techniques 14), one
`spinoff_prover` lemma per clause, said of any `at` and `ls` with the facts it needs as `requires`; `critic/retried.rs` is one.

## A clause about why, or about what must not go on (D1, D2)
- **Read it off the record, not off the step.** At each datagram sent there is a connection whose log is the acts' so far (`grounds::ground`, by induction). State the fact of that connection, and translate it to the acts only where the
  clause is said (`reasons.rs`, `ends_on.rs`). An invariant over acts has to be carried through every act; one over the log is kept by every call for free.
- **"Open ⇒ P" as an opaque P** (`clean`) and the implication beside it: the last datagram before the end needs P of a connection that has ended since.
- **The run has step relations only, no `wf`.** A fact of the glue's invariant reaches the shell when it is a conjunct of each step (`unbroken`), or in the relation that every call carries already (`conn_why_kept`).
- **Growth of a log pointwise** (each entry of the old is one of the new), not as an equation over `subrange`.
- **Both directions of a table.** `judged.rs` (what quic closes for is in the master) and `frame_ends.rs` (what the master ends for, quic must): each found cases that the other could not (MM-130 to MM-132, MM-133).
- **One word for two questions.** "Which code fits" and "must it end" were one definition, and three SHOULDs became MUSTs. Ask of each use of a definition which one it needs.
- **A clause proved alone leaves its exceptions out by name** (`close_known`, `may_pass`), each with its row; an `exists` under a `forall` goes in a spec fn of its own.
- A new conjunct in a step relation breaks the critics that build one step from another (`critic/keys.rs`): run them, they are not callers.
- **An invariant over a history beats a clause on each step.** "Every number acknowledged is one a packet processed names" went into `conn_inv` (`named_told`), and quictls and the shell needed no step lemma for it; the plan had been
  to say of each call of three crates how those numbers move. Look for the fact that holds of every state before lifting how one step changes it.
- **Two layers that name one thing differently** (a key phase by its first packet number, a generation by its count) are joined by an invariant of the outer one, with the inner one's fields in it (`phase::in_phase`).
- **An open arm needs its condition, all the more under an `exists`.** An arm "c is this code (open: why)" is honest for a fixed `c`, and a free witness where the clause says "some code is known" (docs/rca/2026-12-25-open-arm-as-witness.md).
  Put in the arm what can be proved, and check that the critic's premise can be met.
- **Say a limit or a parameter by the record at the end of the step** (`few_told`: the connection's own record implies the log's), not by a state in the middle of the call: a middle state under `exists` is tied to nothing.
