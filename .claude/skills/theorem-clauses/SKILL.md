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
4. Split a clause proved alone out of `life_ok`, as `life_timed` was; `life_ok` still includes it. Add it to `accounts_proved`.

A clause about what one turn does more than once ("no other Retry of its turn"): a turn takes one datagram, so two datagrams received have two
clock reads (`once::lemma_one_a_turn`). The other thing is then not there at all, and nothing has to be proved of its bytes.
A new conjunct of `accounts_proved` also goes into `critic::retried::lemma_proved`, `critic::get::whole::lemma_proved_is` and `lifted::lemma_accounts_proved`.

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
