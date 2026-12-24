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

## Three ways a statement says too little
- **None missing.** "Every entry is right" is met by leaving entries out. Say that each thing that happened has its entry, too.
  "Each packet in the list opened" (`walk_ok`) is met by an empty list: let the list be a function of the state and the datagram (`qs_drops::opened_by`), not a bound variable.
- **Free witness.** An `exists` or an unbound variable claims nothing. Name the witness from the views before and after the step
  (docs/rca/2026-12-23-free-witness-closes.md).
- **Wide excuse.** For each "or it was dropped, gone, full", ask what a server that always takes that way out gets past.

## Change master.rs
It is what a reader must trust. Show the lawful history it refuses or the bad one it accepts, fix it from the RFC's text, and add a
lemma in crates/shell/src/critic that refuses the bad history. Check that some history meets the critic's premises. Moving a clause must
leave `accounts` as strong as it was. For a clause that was too strict, name the lemma after the old rule it
refuses (`lemma_every_number_kept_rejects`): tools/proof_callers.py wants a caller for every other name. Push such a change by itself, with the clause in the subject.
