# The master theorem refused two lawful answers (cl-lift, 2026-12-24)

- **Defect**: `master.rs` asked of a Stateless Reset and of a Retry that the datagram names no connection, and counted names too widely.
  1. `alive` and `names` took a connection for alive until the next clock read after its end. History: a turn's clock read; the due timer ends connection X (idle), its slot is freed; the same turn
     receives a datagram for an ID of X. RFC 9000 §10.3 lets the server answer with a Stateless Reset, since it "does not have access to the state of a connection". `stateless_reset` refused
     it, and `received_ok` wanted the datagram opened by X.
  2. `names` of a connection born since the clock read counted the IDs of all its acts, those it gave its client long after too. History: a connection accepted in this turn issues, turns later, the ID that a client's
     Initial of this turn went to: the Retry sent to that Initial became unlawful by what came later.
  The server was right; the statement was wrong. Found when the lift of B11 from the run could not be proved.
- **Escape**: nothing had proved `accounts` of the server's own lives, and the good histories of the critic have one connection that ends in no turn that receives.
- **Class**: C12, semantics unfaithful.
- **Fix**: `Act::Gone { at }` puts the end at its place in the history (`gone_in`: after all the connection took, in the turn it is in); `gone_by` excuses it from then on. A name of a connection born since the clock read
  is one it gave before the datagram (`acts_before`). Version Negotiation is then owed for an ID given only later too, which the server
  sends whatever ID the datagram names (`rfc_route`).
- **Catch**: the clause is now an `ensures` of `boot`, `turn`, `part` and `stop` (`accounts_proved`): a statement that refuses what the server lawfully does no longer verifies. The conjuncts still open have no such
  check yet; docs/areas/cl-lift.md lists them.
- **Evidence**: `critic/caused.rs`. The first history is lawful now, and owed: `lemma_dead_unreset_rejects` refuses a server that stays silent, as `lemma_version_untold_rejects` does for Version Negotiation. The excuse is no wider: `lemma_reset_to_living_rejects`,
  `lemma_gone_too_soon_rejects`, `lemma_gone_turns_later_rejects`, `lemma_retry_to_given_rejects`. Of the second there is no concrete history; that `lifted::lemma_lift_sent` verifies is the evidence.
