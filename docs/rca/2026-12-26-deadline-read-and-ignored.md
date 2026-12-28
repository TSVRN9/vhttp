# A deadline that the server had to wake for and not act on (MM-171, cl-redteam, 2026-12-26)

- **Defect**: `woken_by` had every wait end by the handshake's deadline and the idle timeout. `gone_known` let the server drop the connection then. No clause said that it does: a server that woke, read its clock and went on
  with that client met the statement, and a client that never ends its handshake kept its place for as long as it sent something.
- **Escape**: our server ends the connection at the timer (quictls `lemma_hs_timeout`), and the critic of `woken_by` asked only for a wait set too long.
- **Class**: C6. A clause about when the server looks, none about what it does then.
- **Fix**: `wakes_for` also says that neither had passed when the wait began. A server waits only with nothing left to do, so by then it has given the connection up.
- **Proof**: `slept::lemma_slot_early`: a wait begins `at_rest`, with no timer due, and the slot's timer is no later than either deadline.
- **Catch**: `woken_by` is a conjunct of `recovery_proved`.
- **Evidence**: `critic::slept::lemma_kept_past_deadline_rejects`; the good run still meets it (`lemma_good_wakes`).
- **Left**: a server that others keep so busy that it never waits (row `mm-slow-handshake`, since closed by `master::hs_given_up`).
