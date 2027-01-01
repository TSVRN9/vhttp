# cl-sent1: where a moved client's datagrams go

Task: `acts_allowed`, the arms of `act_ok` for `Act::Sent`. Started from phase-cl-recpaths17.

## What the arms asked at the start
- A client that stays at one address (`window_left`): that persistent congestion was counted before a datagram that counts, or a probe may
  go (`persists_counted`). Row mm-persist-all; closed on phase-cl-joinlives and its port phase-cl-joinport, so not done again here.
- A client that moved (`window_held`): where the datagram goes (the connection's address in the acts, or probe frames alone), the same
  persistent congestion clause, and the order (`order_left`). The window itself was proved (`paths_fits_run::data_fits`).

## Done: the address
`sent_aimed::aimed`, of every life: each datagram goes to `current_path` of the acts before it, unless it only closes or holds probe frames
alone. Three facts:
- quic: only a datagram of PATH frames leaves the active path (`path_heard::goes_active`, a conjunct of `paths_sent`; RFC 9000 §9.3).
- The active path at a transmit from an open connection is the address the acts are on, not failed (`chal_run::sends_settled`).
- What the unit puts after the life's acts (datagrams at the server's clock, recovery's acts) does not move the client
  (`chal_went::lemma_went_settled`).
Datagrams of a connection that was closing before the unit only close. `window_held` now asks the address of a datagram that only closes
alone: a weaker premise, no clause of the statement changed.

## Left of the Sent arm, of a client that moved
1. The address of a datagram that only closes (a closing connection may keep to an address that the acts have left, or revert:
   `master::stays_to_close`, `reverts_to_close`).
2. `persists_counted` or a probe (mm-persist-all).
3. The order: `may_go_on` or `shuts` before a datagram (`order_left`; mm-rec-paths, mm-quits-settled).

## Checked
Seeds 0-4, one run per crate per seed: the changed modules, `paths_sent`'s revealers, `act_ok` and its users. All under 8M. The dearest
(`poll_transmit_b` 91%, `paths_valid::lemma_valid_upto` and `lemma_unit_lawful` 93%) are as at phase-cl-recpaths17. cargo test and the
textgate, escape, proof-callers, quote and comment gates pass. `scripts/carryovers.sh` was not run to the end: the clone is shallow.
