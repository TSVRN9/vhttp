# cl-toldcorner: `resets_left::reset_corner` but the token behind another connection's ID (toldrun has that)

Base: `phase-cl-toldtoken` (511ac0a00). The premise is `assembly::resets_answered`: of a datagram of `reset_corner`, `reset_seen` or
`opened_by_one` or `given_to_another`.

## The cases

`reset_corner(at, j)` is `!(names_nobody || names_no_other(j)) || given_elsewhere(j)`. The first half is toldrun's (the datagram's first ID is another
connection's). What is left is a token that another life `i` was given too (`given_elsewhere`), the datagram naming nobody or `j` alone. RFC 9000 §10.3.1:
"The endpoint identifies a received datagram as a Stateless Reset by comparing the last 16 bytes of the datagram with all stateless reset tokens
associated with the remote address on which the datagram was received", and "An endpoint MUST NOT check for any stateless reset tokens associated with
connection IDs it has not used or for connection IDs that have been retired". So what `i` was given counts only if `i` used that ID at this address:

| case | `i` and its ID | RFC 9000 §10.3 asks | where |
|---|---|---|---|
| G1 | `i` never sent to it | nothing of `i`'s; `j` drains | server right; proved by `given_to_another` |
| G2 | `i` sent to it, to another address only | nothing of `i`'s at this address; `j` drains | **bug** where `i` retired it or ended, fixed |
| G3 | `i` sent to it at this address | the client broke §10.3.2 ("MUST NOT be used for multiple connection IDs"): which of the two is meant cannot be told | the statement's `given_to_another` |

G1 and G2 are one in the proofs: `given_elsewhere` without `given_to_another`. The statement is as it was; no case of this half is left to the server.

## What was done

1. Bug (G2): docs/rca/2026-12-30-token-of-the-other-lost.md. `theorem::shell_route` and `units_g::dgram` ask the owners' set of every datagram that names no
   connection ID of ours and that the table's connection does not take.
2. Proof (G1, G2): `reset_out` and `own_reset` excuse a life only by `master::given_to_another`. Where another connection takes the datagram, its slot was given
   the token with an ID it sent to at that address (`reset_out::lemma_slot_given`, over `quic::rfc_tokens::lemma_held_given_on`), which is that excuse.
   `resets_left::reset_corner` is now `!(names_nobody || names_no_other(j))`.
3. `answers` takes a datagram that a later owner takes to `ends_in_given` (`tokens_here::lemma_taken_here`), so no answer is owed for it.

The route table's own account at every view (`token_lives::lemma_tokens_given`) has no caller now; `tools/proof-uncalled.txt` says why it stays.

## Lessons

- A change of where the shell sends a datagram shows up far from the unit: a lemma that matched on `route_spec` (the table's answer) where the unit goes by
  `theorem::shell_route` (`shut_silent`, `gone_kept`, `begun`, `answers`, `critic::silent`). Run every module that names either, and `dispatch_ok`.
- `own_reset::lemma_open_led` passed seed 0 and ran past the limit on seed 4 (or the other way round), a lemma whose body was one call. Asserting each
  precondition first did not make it stable; calling `lemma_open_unit` from the caller, after a short lemma for the facts, did (seeds 0-4).

## What has not run, at the handover

- No crate whole, no five seeds of a whole crate, no ct-check, ct-binary, interop, gate-demos or mutants.
- origin/phase-srv-int is not merged (200 commits ahead, conflicts in quic and in shell files this branch's base had already changed): the integrator's.
- One run of the 65 modules that read `shell_route`, together: `gone_pn::lemma_shut_on` went past the cap on seeds 1 and 2 (alone it passed seeds 0-4), and
  `gone::lemma_over`, `master_proof::lemma_datagram_hist` and `closed_h3::lemma_who_next` stood at 98 to 99% of it.
