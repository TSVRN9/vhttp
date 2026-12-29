# cl-recpaths5: `gone_kept` over several paths

Rows e5-deadlines, mm-rec-paths: the first arm of `gone_excused` (`!one_address`). Branch from phase-cl-recpaths4.

## Proved (`shell/gone_paths.rs`)

- `lemma_paths_kept`: `master::gone_kept` of a life whatever addresses its client used. It reads no path at the end: the time is counted
  from the view that ended the connection, where the server's probe timeout is the longest of its paths'.
- `lemma_first_active`: at a clock read, a connection whose handshake is not complete is on path 0, whose address is that of the life's
  first datagram. A held close of a moved client goes by that address's count until then.

Premises of `lemma_paths_kept` that no run gives yet (the walk's to prove, then the wiring is one call):

| Premise | What it says | From |
|---|---|---|
| `rtts_told` | at every open view each path of the slot has the acts' round trip | `paths_run::rtt_view` of phase-cl-recpaths-walk, the same text as `rtt_as` |
| `ends_road` | a unit that ends a connection begins and ends with `current_path` among the addresses the slot knew before it | the road: the walk's `m[w] == current_path`, open |
| `never_held`, of a moved client | no clock read found its close held back | open, see below |

At one address all three hold. Nothing is wired into `master.rs`.

## Left

- `gone_took` over several paths. It needs one more premise: `ended_for` is the least over the packet's cuts, and the closing packet's
  ACKs may lower a round trip, so the slot after the unit must have, for some cut, the round trips the acts give with that cut.
  `gone_first` also reads `stayed` to place the unit's first act (`lemma_unit_first`) and for the PTO (`lemma_slot_pto`).
- A close held back after the handshake is confirmed: the server moved to an address not validated and closed in the same unit, so no
  PATH_CHALLENGE went (`asked_ever` false), `unproved` false, and `gone_kept` asks a first close at the time of the unit. The budget
  there is three times one datagram; a CONNECTION_CLOSE fits in that for any packet seen in practice, but `holds_back` knows only
  `CLOSE_DATAGRAM_MAX` (292). Either a sharper bound in quic on what a close takes, or the history is a finding on the statement
  (docs/areas/cl-goneshut.md has the one-address form of a late close).

## Checked

At 610ebdc7b: `quick.sh` on `shell/{gone_paths,gone_tied,gone_lift,gone_moved,gone_waited,gone_first,gone_held,gone_stop,gone_tls,gone_closed,gone_idle,home_end,slept,home_fired,home_new,gone_home,born_shut}` (seed 0); `gone_paths` by `dev.sh` on seeds 0-4; `cargo test --workspace`; textgate, escape-gate, stub-gate, deps-gate, exec-callers, gates-wired, comment_gate. Red: proof-callers on the count over `MAX_UNCALLED` alone, carryovers on docs/roadmap.md (as before this branch). Not run: seeds of the other modules, a whole crate, ct-check.
