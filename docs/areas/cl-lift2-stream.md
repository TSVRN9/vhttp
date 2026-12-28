# cl-lift2-stream: `Stream`, `Read`, `Fin` and `Reset` over the lives

Part of row owes-lift. `Stream`, `Read` and `Fin` were in `master::lifted` already. This closes the two resets that were not.

## A request of which only a FIN came

h3 resets every stream it lets go of with nothing written. quic's `h3s_quits` said so only of a stream that had handed bytes, or whose request
h3 knew. It now says so of one that handed a FIN as well (`h3s_heard::fin_heard`, read off the events h3 was given: no new ghost state), and
`master::rests::cut_ground` takes `h3_read(a, id).1` beside a byte read. A stream the client reset with no byte is left out on purpose: h3
writes nothing for it and nothing is owed.

## A request only a GOAWAY not yet sent excludes

A request h3 accepted is below the identifier of every GOAWAY written at that view or later, since what h3 accepted only grows
(`goaway::accepted_past`, a new conjunct of `goaways_ok`). `never_out.rs` carries it to the life's last record: no GOAWAY that the life ever
wrote excludes what the slot had accepted at a view. A request that the stopped server holds as excluded (`turns_away`) was therefore never
accepted, and quic reset it (`home_replies::kept_heeded`). `critic::rests_sent::lemma_waited_uncut_rejects` refuses a server that sleeps and
leaves such a request unreset.

## What is left of `Reset`

`owes_reset` asks a reset of a request whose bytes end in a stream error unless the server answered before it could know (`replied_first`).
`cut_ground` asks that there is no response at all. A response given by a reply made after the error was known is in the first and not the
second. No proof here says that the server makes no such reply.

## Proof note

A premise `ls[who[c]].out == led_of(run, units, n).0.ls[who[c]].out` put `lemma_rests` and `lemma_rests_everywhere` from 17% to over the
cap. It is an opaque predicate now (`resting::wrote_last`).

## Checked at handover (1ed33aedab67)

`quic` whole on seed 0; the changed `shell` modules by `scripts/quick.sh`; the cheap gates. Not run: `shell` whole after the last
two critic fixes, seeds 1-4, `cargo test`.

## State at the stop (05:44 UTC, usage limit)

Done and checked: the two `Reset` cases, `Ready: 1ed33aedab67` (changed modules by `quick.sh`, `quic` whole, the cheap gates).

In the code after it, not verified together (`c473e69e8`):
- `resets_answered`: a connection over and `ending` is proved (its changed modules passed alone).
- `resets_answered`: the ID given again is closed; `reset_seen` asks less there (needs review, docs/rca/2026-12-28-reset-owed-for-an-id-given-again.md).
  `quic` and `shell` passed whole on seed 0 on that branch alone (fbd610b57).
- The two changes to `reset_corner` and `lemma_one_heard` were merged by hand.

Saved, not applied (each against 006253b54, `git apply -3`), unfinished:
- `cl-lift2-wip-self.patch`: a reset naming its own connection (quic compares the tail of every datagram of 21 bytes or more).
- `cl-lift2-wip-shut.patch`: row moves-lift, `shut_owes::lemma_hs_lapsed`, not verified; then narrow `moves::lives_asleep` by `!hs_late`.

Left of `resets_answered`: a datagram naming another connection (a server gap: routing), a token given to two connections, a
connection over and not `ending`. Left of `Reset` over the lives: the answered-after-error corner above.

Next step: `scripts/quick.sh quic shell` on the head, then seeds 1-4 on the changed modules and `cargo test`.

Not run since 1ed33aedab67: any Verus check of the merged head (textgate passes).
