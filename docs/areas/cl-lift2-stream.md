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

## WIP (not applied, not merged; saved 05:23 UTC in case the session ends)

Each `cl-lift2-wip-*.patch` is one agent's work so far against 006253b54, committed and uncommitted; apply with `git apply -3`.
None of it has been checked by this branch: the branch head's code is still 1ed33aedab67's.

- `self`: `resets_answered`, a Stateless Reset naming its own connection (quic protect, quictls resets, an RCA). Unfinished.
- `over`: `resets_answered`, a reset of a connection over and ending (`reset_corner` keeps the ones not ending). One commit.
- `token`: `resets_answered`, the token of an ID given again (quic matching, `reset_corner` drops the token disjunct). Committed by its agent.
- `shut`: row moves-lift, what a connection not open owes (`shut_owes.rs`). Unfinished.
