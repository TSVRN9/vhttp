# `cl-shutwords`: two words of the statement mended, and the drops they let prove (premise `acts_allowed`, row e5-deadlines)

Branch `phase-cl-shutwords`: `phase-cl-goneshut` 6e06c69f5 merged into `phase-land-goneshut` 66f73aebe (chosen so that its probed-path and
AEAD-limit rows, whose note holds the words ruled on, are not proved again), then `phase-land-goneshut` 2a8896d09.

## The statement (both ruled on)

| Change | Where | Witnesses (`critic`) | RCA |
|---|---|---|---|
| `shut_unsaid` reads the room at the first clock read at or past the end of the closing period | `master::progress::{shut_unsaid, first_read_past}` | accepts `cut_short::lemma_room_after_period_rejects`; refuses `lemma_silent_with_room_rejects` | rca/2026-12-31-room-read-after-the-period.md |
| `ended_for` takes the least over the packet's cuts also where that packet brought the reason of a close the server may make | `master::progress::{brought_close, ended_for, ended_closed}` | accepts `ended::lemma_close_before_ack_rejects`; refuses `lemma_reason_before_last_packet_rejects`, `lemma_other_close_rejects` | rca/2026-12-31-period-from-an-ack-never-taken.md |

Chosen: the second changes the least time alone (`!long`); the most time is as before, so no bound got tighter. `ended_closed` is opaque:
`closing_period` has what is used of it. One proof lemma's `ensures` follows the statement: `gone_late::lemma_late_ending` now says
`ended_for <= kept_for` where it said `==`.

No exec code changed.

## Taken out of `gone_excused` (all at one address)

| Case | Proof |
|---|---|
| A close the limit of §8.1 held back from a client never validated, whatever the client sent after the packet and whether or not the server waited | `gone_past::lemma_gone_past`, `closed_past` (it holds of `closed_held`'s, `closed_woken`'s and `closed_early`'s histories too; those are kept) |
| Our close for what the last packet brought, or that packet's own end, whatever its ACK frames did to the probe timeout | `gone_brought::lemma_gone_brought`, `closed_brought` |
| A close never sent, a datagram of ours after the packet, the reason standing before that datagram too | `gone_probed`, `probed_at` |

## Left

The table of `cl-goneshut.md` is the list. Of the rows this task names: a close never sent after our datagram where the datagram went in the
connection's first turn, before any clock read, or the client sent more and the server did not wait after its last; and the close never sent
with `ended_for < kept_for` (no statement change needed, a proof is missing: cl-goneshut.md, "decided, not proved").

No run is exhibited that satisfies `closed_past`, `closed_brought` or the new arm of `probed_at`.

## Checked

One `Ready` for the three cases together, not one after each.

- `quick.sh`, seeds 0-4, at de2a1b5a1 (before the last merge), of `shell/{late_room,closing_period,gone_past,gone_brought,gone_idle,gone_still,
  gone_held,gone_halt,gone_probed,gone_woken,born_shut,gone_closed,gone_tls,gone_late,gone_first,gone_aead,gone_tls_born,gone_latest,gone_lead,
  gone_early}` and `critic::{cut_short,ended,acts,goodbye,clauses,fixed,gone,debt}`. Two runs were killed for memory with two going at once
  (`gone_tls` seed 1, `gone_held` seed 3) and pass alone.
- On the merged tree (4b6f7555e): the same 28 modules on seed 0; `shell/{act_ok,gone_stop,early_acts,early_facts,early_period,early_view,
  uses_held}` on seeds 0-4; `cargo test --workspace`; textgate, deps-gate, cost-charge, gates-wired, proof-callers, exec-callers, ask-sites,
  shell-calls, stub-gate, check-quotes, acceptance, rfc-quantity, lint-scripts, duvet.
- Red as on `phase-land-goneshut`: `carryovers` (roadmap row `cl-rulings`), `doclint` (old audit notes). `requirements` cannot walk a shallow
  clone's history here.
- Not run: a whole crate, ct-check, `closes`, `mutants`, the generated-file checks.
