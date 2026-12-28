# cl-opened2: the premise `packets_opened`

Branch phase-cl-opened2, on phase-srv-int with phase-cl-close-opened merged in.

## Done: a log's entry names the walk's place

`Got`'s offset was one of the places of the datagram where the packet opens. It is now the place where the walk took it:

- `quictls::qs_taken::got_run` takes the offsets, and `placed_told` says the log grew by the marked ones (`got_places`, `marked_off`).
- `qs_drops::drops_by` says so for the pipeline's pass (`places_by`: the log's places go on by `walk_offs` of the packets taken), and
  `qs_met::left_out` names the same `walk_offs`.
- A datagram longer than `MAX_UDP_PAYLOAD` has no walk; its entries name some places where its packets open.

## Done: a packet in order is not excused for an ID or keys out of use

`turn_lost` says the log went on by the places of the marked packets and then 1-RTT packets alone (`places_by`, `qs_where::turn_places`), that
those before the dropped packet lie in front of it and those after it not, and that with only 1-RTT keys left nothing was opened before it.
`shell` reads the first half: `whys::came_to` puts what the life had opened in front, and `packets_left::turned_oddly`'s ID-or-keys arm is left
only for a packet in error (the premise `errors_answered`).

## Done: the first datagram's packets

The first datagram's log names the walk's places too (`qs_taken::born_offs`, kept in `born_logged` as `born_walked`), and
`qs_first::first_refused` says of them that those of the packets processed before the refusal lie in front and those entered after do not.
`first_out::first_reason` hands that over as `cut_places`, and `first_heard` says that no act of the turn after the datagram's own opens a
packet (`later::rest_quiet`). So `first_met::full_oddly` is of a packet in error alone, and the first datagram has no corner for a packet that
opens (`first_met::lemma_no_first_corner`): `packets_opened` no longer asks of one.

## Done: a packet that opens is in order where the life was already there

`packets_left::turned_oddly` is of a packet in error alone. For any other, `in_order_at` is proved: what came before lies in front
(`lemma_opened_first`), and what the acts after it open lies behind (`lemma_opened_rest`):
- of the datagram's unit, the handshake's by the walk's places (`whys::came_to`, `qs_where::turn_places`), and a 1-RTT packet because it is at
  the datagram's short header (`later::opens_here_alone`, `walk_gen::lemma_short_is_last`);
- of later units of the turn there are none: a turn runs at most one unit that opens (`fair::one_opener_a_turn`), so whatever opens later does
  so after a clock read (`later::opens_after_clock`, `later::rest_quiet`).
## Done: the premise is gone

The last corner for a packet that opens, the keys left behind, went with cl-gentried (docs/areas/cl-gentried.md). So a packet that opens is in no
corner (`packets_left::lemma_no_packet_corner`, `first_met::lemma_no_first_corner`), and `packets_opened` is deleted from `assembly::unproved`:
`assembly::lemma_packets_all` proves `all_opened` of every life with no premise. `errors_answered` keeps its corners. Row gate-log-offsets and the
premise's part of e4-gen-tried are for the merge.

## Checked, at 2776fddd4 (with srv-int 24f43e318)

quic, quictls and shell whole, seed 0 (max `new_cid_frames` 7,340,354, `pump_front` 6,748,198, `UnitsG::existing` 7,177,711); seeds 1-4 of
quic `walk_gen`, quictls `qs_where`, `qs_drops`, `qs_met`, `qs_late`, `qs_second`, `qs_kp`, `receive`, and shell `whys`, `left`, `excused`,
`excused_run`, `packets_left`, `second_out`; `cargo test` of quic, h3, quictls, shell; the cheap gates of `prepush.sh` but `carryovers`, red on
`docs/roadmap.md`'s cl-asleep2 row, which this branch does not change. Not run: verify.sh, ct-check, ct-binary, interop, mutants.
