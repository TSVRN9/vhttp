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

## Done: the first datagram's packets, but for an act after the datagram's own

The first datagram's log names the walk's places too (`qs_taken::born_offs`, kept in `born_logged` as `born_walked`), and
`qs_first::first_refused` says of them that those of the packets processed before the refusal lie in front and those entered after do not.
`first_out::first_reason` hands that over as `cut_places`. So for a packet not in error `first_met::full_oddly` holds only if an act from the
`e`th on of the turn opened a packet in front of it (`first_met::opened_later`), where `e` is a count of the datagram's acts
(`first_out::birth_acts`). A packet in error keeps the excuse as it was.

## Left

`turned_oddly`'s full-record arm, `first_met::full_oddly` and `left_behind` stand, and so does the premise.

1. Full record, a packet not in error: `in_order_at`'s first half is now proved (`lemma_opened_first`). Its second half needs
   (a) `came_to` to say of the acts after the turn that they lie behind (the places above; the second pass's are 1-RTT, the last packet), and
   (b) that no act after the datagram's unit in its turn opens a packet. A turn runs at most one datagram or pump unit (`Server::turn`), but no
   clause over the run says so: it has to be added for the stash, whose refeed opens an earlier datagram's packet.
   Where to take (b) from: `fair::woven` (in the server's invariant) allows one `compose::is_work` unit a turn, each turn with its clock read
   first (`clock_first`; boot's steps are outside it), and only `exact::moved_next`'s Datagram and Pump arms add an `Opened` act. It has to be
   brought to the run that `story.rs` proves the clauses of, then to `packets_left::lemma_turned_there`.
   For (a)'s second pass, `places_by` gives `only_app` for the entries past the marked ones; that each lies at or behind the dropped packet
   needs that a 1-RTT entry is at the datagram's short header (`walk_gen::lemma_short_is_last`).
2. The first datagram: `first_met::opened_later`, a packet not in error. It goes with (b) of 1. The corner's `e` is any `birth_acts`, so
   refuting the corner as written is not enough: put into `first_heard`'s `exists` (proved in `first_out::lemma_one_first`, over the run, where
   the birth unit is the step `k`) that no act of `in_turn` from `e` on is an `Opened`, then `lemma_first_said` has it for the same `e` and
   the `opened_later` disjunct goes.
3. `left_behind` (row e4-gen-tried): given to the session gentried on 2026-12-28.

## Checked, at 2776fddd4 (with srv-int 24f43e318)

quic, quictls and shell whole, seed 0 (max `new_cid_frames` 7,340,354, `pump_front` 6,748,198, `UnitsG::existing` 7,177,711); seeds 1-4 of
quic `walk_gen`, quictls `qs_where`, `qs_drops`, `qs_met`, `qs_late`, `qs_second`, `qs_kp`, `receive`, and shell `whys`, `left`, `excused`,
`excused_run`, `packets_left`, `second_out`; `cargo test` of quic, h3, quictls, shell; the cheap gates of `prepush.sh` but `carryovers`, red on
`docs/roadmap.md`'s cl-asleep2 row, which this branch does not change. Not run: verify.sh, ct-check, ct-binary, interop, mutants.
