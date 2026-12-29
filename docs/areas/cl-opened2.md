# cl-opened2: the premise `packets_opened`

Branch phase-cl-opened2, on phase-srv-int with phase-cl-close-opened merged in.

## Done: a log's entry names the walk's place

`Got`'s offset was one of the places of the datagram where the packet opens. It is now the place where the walk took it:

- `quictls::qs_taken::got_run` takes the offsets, and `placed_told` says the log grew by the marked ones (`got_places`, `marked_off`).
- `qs_drops::drops_by` says so for the pipeline's pass (`places_by`: the log's places go on by `walk_offs` of the packets taken), and
  `qs_met::left_out` names the same `walk_offs`.
- A datagram longer than `MAX_UDP_PAYLOAD` has no walk; its entries name some places where its packets open.

The shell reads it for a packet in order (`packets_left::lemma_opened_first`): `turned_oddly` excuses an ID or keys out of use only of a packet in error. Else `first_met::full_oddly` and `left_behind` stand, and so does the premise.

## Left

1. `turn_lost` to say that the walk's places of the entries before the dropped packet lie in front of it, and of those after it behind; the
   entries of the second pass are 1-RTT, so the last packet (`second_pass.rs`).
2. `shell` to read that: `came_to` becomes `master::in_order_at`, and `turned_oddly` goes (for a packet in error, which is judged after all the
   others, a later one may still be in the full record: narrow the corner to that, do not widen it).
3. The first datagram: `qs_first` to expose the walk's places for `first_met::full_oddly`.
4. `left_behind` (row e4-gen-tried): two invariants are not stated (the server moves on only with a packet of the last keys used opened; it
   begins no generation without a 1-RTT packet of the client's), and `tries_gen` read at the start of a turn may ask for keys dropped since.

## Checked, at 5c996e591

quictls whole, seeds 0-4 (max `pump_front` 6,748,198); shell whole, seed 0 (max `used::lemma_idle_used` 6,869,178); `shell::credit` seeds 1-4;
`cargo test` of quic, h3, quictls, shell; the text gates of `prepush.sh` but `check-quotes`, whose 19 bad citations are in crates/tls and
crates/wire, which this branch does not change. Not run: verify.sh, shell on five seeds, ct-check, ct-binary, interop, mutants.
