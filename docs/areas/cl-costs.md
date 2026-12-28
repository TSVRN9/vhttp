# Area: the cost bound's size (cl-costs)

Rows cost-turn-constant and cost-parser-none of docs/carryovers.tsv. Both stay open; this says what moved and what each needs.

## The turn's bound

`Server::turn` ensures `last_used <= x_turn(turn_in, turn_out, size)`. A transmit was charged `MAX_POLLS` whole unit
shares (`c_unit_share`, 2^46); a unit's share covers a backlog step over the largest event queue, a poll is one
`QuicServerApi::transmit`. Now a transmit is one unit's share and `MAX_POLLS` poll shares (`x_polls`, `c_poll_share`
2^38), and

    x_turn = c_turn_byte (d_in + d_out + 1) + 3 (c_turn_unit + c_turn_level (log n + 1))
             + 2 MAX_POLLS (c_turn_poll + c_turn_level (log n + 1))

| | before | now |
|---|---|---|
| fixed term | 1.4e17 | 9.8e14 |
| byte term at the caps | 1.7e14 | 1.7e14 |

The new bound is below the old one for every argument, so `cost_ok` says more. It is still mostly a constant
(`shell::critic::cost`), so MC-7 and the row stay.

## What holds the constant now

| Term | Size | Why | The way down |
|---|---|---|---|
| a unit share, six a turn | 7.0e13 | `x_qs_bytes` at `QS_EVENTS_CAP` (1,048,912) times `c_qs_byte` (2^25) = 3.5e13 | `x_h3s_pump(load, n)` charges one call for each unit of load, events and bytes alike. The calls are one an event, at most `EV_CAP` = 336; `h3s_pump`'s own `x_feedall` already separates them (0x1_0000 a unit of load, 0x45_0000 an event). Give the trait and `QuicServerApi` the two arguments. |
| a poll share, 2048 a turn | 2.7e11 | `x_q(MAX_DATAGRAM)` = 1201 `c_qs_byte` + `c_qs_unit` (2^37) = 1.8e11 | A bound of its own for `QuicServerApi::transmit`. `lemma_qs_cost_covers` needs only 1.9e9 of `c_qs_unit`; whether `QuicServerG`'s ticks need more was not tried. |

phase-cl-costmaster (2.8e9) does both, and counts the datagrams sent in place of `MAX_POLLS`. It is far from the
integration branch (1,548 commits missing), so nothing was taken from it.

## The parser fns without a step bound

18 of 37, as before. `parse_path` got one when it stopped calling `copy_from_slice`, but ct-check then asks every bounded
cost root for a selftest vector that completes, and it has none; reverted. It needs the reads byte by byte and that vector.

| Behind | Fns | What it needs |
|---|---|---|
| `CapVec::new` at an element that is not `u8` (`u64`, `(u64, u64)`, the slot types of `FieldLine` and `Frame`) | `parse_settings`, `parse_frame_payload`, `sort_ids_w`, `decode_field_section`, `_bounded`, `decode_lines`, `_bounded`, `parse_ack`, `parse_payload` | `ctmir`'s std model admits `vec![x; n]` at `u8` alone. The table is in the trusted base (TRUSTED.md), so widening it needs a ruling. Each may have a further blocker behind this one. |
| `copy_from_slice` in `parse_new_connection_id` | it, `parse_frame`, `parse_frame_body`, `parse_frame_fields` | Reading the 16 bytes one by one was tried: `parse_frame_fields` and `parse_new_connection_id` got step bounds, `parse_frame` and `_body` stopped at `CapVec::new`, and ct-check's budget run then said `UnpaidCycle` for the first two (their callees loop, and they spend no tick). The unpaid cap is 3 and was full. Ticking them changes `parse_frame_fields`' `final(bud).n() == old(bud).n()`. Reverted. |
| a loop that calls a fn with a `&mut` argument (by reading `ctcore::loops::block_writer`, not by experiment) | `huffman_decode`, and `decode_string`, `scan_string`, `decode_field_line` which call it | A counted-loop rule that proves such a call cannot reach the counter, or a decoder whose loop passes its state by value. |
| a tuple constant in `section_start` | `decode_field_section_bounded` (also in the first row) | Binding one return's `None` to a local did not clear it. |

## Not run at the handover

The changed shell modules on seeds 3 and 4 (0 is the whole crate, 1 and 2 the modules and their users: green); ct-check
to its end (its run stopped at the parse_path claim, since reverted, before the budget, taint and semconf stages).
