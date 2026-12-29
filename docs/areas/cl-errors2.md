# cl-errors2: every bad packet of a datagram is judged

Goal: the premise `errors_answered` leaves `assembly::unproved`. quic's half is here; quictls and shell are errors3's.

## How
The walk (`protect::open_datagram_w`) stops behind the first packet in error; `Rx::end` says where. The connection judges what was handed over, then `conn::behind::behind_b` runs one pass per packet behind it while the
connection is open and under the integrity limit. The statement over passes is `api_spec/passes.rs` (`passes`, `pass_at`, `first_ok`); the pipeline's is `api_spec/pipe_step.rs` (`accept_mid`, `accept_counted`).

## Rulings (the RFC's side)
- A datagram is counted once on its path, by its first pass (RFC 9000 §8.1); a further pass counts it only on a path it adds.
- A packet behind one that ends the connection is not processed (RFC 9000 §10.2).
- The first packet of an accepting datagram that authenticates begins the connection even if it is a connection error; the connection then closes (RFC 9000 §17.2).

## Cost
A pass is paid from the bytes it walks: `x_passes(n) = 0x9_0000 * n + 0x4_0000` on the budget, so `receive_b` and `accept_datagram_b` require it on top of what they did. `open_next_b` needs `x_open_work + 2` and uses at most
`c_open_byte() * bytes + 3`.
