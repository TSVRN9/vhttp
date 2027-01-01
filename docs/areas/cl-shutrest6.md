# cl-shutrest6

Takes over from cl-shutrest5 (`cl-shutrest5.md`), part of its case 4 (failed handshakes). The server did not change. No file under `master/`
changed.

## Taken out of the premise

A handshake that TLS failed no longer asks anything of the client's `max_ack_delay`. `gone_tls::tls_failed_at` had
`their_mad <= 25_000 || read_before`, so a drop was excused where the client advertised more than 25 ms, the server read it in one call and TLS
failed in a later one of the first datagram. The conjunct is gone: `closed_by_tls` and `closed_tls_born` are wider, `gone_excused` narrower.

What was missing was that the parameters TLS read and that parse are applied on the connection, closed or not:

- `quictls`: `qsg_known_ok` holds it between calls (`qsg::inv::tp_applied`), carried through the key changes, the feed and the events.
- `qs_view::peer_told` says the converse: every state a step leaves has `hs.peer_tp` if the bytes TLS read parse.
- `gone_tls::goes_by`: while `hs.peer_tp` is `None` the client's delay is the default 25 ms, so the floor (`lemma_floor`) is the PTO with the
  client's own delay in every case. The lemmas that walked to an earlier reading are gone, and `quictls::cids::lemma_end_tp_stands` with them
  (no caller).

## Still open

`gone_excused` is still not false at one address.

- Two ACK frames of one packet number space in a failing datagram (`goneshut-acks`). Read, not proved: `closed_led` already takes a connection
  whose first ending is at the last packet taken. What is left is TLS failing at an earlier packet of the datagram than the last. There
  `master::progress::gone_ok` counts three PTOs from the first act that ends, by the acts up to it, and an ACK in a later packet of the same datagram
  can lower the PTO the server closes with. So closing it likely needs the statement to measure the end after the datagram.
- Cases 2 (the pump's kept 1-RTT packet) and 3 (a shutdown's close with no room) of `cl-shutrest4.md`, untouched.

## Checked

The changed modules and their users, seeds 0 to 4 (`quick.sh`'s Verus flags, all the modules of a crate in one run per seed): 818 verified in
`quictls`, 647 in `shell`, 0 errors each; every fn under 8M, the dearest `quictls::qsg::QuicServerG::receive` (7.52M, seed 2). `cargo test -p shell
-p quictls` passes, and `textgate`, `proof-callers`, `exec-callers`, `ask-sites`, `gates-wired`, `stub-gate`. `carryovers`, `requirements` and
`duvet` do not run to an end here (shallow clone, the roadmap's phase rows). Not run: a whole crate, ct-check, prepush.
