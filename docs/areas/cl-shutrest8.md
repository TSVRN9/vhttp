# cl-shutrest8

Takes over from cl-shutrest7 (`cl-shutrest7.md`). No file under `master/` differs from the base.

## Taken out of the premise

A handshake TLS failed on whose last packet before the failure retires connection IDs (`goneshut-acks`). `gone_tls::mild_frames` now asks only
that a packet had no ACK and no PATH_RESPONSE, and `gone_tls_lone::read_last` nothing of retirements. The condition served one thing: that the
connection was not closed at once for having no connection ID left. That takes a second path (`ends::ended_in`), and a connection of one
address has one (`gone_home::lemma_one_path`). `gone_tls::lemma_call_rtt` ensures the one path where it ensured that the packet retired
nothing.

## Still open

`gone_excused` is still not false at one address.

- `goneshut-acks`: no packet of an earlier datagram was opened (`closed_tls_born` covers the first datagram).
- A shutdown's close with no room, as `cl-shutrest7.md` states it.
- The pump's kept 1-RTT packet (`gone_fed::fed_kept`).
