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

## Read, not proved

- `goneshut-acks`, no earlier datagram's packet opened: the failing packet is then of the first datagram, which `closed_tls_born` takes under its
  own conditions (`drawn_before`, no packet number space used up). Whether what those leave can happen was not settled.
- A shutdown's close: `gone_stopped` cannot simply take every MAY reason in place of `stop_only`. `stop_only` is also what shows that the unit
  that ended the connection was the stopping server's `Part`, which heard no packet, and `gone_halt::lemma_halted_end` needs the last packet
  taken before that unit. Another reason leaves the ending unit free to be the packet's own datagram.

## Checked

At 9e8c7d800: `shell/{gone_tls,gone_tls_lone,gone_lone,gone_tls_born,gone_idle}` in one Verus run per seed (rlimit 4, `--no-cheating`), seeds 0 to
4: 161 verified, 0 errors each, dearest `gone_tls_born::lemma_gone_tls_born`, 4.27M. `cargo test -p shell`: 50 passed. `textgate`,
`check-quotes`, `proof-callers`, `exec-callers`, `ask-sites`, `gates-wired`, `stub-gate` pass. `carryovers` stops on `docs/roadmap.md`'s phase
0-1 cell, which this branch does not touch. Not run: a whole crate, ct-check, prepush.
