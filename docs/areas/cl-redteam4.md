# cl-redteam4: MUSTs the master statement never asked

| Finding | State | Where |
|---|---|---|
| RT4-1 a server that asks for no DF bit, or is refused one and serves (RFC 9000 §14) | fixed: `master::df_asked`, a conjunct of `master` | `critic::asked::lemma_fragmenting_rejects`; docs/rca/2026-12-27-df-asked-only-of-boot.md |
| RT4-2 RESET_STREAM with H3_REQUEST_REJECTED for an answered request (RFC 9114 §4.1.1); the server did it | fixed: `send_stream::echo_code`, `master::frame_ok`; `master::resets_unreplied` in `accounts_proved` | `critic::asked::lemma_rejected_after_reply_rejects`, `lemma_rejected_and_replied_rejects`; docs/rca/2026-12-28-rejected-echoed.md |
| RT4-3 the spin bit may follow the client's (RFC 9000 §17.4) | fixed: `master::dgrams_spun` in `accounts_proved`; the server redrew its bit and no longer does | `critic::asked::lemma_reflected_spin_rejects`; docs/rca/2026-12-28-spin-redrawn.md |
| RT4-4 sending on a path that carries no 1200 bytes (RFC 9000 §14.2) | open: asking it when the challenge's wait ends refuses our server, which determines it later (docs/rca/2026-12-28-small-before-determined.md) | row rt4-small-path |
| RT4-5 any number of turns that do nothing (no RFC; cost) | part: a turn goes without waiting only with work held, backlogged or due (`Server::turn`, not `master`); their number is not bounded | `wake::unslept_why`, `critic::asked::lemma_spin_rejects`; row rt4-turns-free |

Tried and found asked already: the frames of each packet type, MAX_STREAMS over 2^60, Retire Prior To over the sequence number, ID lengths (all through `protect_ok`); one Retry a datagram (`retry_made` has the Initial just before); Version Negotiation and stateless reset sizes.

## Where cl-rt4 stopped (2026-12-28, usage limit) — WIP note

Done, on `phase-cl-rt4`:
- rt4-rejected-echo and rt4-spin-free closed; `ConnApi::accept` says the spin bit is the draw (dq-spin).
- `Server::turn` ensures `wake::unslept_why` (rt4-turns-free, part).
- Last hand-over: `Ready: 218d50fda`.
- After it, merged `cl-rt4-resetlift`: `master::resets_unreplied` in `accounts_proved`. Its modules were checked on its own branch (mostly seeds 0-4); the merged
  tree passes the cheap gates, and no whole-crate run of it has finished.

Left:
- Whole `quic`, `quictls`, `shell` on this tip (whole `shell` last ran to a result on 547a3b481; later runs were killed for memory or stopped).
- rt4-small-path, ruled by the coordinator: the determination is an act of the server, due by the longest wait, and binds `sent_allowed` from that act on.
  WIP, unverified as a whole and not merged: `cl-rt4-smallpath2` (quic: mark before a datagram is built, `ask_moved` keeps the mark) and
  `cl-rt4-smallstmt` (shell: the act and the clause).
- rt4-turns-free: no bound on turns in a row (row text).

Next step: verify and merge `cl-rt4-smallpath2`, then `cl-rt4-smallstmt`; then lift the clause to the server's lives from the quic ensures.
