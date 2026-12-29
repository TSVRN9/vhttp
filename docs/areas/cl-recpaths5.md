# cl-recpaths5: `gone_kept` and `gone_took` over several paths

Rows e5-deadlines, mm-rec-paths: the first arm of `gone_excused` (`!one_address`). Branch from phase-cl-recpaths4.

## Proved (`shell/gone_paths.rs`)

- `lemma_paths_kept`: `master::gone_kept` of a life whatever addresses its client used. It reads no path at the end: the time is counted
  from the view that ended the connection, where the server's probe timeout is the longest of its paths'.
- `lemma_first_active`: at a clock read, a connection whose handshake is not complete is on path 0, whose address is that of the life's
  first datagram. A held close of a moved client goes by that address's count until then.

Premises of `lemma_paths_kept` that no run gives yet (the walk's to prove, then the wiring is one call):

| Premise | What it says | From |
|---|---|---|
| `rtts_told` | at every open view each path of the slot has the acts' round trip | `paths_run::rtt_view` of phase-cl-recpaths-walk, the same text as `rtt_as` |
| `ends_road` | a unit that ends a connection begins and ends with `current_path` among the addresses the slot knew before it | the road: the walk's `m[w] == current_path`, open |
| `never_held`, of a moved client | no clock read found its close held back | open, see below |

At one address all three hold. Nothing is wired into `master.rs`.

## Proved (`shell/gone_paths_took.rs`)

- `lemma_paths_took`: `master::gone_took` of a life whatever addresses its client used, from the three premises above and `cuts_told`:
  after a datagram that ended a connection, the slot has a path whose round trip is the acts' with some first frames of the closing
  packet (`ended_for` is the least over those cuts, and the packet's ACKs may lower a round trip), for the address the connection was
  on before or after that packet. Only a datagram ends a connection by a packet (`lemma_unit_any`). No run gives `cuts_told` yet.

## Left

- `rtts_told`, `ends_road`, `cuts_told`, `never_held` from a run; then `master.rs` takes `lemma_paths_kept` and `lemma_paths_took` for
  lives at several addresses.
- A close held back after the handshake is confirmed, at an address the server moved to and had not validated (`never_held`). quic's
  half is proved: `close_out` also says that a confirmed connection with a reasonless close that sent nothing had under
  `CLOSE_BARE_MAX` (64) of budget. An address that sent one packet that opens under an 8-byte ID (29 bytes at least) and was sent
  nothing has 87. Left in the shell: (a) every server slot's recorded close has no reason, over the run (quictls and h3s pass none,
  and quic's own errors record none); (b) `close_fits` takes `CLOSE_BARE_MAX` once the handshake is complete, which narrows the
  excuse; (c) if bytes sent there before the close leave less, the state is to be kept as for a late close (a server change).

## Checked

At 610ebdc7b: `quick.sh` on `shell/{gone_paths,gone_tied,gone_lift,gone_moved,gone_waited,gone_first,gone_held,gone_stop,gone_tls,gone_closed,gone_idle,home_end,slept,home_fired,home_new,gone_home,born_shut}` (seed 0); `gone_paths` by `dev.sh` on seeds 0-4; `cargo test --workspace`; textgate, escape-gate, stub-gate, deps-gate, exec-callers, gates-wired, comment_gate. Red: proof-callers on the count over `MAX_UNCALLED` alone, carryovers on docs/roadmap.md (as before this branch). Not run: seeds of the other modules, a whole crate, ct-check.

At the `gone_took` handover: `quick.sh` on `shell/{gone_paths_took,gone_paths,gone_first,home_end}` (seed 0); `gone_paths_took` by `dev.sh` on seeds 0-4; `cargo test --workspace`; textgate, escape-gate, comment_gate.

At the quic half of the close bound: `quick.sh` on `quic/{conn,conn::tx_close,conn::tx_build,conn::bridge,api_spec::conn_vocab,api_spec::conn_vocab::unfold,api_spec::conn_vocab::trans}`, `quictls/qsg::went`, `shell/gone_held` (seed 0); `cargo test --workspace`; textgate, comment_gate. Not run: further seeds.
