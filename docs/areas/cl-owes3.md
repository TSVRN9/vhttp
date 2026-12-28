# cl-owes3: `asleep_ok` over the lives (brief R10)

| Row | What | State |
|---|---|---|
| mm-stream-held | MM-101, `kept_back` in `able` for `Duty::Stream` | done |
| mm-held-records | MM-102, `tracked` and `too_small` in `may_go`, `Duty::Probe`, `ack_room` | done |
| (none) | MM-176, `may_reach` by the room of the path the datagram goes to; MM-149, the probe timer by the amplification limit alone | done |
| (none) | MM-150, the idle end with the PTO backoff (withdrawn: row mm-idle-endless); MM-151, no reading owed past a stream's end; MM-177, a probe's datagrams in the burst | done |
| owes-lift | `Settle`, `Tls`, `Read`, `Fin` over the lives, at every wait of an open connection whose acts give no reason why it should be over, or that went on or timed out later (`master::rests`, `open_then`; `open_until.rs`) | done, for a client at one address |
| (none) | MM-178, nothing that sends is owed with no packet number left; MM-179, a 1-RTT timeout waits for the handshake at any clock | done |
| owes-lift | `Probe` of 1-RTT over the lives (`home_probe.rs`, `home_road.rs`; quic's api_spec/road.rs) | done, for a client at one address |
| owes-lift | `Done`, `Retire`, `Stop`, `Data`, `StreamData`: sent until acknowledged (`home_retires.rs`, `home_streams.rs`; quic's h3s_credit.rs, streams/told.rs) | done, for a client at one address; the credit duties under `params_ok`; `Retire` too (cl-newid) |
| (none) | MM-187, no credit owed for bytes past a stream's end; MM-188, none past 2^62-1 | done, docs/rca/2026-12-25-credit-past-the-end.md |
| owes-lift | `Control`, `Challenge`, and past the handshake `Crypto` and its `Probe`s (`home_begun.rs`) | done, for a client at one address; left: the second challenge, of 1200 bytes (`owes_wide`, which cl-audit added to the duty; it needs `conn_probes_kept` carried over the run) |
| owes-lift | `Stream`: bytes and ends sent before (`home_sent.rs`; quic's h3s_sent.rs), new bytes (`home_new.rs`, `home_short.rs`; h3s_new.rs) | done (cl-debt closed row mm-held-up) |
| owes-lift | `Reset`: sent before, asked by the client, or with a `cut_ground` (`home_reset.rs`, `home_replies.rs`; h3s_queued.rs, h3s_cuts.rs) | done; a request of which only a FIN came, and one only a GOAWAY not yet sent excludes, by cl-lift2-stream (docs/areas/cl-lift2-stream.md) |
| owes-lift | `Reply` (`home_replies.rs`) | done, when a full datagram may go and no ten streams are busy |
| owes-lift | `Wake`: a loss time, an acknowledgement due, the probe timeouts of 1-RTT and Handshake, the idle end (`home_wake.rs`, `home_near.rs`, `came_when.rs`, `home_idle.rs`) | done; left: row mm-loss-time-kept, the Initial space |
| owes-lift | `Close`, `Persist`, the handshake's `Crypto` and `Probe` before it is complete | open |
| owes-streams-lift | `Streams` (`home_over.rs`; quic's h3s_over.rs, streams/over.rs) | done, under `params_ok`, when no ten streams are busy |
| (none) | MM-175, a stream we reset is over once the reset is acknowledged | done, docs/rca/2026-12-26-cut-stream-counted-over.md |
| mm-echo-cap | `Echo` (`rest_echo.rs`; quic's echoes.rs) | done, while `tracked` is below MAX_RECORDS (row echo-held-records) |
| owes-lift | `NewId` | open: not in `lifted` (cl-debt closed row mm-id-draw) |
| mm-left-path | `owes_left` over the lives | done for a client at one address, where nothing was left; open for one that moved |

RCA: docs/rca/2026-12-25-room-of-another-path.md. Accepted and refused histories: `crates/shell/src/critic/held.rs`.

## quic's gates and the statement's words for them

| quic | master |
|---|---|
| `send_room_spec`: the congestion window | `flight_bytes` against `cc` in `room_on` |
| `send_room_spec`: `burst_sent`, of the connection | `burst_most` |
| `send_room_spec`: `records_total < N_DATA` | `tracked` |
| the path's amplification budget | `roomy`; `may_answer` for what needs no window |
| `path.dcid is Some` | `cid_for`, `mute` |
| `mtu_failed_spec` | `too_small` |
| `dat_piece_spec`: a piece of 256 bytes or a free slot of four | `short_run` in `kept_back` |
| `new_ok_spec`: fewer than 64 ranges | `gap_run` in `kept_back` |

## How the lift goes

`life_ok` judges a wait by `h.take(at)`, the history as it was then. The run cut at the wait's view is a server's run of that history with the
same lives (`cut_run::lemma_cut`, `lemma_cut_lives`), so every lemma on the end of a run (`home_*`, `settling`) holds of the wait as it stands:
`resting::lemma_cut_home` hands a proof the cut run and the client's one address. A duty proved is added to `master::lifted`, and its lemma to
`resting::lemma_duties`. The critics are in `critic/rests.rs`.

`life_ok` asks `asleep_ok` of every wait; `rests` says it of `lifted` duties, of waits of a connection that was open, by its acts until then (`open_then`: no reason why it should be over, `over_why.rs`) or by what became of it (`open_from`), of a client that
stayed at one address. `moves::lives_asleep` (row moves-lift) asks it of every clock read: it needs every duty, and so what row owes-lift lists.
It also asks that a connection no longer open owes nothing it received: a connection whose idle timeout or handshake deadline passed is Closed in its
slot for some turns, and since cl-debt `debt` owes nothing of one that has `lapsed`.

## What a proof of "nothing is owed" stands on

1. **Of the acts**: the duty's words, over `frames_out`, `frames_in`, `is_acked` and `is_lost` (`home_frames.rs`, `linked`).
2. **Of recovery's history** (`LdRun`): a claim that counts as sent is in a packet in flight, in one decided whose report waits, or was
   acknowledged (`ld_held`, `ld_set`); a frame of a stream is in each packet that the streams say (`ld_caught`).
3. **Of the streams** (`Streams::wf`): what is not pending was told (`told.rs`), and what the client acknowledged the sending part knows.
4. **Of the glue** (`h3s_held_ok`): what HTTP/3 wrote is in the stream, in the queue, or the stream was reset; what it read and did not
   answer it can still answer, or it asks for nothing, or was reset (`h3s_quits`, `open_fits` in `rx_h3`).
5. **At rest**: a poll that returned no datagram, with room for a full one by the acts (`home_fits.rs`), leaves nothing pending (`tx_clear`).

A new duty needs its line in 1 and one of 2 to 4; 5 is there for all.
