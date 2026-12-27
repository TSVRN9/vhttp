# cl-moved: the lift to a client that moved (row mm-left-path)

`master::rests` is said of a life whose client stayed at one address (`one_address`), and its proof reads the address at almost every
step (`home_rtt::stayed`). This area takes the duties one at a time to every life.

## Stands
- `rests_anywhere` (master/rests.rs), in `recovery_proved`: Tls, Read, Fin and Control of every life, and once the handshake is
  complete the CRYPTO data (of every level) and the handshake's probes (`past_handshake`). Proof:
  `resting::lemma_rests_everywhere`, from `lemma_taken_at`, `home_road::lemma_view_phase_any` and `home_begun::lemma_crypto_free`, which read no address. Critic:
  `critic::rests::lemma_left_anywhere_rejects`.

## Its premise, narrower than `rests`
The connection went on (`works_on`), or nothing before the wait gave a reason to end it (`!end_known`). Not: it only timed out
later (`timed_later`). `end_known` counts every challenge sent (`asked_path`), so for a moved client that case matters: a wait after
the challenge, with nothing but the time-out after it. `open_until::lemma_open_later` needs `stayed` for `lemma_timed_waited`.

## The other duties, and what reads the address
| duties | proof | reads the address in |
| --- | --- | --- |
| Settle | `lemma_settled_at` | `lemma_seen_all` (recovery's state per path) |
| Probe | `lemma_probed_at` | `home_road::lemma_probe_spent`, `home_early` |
| Wake | `home_wake::lemma_woken_at` | the round trip and the timers |
| Challenge, Done; Crypto before the handshake is complete | `lemma_begun`, `home_crypto` | `lemma_begun` (`validated`, `left_by`), the flight |
| Retire, Stop, Reset, Stream, Data, StreamData, Streams, Reply | `rest_held::lemma_held_at` | `home_fits::lemma_home_owed` (what is in flight) |

## Handover (1)
Checked at fccf51a3c (phase-srv-int c1de7fac8 merged): `shell` whole on seed 0 (at 4fd31a34d, which differs only by that merge's
proof change in `quic::conn::stream_count` and a skill), largest `home_fired::lemma_unit_due` 6.81M; the changed modules and their users
on seeds 1 to 4, largest 5.01M; the cheap gates of prepush.sh; `cargo test --workspace`. Not run: ct-check (no exec line changed here),
ct-binary, whole five seeds, mutants.

## Before the client's first move
A client's address matters only from when it moves. `rests_anywhere` now says too (`rested_till`): at a wait before which every datagram
for the connection came from `x` and no packet answered a path challenge (`stayed_till`, `one_address` cut at the wait), every duty of
`lifted` is paid, whatever the client did later. Proved at the view of the wait: the lives there have stayed (`home_end::lemma_stayed_till`,
`resting::stays_till_all`), so `resting::lemma_rested_told` applies. Critic: `critic::rests::lemma_left_later_rejects`.

## Handover (2)
Checked at 7f6958471 (phase-srv-int b79294b00 merged): `shell` whole on seed 0, largest `home_new::lemma_unsent_busy` 6.94M; `master::rests`,
`resting`, `home_end`, `critic::rests`, `critic::get::whole`, `critic::get::asleep`, `assembly` on seeds 1 to 4, largest
`home_end::lemma_stayed_till` 5.72M; the cheap gates; `cargo test --workspace`. Not run: ct-check, ct-binary, whole five seeds, mutants.

Next: the duties after a client first moved need the recovery lift over several paths (`home_ack::stands` has one address, `homed`, one path);
`Challenge` also needs the path histories, and row mm-earlier-answer (phase-cl-earlier).
