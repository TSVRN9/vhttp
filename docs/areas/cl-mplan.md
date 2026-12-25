# cl-mplan: finishing the master theorem by Sunday 2026-12-27

Plan and design only; no proof was written or run for it. Base: `phase-srv-int` 4ac9de577. Read with it: the heads of
fed, memturn, witness3, slotfix, quicens3, recov2, tlsens3 and owes2b as of 2026-12-25 00:00 UTC.
Names marked *new* are proposals. Sizes marked *est.* are read off the code and unproved.

**In short.** The memory bound of a turn can be finished by Sunday if M0 lands on Friday and M1 to M6 run in parallel; quic is the risk.
The RFC side cannot be finished whole by Sunday: `moves` (E6) and `asleep_ok` (E1, E3, E7) stand at the end of a chain of
four proofs, and some of their clauses need a ruling first. Section 5 says it plainly.

## 1. The memory bound: a proved peak per turn

### What is there

- Held between turns, proved (`theorem_mem_shipped`): at most `MEM_TOTAL` = 1,416,241,152 B, which is 102 connections of 13,774,848 B
  and tables of 11,206,656 B. Memory asked for and freed inside one turn is not in it. That is row mem-turn-peak.
- On memturn, `Budget` counts bytes asked for (`asked()`): `ask`, `ask_slots`, `CapVec::with_slots_b`; `mint` starts at 0.
- memturn's clauses for h3 have the form `owed(final, ask_z()) <= owed(old, ask_z())`: bytes are paid for by cost units, 1024 B a unit.

### Why bytes must not be paid for by cost units

| Constant | Units a turn | Bytes at 1024 a unit |
|---|---|---|
| shipped, `(MAX_POLLS+2) * c_turn_unit` = 1026 * 2^47 | 1.4e17 | 1.5e20 |
| cl-costmaster, fixed part 0xA600_0000 | 2.8e9 | 2.9e12 |
| h3 alone, 0x100 a byte, 1 MiB of events | 2.7e8 | 2.7e11 |

Even at 1 B a unit, costmaster's bound is about 1.6e11 B for a datagram of 65,535 bytes. So:

- The turn's peak does **not** depend on cost-turn-constant. The note in cl-memturn.md that slice 2 needs slice 3 is wrong.
- cost-turn-constant stays an open row of its own. cl-costmaster is 694 commits behind, 288 ahead, 403 files: not by Sunday.
- h3's clauses of slice 2b are true but of no use at the top. h3 needs the direct form too (M4).

### The design: a ledger of bytes, apart from the ticks

Every fn that takes a `Budget` says one of three things of `asked()`:

| Kind | Clause |
|---|---|
| K1, asks for nothing | `final(b).asked() <= old(b).asked()` |
| K2, constant | `final(b).asked() <= old(b).asked() + A` |
| K3, linear | `final(b).asked() <= old(b).asked() + A + k * d`, `d` a length in the requires |

A loop carries the same clause as its invariant. No fn speaks of ticks and bytes in one clause.

**Peak.** At any moment of a turn, bytes held <= bytes held at its start + bytes asked for since. The first is `MEM_TOTAL`, the second is
`asked()`. No `free` is needed, so the bound is over what is asked for, not over what is live at once.

**Per-kind caps, frozen first (M0), in the API's spec files.** All *new*:

| API | Caps |
|---|---|
| `quictls::api` | `m_accept(d) m_receive(d) m_pump() m_timeout() m_transmit() m_respond(r) m_body(d) m_cids() m_small()` |
| `ConnApi`, `H3ServerApi` | `m_c_*`, `m_h3s_*`, one for each method that allocates |
| `H3Api`, `TlsApi` | `m_h3_*`, `m_tls_*` |
| shell units | `m_datagram(d) m_timer() m_unit_pump() m_unit_transmit(k)` |

**Sum over a turn.** The calls are those `x_two` already counts (server.rs, units_g):

- at most 3 unit calls: a timer, then a datagram or a pump, then a timer again. Each is one connection call and the tail
  (one `poll_cid_updates`, `next_request`, at most `RESP_PER_UNIT` = 1 `send_response`, the retires);
- at most 2 transmits, each of at most `MAX_POLL_DGRAMS` = 673 datagrams and one empty poll;
- a receive that completes the handshake reads the same datagram again (`maybe_refeed`), a pump reads the stash (<= 65,535 B): count both twice.

So `m_turn(d, k) = A0 + A_in * d + A_out * k` (*new*), with `d <= 65,535` and `k <= 1346`; `TURN_MEM` (*new*) is its value there.

**Statement** (it only strengthens `master`):

- `Res` gets `asked: Seq<nat>`, one entry a turn, beside `steps`.
- *new* conjunct `peak_ok`: entry `i` is at most `m_turn(bytes received in turn i, datagrams sent in turn i)`.
- `theorem_peak_shipped` (*new*): at any moment of any turn, held <= `MEM_TOTAL + TURN_MEM`.
- `Server::turn`, `part` and `stop` ensure it. `turn` mints one `Budget` already; `halves` carries it.

**Lemmas** (*new*): `lemma_unit_asks` (as `lemma_unit_covers`), `lemma_two_asked` (as `lemma_two_sum`), `lemma_asked_max`
(`m_turn` rises in both arguments, so `TURN_MEM` bounds it), `theorem_peak_shipped`.

### Each step against the code

| Step | Holds today? | What is missing |
|---|---|---|
| `asked()` counts each allocation | No | The gate has a hole, below |
| turn mints one `Budget` and passes it on | Yes, `turn` to `halves` to the units | the clause at each level |
| tls takes a `Budget` | In part | 37 allocating fns do, 63 do not |
| quic takes a `Budget` | In part | on an allocating path 486 do, 210 do not (parse, protect) |
| crypto takes a `Budget` | No, 16 fns | the caller asks, by a table of sizes |
| the number of calls is bounded | Yes, `x_two`, `transmit_polls` | nothing |
| the state is within `MEM_TOTAL` at each view | Yes | nothing |

Fns reachable from `turn`, `part` and `stop` that lack a byte clause, counted by name (so somewhat high):

| Crate | Reachable | On an allocating path | Budgeted, no clause |
|---|---|---|---|
| quic | 1,299 | 696 | 590 |
| quictls | 129 | 84 | 117 |
| shell | 159 | 78 | 72 |
| tls | 281 | 100 | 47 |
| h3 | | 146 | all in the wrong form |
| crypto | | 16 | no `Budget` |

Most are K1, a one-line ensures. The work is in the loops.

**The hole.** `scripts/ask-sites.sh` on memturn passes a fn with an `owed` clause that does
`let mut v: Vec<u64> = Vec::new(); v.push(n);`. I added such a fn to a copy: "ask-sites: ok". With `v.reserve(9)` it fails, as it should.
The push resolves to the name of a workspace fn, `CapVec::push`, and counts as checked. So a `Vec` that grows is not reported.
Row mem-ask-sites is to be reopened; its text says pushes are checked. The fix owes an RCA (M0).

**The fix closes the class.** Constructors in byteq that take the `Budget` become the only route to an allocation:
`room::vec_b(n)`, `copy_b(s)`, `box_b(x)`, `push_b(v, x, cap)` (requires `v.len() < cap`, the capacity asked for at the start), or `CapVec`.
A token rule in the verified checker (`crates/textgate`, `file_ok`) refuses `vec!`, `with_capacity`, `Box::new`, `slice_to_vec`, `reserve`
and a push on a bare `Vec` in the `src/` of shipped crates outside byteq, with a list of exceptions that only shrinks.
Open: whether vstd says anything of `Vec::capacity`; I found no spec. If not, use `CapVec`. Do not write down how std grows a `Vec`: a new premise.

### Size (*est.*, the first task of M0 is to replace these)

| Part | Bytes |
|---|---|
| transmit, 1346 datagrams at <= 32 KiB | 43 MiB |
| receive, 65,535 bytes at about 1 KiB a byte (frame list 88 B a frame, tree nodes of small STREAM frames), read twice | 128 MiB |
| events: data 1 MiB, lists 7 * 336 slots of <= 1 KiB | 4 MiB |
| h3: 100 heads of about 39 KB | 4 MiB |
| TLS flight (67,322 B, a few copies), RSA | < 2 MiB |
| response pieces, <= 983,040 B a unit | 3 MiB |

Target `TURN_MEM` = 256 MiB; up to 1 GiB is acceptable (it is below what is held). A usual datagram of 1500 B gives far less, as the bound is linear.

Two reads for M0, because either would make a clause quadratic: `remove_hp` and `unprotect_kp` copy the packet, so check that none copies the
rest of the datagram for each packet in it; and that `gather_b` asks for the merged runs only.

### If the tight constant does not come out

- **F1, per call.** After a call returns, only the state and what it returned live. So peak <= the largest, over the calls of a turn, of
  (held at the call's start + asked in the call). That removes the factors 1346 and 3. It rests on locals being dropped at return. The reading of
  `mem_len` rests on the same, but the owner should rule on it (section 6, 1).
- **F2, quic not filled by Sunday.** Land the clauses crate by crate; each stands alone. mem-turn-peak stays open and names the files left.
  No peak is claimed.
- **F3, one constant too large to be worth stating.** State `m_turn(d, k)`, the linear bound, without `TURN_MEM`.
- Never: bytes through `x_turn`. A live meter with `free` needs costmaster's explicit frees: not before Sunday.

**Boot** is apart: its own mints (impl_units.rs, loader and route table), 33 allocation sites in the loader, and bignum loops that allocate at each
operation. No byte of the network reaches it. The bound of a turn does not cover it; the row stays open for boot, said so.

## 2. Briefs that can start now

Land in this order, each conflict met once: **fed is in tlsens3 and witness3**, so not by itself; tlsens3, witness3, slotfix, owes2b, quicens3, recov2, memturn.
By trial merges, tlsens3 with recov2 is the worst pair (16 source files); memturn meets the others in quic `close.rs`, `tx_build.rs`, `tx_collect.rs`.
Until then a brief starts on the head it names, and merges `phase-srv-int` when that head lands.

Each brief: rules of the roadmap; `scripts/dev.sh` on the fn, `quick.sh` before a commit; push at each step that builds; close or restate its rows.

### Memory

**M0, byteq, the gate, the caps.** Base memturn. *Everything else on memory waits for its signatures; half a day.*
1. Constructors `vec_b copy_b box_b push_b` in byteq, over `ask_slots`.
2. The textgate rule and its shrinking list; retire `ask_sites.py`'s claim on pushes; RCA; reopen mem-ask-sites.
3. The two reads named above. Then the caps `m_*` as closed-form spec fns with numbers, in the `api_spec` files.
4. Push the caps **before** 2 is finished: M1 to M7 need only their names and values.
Files: crates/byteq, crates/textgate, tools/ask_sites.py, new files `*/api_spec/mem_ask.rs`. It does not put clauses on the traits: the crate that proves one does.
Risk: a cap too low is found late. Leave a factor of 2, and let a filler raise a cap by message to M7.

**M7, shell and the statement.** Base memturn, after M0.3.
`Res.asked`, `peak_ok`, `lemma_unit_asks`, `lemma_two_asked`, `lemma_asked_max`, `theorem_peak_shipped`; clauses on 72 shell fns
(impl_units 17, dgram 13, server 12, tail 7, transmit 3 allocate). A critic: a turn that asks for more than `m_turn` is refused.
Until M6 has the trait clauses, work on the arithmetic and the K1 fns. Files: shell server.rs, units*.rs, theorem.rs, master.rs (`peak_ok` only).
Medium; low risk.

### RFC clauses

**R1, mm-rec-acts (B7, B8). The critical path: start first, strongest session.** Base recov2.
What an ACK acknowledges and what is lost, of the acts: an `Ack` or `Named` event is of a processed packet; the frame is of the last packet opened (`fated`);
`overtaken`; then `flight_bytes`, `cc`, `rtt` and `pto_at` of the acts are the connection's; then `settled`.
Order: `rtt` and `pto_at` first and push, as R7 waits for them.
Files: shell judged*.rs, acked_run.rs, woven.rs, recs.rs; quic api_spec/ld_*.rs; quictls qsg/acked.rs.
Large; high risk: `persistent_loss` and `cc` are folds over two logs. recov2's `woven::whole` is the induction to reuse.

**R2, four ensures of quic.** Base tlsens3 with owes2b merged.
mm-dgram-shape (a datagram has a packet; a 1-RTT packet is last), mm-initial-close (Initial keys go before the packet's frames are judged),
mm-close-gen and mm-update-acked (which packets were processed before a closing datagram; `Named` is of processed packets, `conn_rec_same` in the pump's ensures).
Each is an ensures and its lift. Files: quic conn/{tx_*,rx}.rs, api_spec/conn_step.rs, api_spec/h3s_ensures.rs (one clause); quictls keys*.rs, qsg/kp.rs; shell: a new lift file.
Small to medium; low risk. R1 uses `Named` of processed packets: do that one first.

**R3, closes for HTTP/3's reasons.** Base tlsens3.
cl-fed-closing: when quic closes, what h3 heard is still the first bytes of the streams' frames. Then mm-close-app and mm-end-h3 (D1, D2).
Files: quic h3s_*.rs, api_spec/h3s_closes.rs; quictls closing_h3.rs, qsg/feds.rs; shell heard*.rs, a new file for the closes. Medium; medium risk.

**R4, `received_ok` (E4).** Base quicens3 with witness3 and slotfix merged (slotfix with quicens3 is clean; witness3 conflicts in logrx.rs, reads.rs, master.rs).
e4-token-table (route's tokens are the slots' registered ones) first. Then all_opened and errors_seen over the lives from `drops_known`; the second pass, the
stash and the first datagram; gate-walk-ends (the walk stops at a packet in error). Files: shell taken.rs, came.rs; quic route/; quictls qsg/reads.rs, qsg/logrx.rs.
Medium to large; medium risk.

**R5, the parts of `life_ok` that need no other row.** Base `phase-srv-int`.
`tokens_ok` (cl-lift.md: provable now, the draws are apart), `ids_drawn_for`, `goaways_ok`; then `taken_rest` of cl-received
(the ID is ours; the first Initial is of 1200 bytes and has the client's SCID; generations rise). Each goes into `accounts_proved` by its own name.
Files: shell drawn.rs, id_nums.rs, lifted.rs (added lines only), two new files. Small to medium; low risk.

**R6, the other closes.** Base tlsens3.
mm-close-aead, mm-close-early, mm-close-milder; mm-close-ids up to the count that needs a ruling. The reason a close gives is one the acts show.
Files: quictls closing.rs, closing_tls.rs, closing_why.rs, why_known.rs, qsg/settle.rs; shell shut.rs. Not R3's files. Medium; medium risk.

**R9, silence and resets (D4, D5).** Base recov2 with slotfix merged.
mm-spent-silent (once the room is spent nothing goes out); mm-client-reset (`Act::Reset`: `on_reset_candidate` passes over an ID to which nothing was sent;
the code changes, so an RCA). Files: quic stateless.rs, conn/helpers.rs; shell units_g/dgram.rs, named.rs, amps.rs. Medium; medium risk.

**W, the statement is not empty.** Base witness3.
cl-witness: accepted histories W1 and W2 against the whole `accounts`, W3 if time is left. Every clause another brief finds too strict comes here with a history that
shows it, for a ruling; nobody edits a clause alone. Files: shell critic/get/*, critic/*. Medium; low risk.

**Who may edit `master.rs`, `lifted.rs`, `story.rs`:** everyone adds lines (one conjunct in `accounts_proved`, one lemma call); the proof is in a file of its own.

**Memory and RFC briefs share files of quic and quictls.** M1 to M6 add one ensures line and a loop invariant to a fn whose body an RFC brief may be changing.
They cannot be kept apart by file. So: the RFC brief owns the body, and puts its proof in a new file; the memory brief touches only signatures and invariants, one
commit a file, merged daily; on a conflict both lines stay.

## 3. Briefs that wait

Sizes (S, M, L), risks and days here and below are my judgement from the code and the notes, not measured.

| Brief | Waits for |
|---|---|
| M1 to M6 | M0's caps (M0.3) and constructors (M0.1) |
| R7 | the log-time part: nothing; `kept_for`: R1's `rtt` and `pto_at` |
| R8 | fed landed (in tlsens3 or witness3); R3 for h3's exceptions |
| R10 | R1, R7, R8, and rulings 2 and 3 |
| R11 | R2, R5, R9 |
| R12 | R10, and ruling 4 |
| F | all of them |

**M1, quic: receive and parse.** 210 fns on allocating paths take no `Budget`; most are here. Thread it through, or have the caller ask for the size in the spec table.
Crypto keeps its signatures (ct-check pins them): the caller asks. Files: quic frame, payload, header, hp, pkt_ct, protect*, datagram, frags/, reassembly, crx, crypto_stream, ack*, pipeline, conn/rx*.
Bound: K3 in the packet's length. The frame list first: it is the largest term of `A_in`. Large; high risk.

**M2, quic: send and recovery.** Files: conn/tx_*, conn/rec_*, streams/{poll,send}, send_stream, sent_store, codec_c, rec_frames, recovery/.
Bound: K2 for a datagram of at most 1200 bytes; loss and ACK processing K3 in the packets named. About 100 allocating fns. Large; medium risk.

**M3, quic: the rest.** Files: conn/{accept,tls,cids,timers,close,app,poll,api_impl}, cid*, route/, streams/{recv,map,emap}, tp*, stateless, and every quic file that M1, M2 and M5 do not name. conn/api_impl gives the `ConnApi` clauses, so it is last.
About 130 allocating fns, most K2. Large; medium risk.

**M4, h3.** 137 budgeted fns have the `owed` form; give each the direct one beside it. Do not remove the old: no ensures is weakened. Use the same proofs with `asked()` for `owed`.
Head blocks: K3 in the block's length; one event list per call. Files: crates/h3. Medium; low risk. Best first proof that the form works.

**M5, quic: h3s_\*.** `m_h3s_*` from M3's and M4's caps; needs their numbers, not their proofs. Files: h3s_*.rs, h3_server_api.rs. R3 is in these files: rule at the end of section 2.
About 85 fns. Medium; medium risk.

**M6, tls and quictls.** tls: the flight (18 fns) and `hs_exec` (17) K2; `ch_parser` and `ext` (19 without a `Budget`) K3 in the ClientHello. Then quictls: 117 fns with no clause,
and the clauses of its API that M7 uses. Files: crates/tls, crates/quictls/src/qsg. Medium to large; medium risk. Split in two if a session is free.

**R7, e5-deadlines (`gone_ok`, `Wake`).** `idle_at` and `end_at` as functions of the acts. `SpecOutDatagram` has no time, so either the log gets one or the fold runs over the units, which
have it; take the second, as it changes no quic type. `kept_for` needs R1. Files: shell ended.rs, timers.rs, wake.rs, a new file; quic conn/timers.rs (ensures). Medium; medium risk.

**R8, cl-fed-duties (E2).** At a wait no `Reply`, `Read`, `Fin`, `Tls` or `Crypto` duty is open: `fair::sleep_ok` as facts of the acts, and h3's exceptions (stream_stopped, turned_away,
over_their_limit, clogged). Files: shell fair.rs, fed*.rs, waits.rs, a new file. Medium to large; medium risk.

**R10, owes-lift, so `asleep_ok` (E1, E3, E7).** The duties left, by the table of cl-owes.md, one lemma a duty. `Settle` and `Persist` are R1's `settled`. An ACK owed: `RecvPns` within `ack_room`.
The exceptions mm-stream-held and mm-held-records need rulings first. `Challenge`: mm-left-path. Files: new shell files, challenged.rs. Large; high risk.

**R11, `act_ok` put together.** B1 and B10 left over (ACK delay of 1-RTT; one ID, one number; active_connection_id_limit; the frames `causes_kept` leaves out), and `sent_allowed`'s sizes,
`fresh_ok`, window, burst and paths. Make one lemma per arm of `act_ok`, then `lemma_act_ok` by cases. Write the skeleton with the arms that are proved as soon as R5 lands: it shows what
is missing. Files: new shell act_ok*.rs. Large; high risk.

**R12, moves-lift (E6).** `moves` from `asleep_ok` and the rotation `fair::slot_at`. A bad draw costs a slot a round, which `moves` does not price. `no_wait_over` is ensured by
`run_host` only. Files: a new shell file, fair.rs, turns.rs. Medium once R10 is there; high risk.

**F, the end.** `accounted_by` takes `accounts` in place of `accounts_proved`; `boot`, `turn`, `part` and `stop` ensure `master`; docs/master-theorem.md, TRUSTED.md and the critics follow.
Small. One session, last.

## 4. What stands between `accounts_proved` and the theorem

In flight means proved on a branch, not landed. I read those branches' notes and rows; I did not run their proofs.

| Clause | In flight | Still missing, with its rows | Brief | Size | Risk |
|---|---|---|---|---|---|
| A1 frames heard are read | fed `reads_heard` | cl-fed-duties | R8 | M | medium |
| A3 replies | fed `replies_owed` | the duty, E2 | R8 | M | medium |
| B1, B2 packets, wire | owes2b: `dgrams_sealed` of every datagram | sizes, 1200 bytes; mm-dgram-shape | R2, R11 | M | low |
| B4, B5 keys | tlsens3 `gens_led`, `keys_in_use` | mm-close-gen, mm-update-acked, mm-initial-close | R2 | S | low |
| B6 amplification | recov2 `amp_kept` | the paths of `sent_allowed` | R11 | S | low |
| B7, B8 loss, congestion, PTO | recov2, over `woven::whole` | **mm-rec-acts** | R1 | L | high |
| B10 other frames | | ACK delay, IDs, limits, the other frames | R11 | M | medium |
| `tokens_ok`, `ids_drawn_for`, `goaways_ok` | | the lifts | R5 | S | low |
| C1, C3, C4 TLS | fed `crypto_given`, `crypto_said`, `params_told` | the duties `Tls` and `Crypto` | R8 | M | medium |
| D1, D2 closes | tlsens3 `closes_known`, `errors_end` | cl-fed-closing, mm-close-app, mm-end-h3 | R3 | M | medium |
| D1, D2 closes | the same | mm-close-aead, -early, -ids, -milder | R6 | M | medium |
| D4 silence | recov2 `room_kept`, slotfix's slots | mm-spent-silent, cl-stash-cleared | R9 | M | medium |
| D5 reset by the client | | mm-client-reset | R9 | S | medium |
| E1, E3, E7 no duty at a wait | owes2b, quic's side | **owes-lift**, mm-left-path, mm-stream-held, mm-held-records | R10 | L | high |
| E2 replies in time | fed | cl-fed-duties | R8 | M | medium |
| E4 `received_ok` | quicens3 `drops_known`; slotfix | e4-token-table, cl-quicens2, gate-walk-ends, cl-received | R4, R5 | L | medium |
| E5 `gone_ok`, `Wake` | recov2, in part | e5-deadlines | R7 | M | medium |
| E6 `moves` | | moves-lift | R12 | M | high |
| Memory at a view | landed | mem-exact-flag, mem-with-cap, mem-per-address | M7, ruling 7 | S | low |
| Memory in a turn | memturn, slices 1 and 2 | mem-turn-peak, mem-ask-sites | M0 to M7 | L | medium |
| `cost_ok` | landed; the constant is large | cost-turn-constant | none | L | high |
| Not empty | witness3 | cl-witness W1 to W3, cl-witness-audit | W | M | low |

Not needed for the theorem as stated, open in quic: dq-lost-in-poll, dq-second-probe, dq-ack-path, dq-size-close, dq-evict-as-lost (ruling 6); and four rows where the clause is
stricter than the RFC: mm-one-cc, mm-replace-ids, mm-stale-token, mm-token-validates. cl-exact (that the names are the only choice) also stays open.

**The spine:** mm-rec-acts (R1), e5-deadlines (R7), owes-lift (R10), moves-lift (R12), F. No step of it can start its last part before the one before has pushed.

## 5. What cannot be done by Sunday, and why

- **`accounts` whole, so `master` in `turn`'s ensures.** The spine is four proofs in a row, two of them large and at high risk, and the ends of two wait for rulings. Three days hold R1, most of R7,
  and a start on R10. I expect `asleep_ok` and `moves` to be open on Sunday, and `act_ok` to lack an arm or two.
- **cost-turn-constant.** A tight constant is on a branch 694 commits behind. `cost_ok` is proved with the large one.
- **The peak at boot.** 33 sites and the bignum loops; nothing waits for it.
- **At risk, not ruled out: the peak of a turn.** Quic alone lacks a clause on about 590 fns. Decide on Saturday 18:00 UTC: if M1 or M2 has less than half its files, take F2.
- **W3** of cl-witness, unless R-briefs end early.

What Sunday can have: every `accounts_proved` conjunct of the seven RFC branches; with R2, R3, R5 and R6 most of B4, B5, D1, D2 and the easy parts of `life_ok`; probably `received_ok`; the peak of a turn.
Each is a conjunct of its own in the shipped `ensures`. The theorem then says exactly those, and docs/master-theorem.md must say that `life_ok` and `moves` are open.

**Days.** Friday: land the eight; M0, M7, R1 to R6, R9, W start. Friday evening: M1 to M6. Saturday: R7, R8, the skeleton of R11. Sunday: M7's sum, F as far as it goes.
Eight sessions first (R1, R2, R3, R4, M0, M7, R5, W), then six for M1 to M6. With fewer, drop from the end: W, R9, R6.

## 6. For a ruling

None of these is planned as a change. Each says what is asked.

1. **Peak per call (F1).** May "held" at a call's end be read as the state and what the call returned, as `mem_len` reads it at a turn's end? Needed only if `TURN_MEM` comes out above 1 GiB.
2. **MM-101, MM-102** (mm-stream-held, mm-held-records). `asleep_ok` calls a lawful wait a debt. The rows show the histories. R10 cannot finish without an answer.
3. **cl-witness-audit O1, O9 to O13.** Is a datagram in the turn a connection is born owed anything; is a spare ID owed for two; may a close go unsent (`gone_ok`); must a stopping server
   send GOAWAY; what is the ground for CONNECTION_REFUSED.
4. **The price of a bad draw in `moves`.** Either the code draws again without losing the slot, or `moves` counts it.
5. **mm-close-ids.** Two counts of connection IDs, the RFC's and quic's `frame_may`; which one is the cause of CONNECTION_ID_LIMIT_ERROR.
6. **dq-evict-as-lost.** RFC 9002 §6.2 says a PTO MUST NOT mark packets lost. I recommend changing the code.
7. **mem-per-address.** Is a bound for each client address wanted, beside the total.
8. **Crypto's sizes.** May the caller ask for them by a table, the table's truth an open row, so that ct-check's pins stay? Otherwise 16 crypto fns take a `Budget`.
