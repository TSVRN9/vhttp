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
