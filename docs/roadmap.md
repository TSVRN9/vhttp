# Roadmap

Every phase this project has named, its status and the order of the open ones. Open work items are rows of
`docs/carryovers.tsv` (`#id owner status evidence source text`); each row's owner is an id of the table below.
`scripts/carryovers.sh` (run by `scripts/verify.sh`) fails when a `merged` phase owns an `open` row, when a row's owner
is not in this table, when a closed row's evidence does not resolve, when a row present in an earlier copy of the tsv
is deleted (closing is a status change), and when a `TRUSTED.md` row's removal cell names neither a phase below nor
`never (` and a reason.

Status: `merged` (on main; the plan / merge cell names a commit that is an ancestor of HEAD, normally the merge;
a phase once `merged` stays `merged`, and every first-parent `Merge phase-<id>` commit needs `<id>` merged), `in progress` (a branch exists), `planned` (a plan file
exists, no branch), `unplanned` (named in a spec, a plan's binding notes or the audit, no plan file yet). Order is
the owner's decision on audit F11 (2026-11-09): Phase 6 lands before the parts of 9b/9c that touch the `conn.rs`
send and recovery paths; parts of 9b/9c that do not touch them may go earlier. Plans are in `docs/superpowers/plans/`.

| id | title | status | order | plan / merge |
|---|---|---|---|---|
| 0-1 | toolchain, workspace and `wire` varint | merged | - | `2026-10-27-phase-0-1-toolchain-and-varint.md`; committed on main, last 0cb40c1 |
| 2a | h3 frame and QPACK codecs | merged | - | `2026-10-27-phase-2a-h3-qpack-codecs.md`; 9896ba9 |
| 2b | h3 connection layer | merged | - | `2026-10-27-phase-2b-h3-connection.md`; b9ecfd1 |
| 3a | crypto specs and RustCrypto shims | merged | - | `2026-10-27-phase-3a-crypto-specs.md`; a699c14 |
| 3b | QUIC codecs | merged | - | `2026-10-27-phase-3b-quic-codecs.md`; 670eeb7 |
| 3c | QUIC streams and flow control | merged | - | `2026-10-28-phase-3c-quic-streams.md`; 9d1f943 |
| 3d | QUIC connection building blocks | merged | - | `2026-10-29-phase-3d-quic-connection.md`; 2331373 |
| 3d2 | QUIC Connection and the H3 adapter | merged | - | `2026-10-29-phase-3d2-quic-connection-integration.md`; e234106 |
| 3e | packet protection and the server shell | merged | - | `2026-11-03-phase-3e-packet-protection-shell.md`; bc037c9 |
| 4a | TLS 1.3 message codecs | merged | - | `2026-10-28-phase-4a-tls-codecs.md`; 204a1cd |
| 4b | TLS 1.3 server handshake | merged | - | `2026-10-28-phase-4b-tls-handshake.md`; 1f49e01 |
| 4c | QUIC-TLS glue, shell, first interop | merged | - | `2026-11-05-phase-4c-quic-tls-glue.md`; 362cea1, quiche 3f86b38 |
| 4d | QUIC key update and AEAD limits | in progress | 8 | `phase-p4d-fill2`: KeyPhaseApi filled, ACK scan charged, `next_secret`/`next_keys`, mutant rows; `phase-p4d-if3`: QuicServer-level key-phase interface (specs, 7 SC-STUB); next: fills P4D-PIPE (quic) and P4D-QSG (quictls) in parallel |
| 5a | verified SHA-256, HMAC, HKDF | merged | - | `2026-10-28-phase-5a-hash-kdf.md`; 2c51c3a |
| 5b | verified AES-128 and GCM | merged | - | `2026-10-28-phase-5b-aes-gcm.md`; 95a560d |
| 5c | verified P-256, ECDH, ECDSA | merged | - | `2026-10-28-phase-5c-p256.md`; ce000b2 |
| 5d | P-256 group law | merged | - | `2026-10-28-phase-5d-group-law.md`; 919aa16 |
| 5e | verified RSA-PSS signing, vectors | merged | - | `2026-11-02-phase-5e-rsa-vectors.md`; de3ff96 |
| 6 | loss recovery and congestion control (RFC 9002) | in progress | 5 | `2026-11-14-phase-6-recovery.md` |
| 7a | binary CT gate and timing tests | merged | - | `2026-11-03-phase-7a-binary-ct-gate.md`; cf48393 |
| 7 | full conformance and browsers (rest of Phase 7) | unplanned | 9 | none; design spec `:120-122` |
| 8a | verified constant-time checker | merged | - | `2026-10-28-phase-8a-ct-checker.md`; ab6434e |
| 8b | verified step-bound analyser | merged | - | `2026-10-28-phase-8b-cost-analyser.md`; 8519022 |
| 8c | verified MIR front end | merged | - | `2026-11-03-phase-8c-verified-front-end.md`; 65500e1 |
| 8d | verified MIR evaluator | merged | - | `2026-11-05-phase-8d-mir-evaluator.md`; 73e093e |
| 9r | RCA catalog and first class catches | merged | - | `2026-11-06-phase-9r-rca-catches.md`; fef483a |
| 9r2 | class catches in verify.sh | merged | - | `2026-11-07-phase-9r2-class-catches.md`; ec7427e |
| 9r3 | audit gates and the roadmap | merged | - | `2026-11-09-phase-9r3-audit-gates-and-roadmap.md`; 13a423d |
| 9a | acceptance pilot, Tasks 0-4 and 6 | merged | - | `2026-11-05-phase-9a-acceptance-pilot.md`; 8cbb45e |
| 9a2 | acceptance pilot, Tasks 3b, 5, 3c' (sparse CRYPTO store) | merged | - | `2026-11-05-phase-9a-acceptance-pilot.md`; 9438a61 |
| 9b | spec-only acceptance lemmas, rule 2(b) | unplanned | 4 (P3), 6 (P4) | none; Phase 9 spec `:50`, `:131-141` |
| 9b1 | a Frags index: the out-of-order CRYPTO store on a verified AVL of chunks, cost proved per call (C15) | merged | 4 | `2026-11-12-phase-9b1-frags-index.md`; 31c631b |
| 9b2 | verified byte queue and lazy delivery (`crates/byteq`, `quic::ring`): CryptoStream, HsReader, the TLS transcript, SendStream, Reassembly, `pump_backlog` | merged | - | `2026-11-13-phase-9b2-byte-queue.md`; 5f1d93a |
| 9b3 | h3 input costs: cookie merge linear, SETTINGS duplicates by merge sort, frame buffers on `ByteQueue`, stream table on `byteq::avl`, completed-frame work proved linear | merged | - | `2026-11-14-phase-9b3-h3-input-costs.md`; 9b1 spec D10 (owner decision 2026-11-12); `docs/rca/2026-11-12-cost-sweep.md`; 57b98ba |
| 9b4 | the remaining sites of docs/rca/2026-11-12-cost-sweep.md (server conns table, tls ext bitmap, ack/inflight/route tables, builders) and the sweep as a gate; a semantic check of 9b1's cost charge (MIR-step bounds for Frags::insert/after_insert/take_front by ctmir's verified cost analysis, or a ghost-cost discipline Verus enforces) | in progress | 4 (after 9b1, before Phase 6) | `2026-11-14-phase-9b4-remaining-costs.md` (spec and plan); 9b1 spec D10 (owner decision 2026-11-12); `docs/rca/2026-11-12-cost-sweep.md` |
| 9b5 | incremental parsing: TLS handshake messages, h3 frames and QPACK field sections parsed as bytes arrive, so no call does more than O(d + log n) | in progress | 4 (after 9b4, before Phase 6) | `2026-11-14-phase-9b5-incremental-parsing.md` |
| sc | scaffold: every remaining interface specified and stubbed top-down from the end-to-end theorem, bodies filled against frozen interfaces; supersedes 9b4's Tasks 4-16 and 9b5's Tasks 8-fix to 19 | merged | 4 (after 9b2 and 9b3 merge) | none; scaffold design spec of 2026-11-21 (drafting); plan `2026-11-21-scaffold-foundation-and-contracts.md`; merged a6bd0ba4 |
| mint | delete `byteq::budget::mint_transit` and the pre-D3 wrappers `ByteQueue::push_slice` and `take_front`: every caller in h3, quic, tls and quictls holds a `Budget` of its own (the `_b` twins), closing the TRUSTED.md row | merged | 1 (next) | none; sc FD-7 / Task 17 last lane; merged 1f8ab6e0 |
| ctmir-fix | CTMIR-ATTACK findings closed: secret shapes declared (`shapes_ok`, `ct::secret_shape_public`; A1) and declassify sites proved complete in `report_sound`, listed once and matched 1:1 with TRUSTED rows (A2) | merged | 1 | none; ledger COORD-CT92/CT96; merged a52a33b2 |
| 9c | frame errors, h3 to quic closes, tls own limits | unplanned | 4 (parts that touch no `conn.rs` send or recovery path), 6 (the rest) | none; Phase 9 spec `:51`, `:143-161` |
| 9t1 | `decode_crate` functional | unplanned | 7 | none; Phase 9 spec `:271` |
| 9t2 | `mir_run` fuel monotonicity | unplanned | 7 | none; Phase 9 spec `:272` |
| 9t3 | quic packet protection and tls glue as CT roots | unplanned | 7 | none; Phase 9 spec `:273` |
| 9t4 | cost bounds for network-driven fns | unplanned | 7 | none; Phase 9 spec `:274` |
| 9t5 | `respond`'s Busy ordering proved | unplanned | 7 | none; Phase 9 spec `:275` |
| 9t6 | never-Stuck for bounded roots | unplanned | 7 | none; Phase 9 spec `:276` |
| 9t7 | ct-front's `main` and ct-check.sh's decisions in verified code | unplanned | 7 | none; review I3 of 9r3 Task 5 (TRUSTED.md `:46`) |
| 9t8 | vest_lib's escapes verified in-tree | unplanned | 7 | none; controller ruling, 9r3 Task 5 fix round 1 (TRUSTED.md `:28`) |
| 9t9 | crypto trust items proved: declassified outcomes, constants | unplanned | 7 | none; review I3 and controller ruling, 9r3 Task 5 fix round 1 (TRUSTED.md `:52-58`, `:66`, `:69`) |
| conn-if2 | spec-only conn interfaces for phases 6, 10a, 4d and 9c (13 SC-STUB contracts; the fills close them) | merged | 5 | none; ledger COORD-CT117, `.superpowers/sdd/2026-11-21-scaffold/conn-if2.md`; merged c17dd368 into phase-srv-int (stubs: main takes it only after the fills close them) |
| p6-fill | phase 6 fills: active-path amp blocking, RFC 9000 §9.4 RTT half, RFC 9002 row citations; bind-path-amp, bind-sent-size (RCA 2026-12-20) and req-6's rows 5.1, 6.2.4, 7, 7.7 left open | merged | 5 | none; merged 85afd87d into phase-srv-int; `.superpowers/sdd/2026-11-21-scaffold/P6-FILL-report.md`; branch phase-p6-fill |
| p6-ack | sc-cf-ack-process: every incoming ACK range processed (MAX_ACK_RANGES_IN removed; the range walk charged to the frame's bytes), completeness of the range walk proved, the receive side's forgetting cited sound | merged | 6 | none; ff2e7e60 for phase-srv-int; `.superpowers/sdd/2026-11-21-scaffold/P6-ACK-report.md`; branch phase-p6-ack |
| p6-fill6 | bind-sent-size steps A and B: every `rs` mutator keeps `parts::sizes_ok` (`sizes::rs_sub`), `built_sizes` threaded through the build chain to `commit_datagram`, `build_close`'s send split out (`send_close`); finished by p6-sent | merged | 5 | none; `.superpowers/sdd/2026-11-21-scaffold/P6-FILL-6-report.md`; branch phase-p6-fill6 ad409d90 |
| p6-sent | bind-sent-size closed: a datagram's packets are recorded in one pass once it is padded (`record_built_b`, `conn/tx_record.rs`, ruling COORD-CT121), so every packet in flight is recorded at its length on the wire and the padding is inside `bytes_in_flight` and the window and burst checks (`flight_counted`); the grow layer deleted | merged | 5 | none; `docs/rca/2026-12-20-sent-size-before-padding.md`; branch phase-p6-sent deb81dd5 |
| bind-path-amp | bind-path-amp closed: PATH_CHALLENGE and PATH_RESPONSE datagrams recorded, counted in `bytes_in_flight` and held to their path's window and the burst limit (`path_counted`, `conn/tx_record.rs`); a path's owed responses share one datagram, and `conn_inv` holds `resp_ratio_ok` (19:1 at most, was 77:1); RFC 9002 rows 7 and 7.7 cite it | merged | 5 | none; `docs/rca/2026-12-21-path-datagrams-uncounted.md`; branch phase-bind-path-amp 2d347bea |
| req6-lift | req-6 closed: `rs_on_ack` exact at the store (`ack_exact`, `conn/ack_exact.rs`, ruling P6ACK-R2); RFC 9002 rows 5.1 (a sampled record is ack-eliciting, `rec_of`) and 6.2.4 (an owed probe is spent only on an ack-eliciting packet of its space, `probe_in`) cite proofs | merged | 5 | `6fbc8094` |
| p4d-if3 | spec-only QuicServer key-phase seam for 4d (receive walk, datagram seal, ConnKpApi, H3sKpApi, qs_kp; 7 SC-STUB bind-4d) | merged | 8 | none; ledger P4D-IF3-R1..R10, `.superpowers/sdd/2026-11-21-scaffold/P4D-IF3-report.md`; merged 3c9cffd4 into phase-srv-int (stubs: main takes it only after the fills close them) |
| p4d-pipe | 4d quic fill, parts 1-2: `ConnKpApi for Connection`; the receive walk `open_datagram_kp_b` and the seal `protect_datagram_kp_b` (protect_kp.rs); walk and seal lemmas in p4d_pipe.rs; `KeyPhaseApi::failed`/`sent`; mutants P4D-M3, P4D-M4 | merged | 8 | none (`h3s_kp.rs` is row p4d-h3skp); ledger P4D-PIPE-R1..R3, P4D-PIPE2-R1..R3, `.superpowers/sdd/2026-11-21-scaffold/P4D-PIPE-report.md`, `P4D-PIPE-2-report.md`; on phase-p4d-pipe2 from 222f465e (the merge commit replaces it) |
| p4d-h3skp | 4d quic fill, part 3: `impl H3sKpApi for H3ServerG` (h3s_kp.rs: accept_kp, receive_kp, refeed_kp, protect_kp, kp_inputs; the 5 SC-STUB bind-4d closed), sharing `receive_rx`/`refeed_rx` with today's `receive`/`refeed` | merged | 8 | P4D-QSG (quictls), which also calls `lemma_rx_kp_none` and `lemma_protect_kp_len`; `.superpowers/sdd/2026-11-21-scaffold/P4D-H3SKP-2-report.md`; on phase-p4d-h3skp2 from 9871f150 (the merge commit replaces it) |
| p4d-h3skp2 | 4d quic fill, part 3, second run: the branch that filled p4d-h3skp's five stubs (the first run ended with a design only) | merged | 8 | `d5192809`; ledger COORD-CT120a, `.superpowers/sdd/2026-11-21-scaffold/P4D-H3SKP-2-report.md` |
| p4d-qsg | 4d quictls fill: `QuicServerG` with the key phase (`qsg/kp.rs`, `receive`/`accept`/`transmit`/timers/`pump_backlog` over `H3sKpApi`, AEAD_LIMIT_REACHED), `KeyPhaseApi::phase`; the 4d step relations swapped in | merged | 8 | `b2dfe707`; `pump_step` states nothing about the key phase beyond `qs_inv` (named gap QT-*: the composition of the CRYPTO feed, the stash's refeed and `backlog_step`); `lemma_ku_err_closes` after 9c; `.superpowers/sdd/2026-11-21-scaffold/P4D-QSG-report.md` |
| cl-uncalled-h3 | sc-proof-uncalled for `crates/h3`: 12 of its 15 parked proof fns called where they carry a guarantee (`H3Api::lemma_wf` states `h3_ctrl_ok`, `SectionDec::finish` the unlimited decoder's result) or deleted as redundant; `lemma_h3_drain_live`, `lemma_send_open_kept` and `sat_H3Api` stay listed with their reasons; MAX_UNCALLED 218 | merged | 8 | `4a7da1dc` |
| 10a | admission and bounds | unplanned | 6 | none; audit F2, F10, F14, F15 |
| 11 | composed end-to-end theorem | unplanned | 10 | none; audit F8 |
| 12 | production readiness | unplanned | 11 | none; audit F10 |
| t1 | toolchain upgrade procedure (design only) | unplanned | - | none; audit F12 |
| q1 | scripts/quick.sh, a scoped inner-loop check (owner request 2026-11-10) | merged | - | none (owner request); ef028ea |
| q2 | mutants.sh run in parallel worktrees (owner request 2026-11-10) | merged | - | none (owner request); 8f50ea8 |
| cl-uncalled-crypto | sc-proof-uncalled, crates/crypto and crates/loader: of their 13 parked proof fns, 2 called (`lemma_b_range`, `lemma_config_wf`), 10 deleted as restatements, `lemma_n_prime` kept with its reason; MAX_UNCALLED 230 to 218 | merged | 8 | `6294a664`; branch `phase-cl-uncalled-crypto`; sc-proof-uncalled stays open (other crates' parked lines) |
| cl-unc-ctcore | sc-proof-uncalled for `crates/ctcore`, first item: two parked proof fns called | merged | 8 | `d37e5e98` |
| cl-tlsrlimit | rlimit: `tls::ch_raw::lemma_rw_entry` split under the cap on seeds 0-4 | merged | 8 | `7b60a624` |
| rlimit-seeds | rlimit: `push_w_b` and `add_built_b` split under the cap on seeds 0-4 | merged | 8 | `521f1f31` |
| cl-tlsscope | rca-rfc-scope (C20): `TlsApi::on_crypto` also ensures its alert is one an RFC rule, transcribed with its scope, allows | merged | 8 | `c9de40f1` |
| cl-busy | mem-busy: the shell's response ordering after a `Busy` refusal is proved (`h3s_next_req`, `shell_answered`) | merged | 8 | `8b812db0` |
| cl-vest | `crates/h3` no longer imports vest_lib; deps-allow narrowed | merged | 8 | `71c0610a` |
| cl-shellcost | shell ring, slot and `path_for` costs charged and proved (cost sweep S3-S5) and the event-list drop (S7) | merged | 8 | `99dd7b5f` |
| cl-streamfc | STREAM flow control and final size both ways at RecvStream, Streams and Connection (RFC 9000 §4, §4.5; closes `mem-stream-fc`) | merged | 8 | `a16f359b` |
| cl-decodecrate | tr-45: `decode_crate` is functional and the dump's bytes determine the crate (`theorem_dump_crate`) | merged | 8 | `db3fbc42` |
| cl-fuelmono | tr-49-fuel: `mir_run` fuel monotonicity; `ct_mir` over two independent fuels | merged | 8 | `2323cb33` |
| cl-unc-quic | sc-proof-uncalled for `crates/quic` | merged | 8 | `753ab744` |
| cl-unc-tls | sc-proof-uncalled for `crates/tls`, quictls and shell | merged | 8 | `b8546607` |
| cl-unc-ctmir | sc-proof-uncalled for ctmir and loader (19 relabelled `fact_*` rows kept parked until each is instantiated) | merged | 8 | `f3a136ae`, `dae78e22` (sc-proof-uncalled for ctmir: the other 21 semantic facts called on a built crate) |
| cl-stuck | tr-49-stuck (part): bounded roots never run out of fuel above their bound (`total_mir`) | merged | 8 | `faa3286b`, `489890c1`, `c147a7e1` (a typed body is Stuck only on UB); (tr-49-stuck (part): `Out::Panic` split into `Panic` and `Stuck`) |
| cl-rfcqverus | sc-rfcq (pilot): `allowed_ack_largest_err` checked by Verus through `ConnApi::on_datagram`; design in docs/design/rfcq-verus.md | merged | 8 | `7bbcf7f0`, `82f8fc8a` (RFCQ-M1's regex, design note) |
| cl-decodecost | tr-51 (h3 part): every frame and field-section decoder states its cost | merged | 8 | `8842016f` |
| cl-duvet | Phase 7 exit (part): duvet annotations; mem-naming and mem-duvet-7541 closed | merged | 8 | `f91a3914` |
| cl-x86-inventory | inventory of the shipped x86-64 code (docs/x86/inventory.md) | merged | 8 | `0a7e2db5` |
| cl-hsdeadline | aud-F2: a handshake deadline set at accept and never refreshed, with a proved close | merged | 8 | `e8bc858e` |
| cl-evidence | carryovers: `commit:` evidence must be an ancestor of HEAD; aud-F6 reopened; quictls refusal witnesses restored | merged | 8 | `f8ccb577` |
| cl-ctfront | tr-46: ct-front's decisions and the shipped build's claims in verified code (`ctmir::front`, `ctmir::claim`) | merged | 8 | `0850fb3a` |
| cl-cryptotr | tr-52-58, tr-67, tr-70: outcome declassifies proved the return; SHA-256 constants and P256_P derived | merged | 8 | `bf55e200` |
| cl-textgate | the conflict-marker, escape and pin gates decided by a verified crate (`textgate`); no derived Debug on a type holding a key or reset token (cat-C17) | merged | 8 | `d5f05977` |
| cl-accept-h3 | cat-C5 and cat-C7, h3 parts: every h3 error site carries an `allowed_*err` clause, and each violation RFC 9114/9204 says MUST close closes with its code | merged | 8 | `920d2964` |
| cl-accept-quictls | cat-C5 and cat-C6, quictls parts: every refusal predicate has a proved non-vacuity witness and a mutant; pump_backlog's contract names its steps, so each close carries its step's code; `on_complete` stays Open, its INTERNAL_ERROR allowance deleted | merged | 8 | `66be3105`, `8642692a`, `7eacd985`, `0495af61` (the refusal predicates are `allowed_qs_*_err`, read by the acceptance and rfc-quantity gates) |
| cl-digestkey | aud-F16 part: ct-binary keys imported anonymous constants by content (section, size, bytes, relocations) in place of LLVM's module-hash suffix | merged | 8 | `ae036546` |
| cl-shellcheck | every gate runs under `#!/bin/bash --posix` and passes the pinned ShellCheck (0.11.0), both in lint-scripts.sh | merged | 8 | `6e66281c` |
| cl-e2e | tr-38: RFC 9000 §9.5 proved over `out_log`'s history of sends, a conjunct of `conn_inv`, for each CID the peer issued once; its TRUSTED.md row deleted | merged | 8 | `4fb83d73` |
| cl-shellrows | tr-66, aud-F14, aud-s3, req-10a: every timer proved armed and a due one moved past the clock (`shell::wake`); `scripts/shell-calls.sh` scans crates/os's calls | merged | 8 | `42890082` |
| cl-kpclose | qt-pump-kp: `pump_step` states the key phase across a pump; RFC 9001 §6.1's MUST retain old keys until a packet under the new ones is opened (RCA old-keys-dropped-early) | merged | 8 | `ae8f97c1` |
| cl-depsgate | x-dep-bump, x-dev-deps: deps-gate allow-lists dev- and build-dependencies and pins version, source and checksum of every package in Cargo.lock and the CT tools' locks | merged | 8 | `296400a9` |
| cl-zeroise | tr-43 (part): `byteq::wipe` zeroes crypto's and tls's named secret buffers, each write's effect proved | merged | 8 | `6c5bcb2b` |
| cl-taint | sc-ct-taint (part): writes through a punned pointer into a buffer's length are checked (`taint::pun_ok`), and a root's Vec lengths follow from ct-check's `shape_eq`; the three sc-ct-taint rows stay open | merged | 8 | `44432190` |
| cl-seedfast | the seed gate shares one Verus front-end run between its seeds (`tools/rlreplay.py`); a seed that does not replay exactly gets its own Verus run | merged | 8 | `51ddd01b` |
| cl-gatebits | sc-mutant-compile, r9a2-plan-mut, cat-C4, cat-C2, aud-s1: `mutants.sh check` type-checks patches, planned mutants tied to the registry, the missing gate demos, a doclint gate, quotes and citations must state a rule | merged | 8 | `ab8df19c` |
| cl-quicct | tr-42 (part): every packet number is sent in 4 bytes, so nothing depends on its length; the packet assembly and quictls's key handling are CT roots | merged | 8 | `08c4058c`, `61e4a5e4` |
| cl-callersfix | proof-callers resolves each call to its definition (RCA callers-bare-names); 43 uncalled proof fns deleted | merged | 8 | `be90b507` |
| cl-ctfrontio | ct-front's `main` is the verified `ctmir::fmain::main_x`; the std forwarding stays open (ct-front-os-forward) | merged | 8 | `07d9e2a8` |
| cl-pathevict | sc-cf-validated-history closed: path eviction and validated-path history proved (`PathEvictApi`, not wired; sc-cf-path-evict, aud-s6 stay open) | merged | 8 | `953609bb` |
| cl-retry | the Retry token (`quic::admission`): keyed MAC over an injective encoding, compared in constant time; its transport parameter read back only from our own parameters | merged | 8 | `b5170a89` |
| cl-smalltests | tests only: h3 and quic operation-count ratios, and RCA burst-never-reset (its row stays open for cl-burst) | merged | 8 | `44375727` |
| cl-declassreq | every `ct::declassify` requires its bit released: a function of the fn's proved outcome (`ct::outcome`) or a row only (`ct::row_only`) | merged | 8 | `163b2d65` |
| cl-neverstuck | Typed roots never get Stuck in the cost evaluator (`typed_x`); calls with no return target run their operands and callee | merged | 8 | edb55992 |
| cl-budget | Every shipped fn that takes the Budget is a cost root with a pinned verdict (3 unpaid, capped); `label_1` in place of the HKDF label buffers | merged | 8 | 6e5fe7a7 |
| cl-turnaround | `scripts/prepush.sh` and `scripts/cloud-setup.sh`: a cloud session runs the merge checks itself before it pushes | merged | 8 | 5a7468b1 |
| cl-pollmerge | `poll_transmit` terminates (cl-pollterm) and the burst limit resets when nothing is in flight or a timer fires (cl-burst); sc-cf-poll-termination and aud-s4 closed; the exec-callers gate | merged | 8 | 86b14ab3 |
| cl-rfcqmean | h3 input-byte refusals and `allowed_qs_superseded_err` tied to RFC rules over the wire trace (`h3_refused`, `rfc_crypto_late`); sc-rfcq-meaning stays open | merged | 8 | c9679d74 |
| cl-ctstd | labels summarised per call site (`ctcore::infer`, `ctmir` lowering); `fe_from_be` and `sec1_decode_exec` declassify nothing | merged | 8 | 1317a170 |
| cl-parsecost | the transport parameters are parsed in place while the ClientHello is read (`tp_exec`, `tp_ids`, `tls::tp_held`), their work charged per call | merged | 8 | f95f3268 |
| cl-costroots | the receive path charges its frame, ACK-range and stream-table work where it is done (`rx_cost`); cat-C15-9b4 and sc-budget-roots stay open | merged | 8 | 18daa34f |
| cl-accquic | every close of the receive path has an allowed predicate with a witness and its converse; 22 baseline lines gone, 4 matches left | merged | 7 | a3029978 |
| cl-zeroise2 | the loader's key parsing and the packet keys' pairs wipe every freed copy | merged | 8 | 2c40a67d |
| cl-duvethttp | the HTTP RFCs (9110, 9111, 9114): MUSTs cited, open list 495 to 291, ten gap rows `rfcgap-*` | merged | 7 | 911ff1ee |
| cl-costsem | in `quic::frags`, `quic::reassembly` and `byteq` every loop and recursion on a Budget decreases it; cat-C5-insert closed | merged | 9 | 296f9160 |
| cl-ubguards | ctmir refuses an unguarded read in a bounded root (`MirUnguarded`); all 25 bounded roots pass | merged | 8 | feda5da5 |
| cl-closes | every datagram sent after a close carries that close, stated on ConnApi and up to QuicServerApi (`close_tx_ok`, `conn_close_kept`); 98 requirements rows lose open:9b | merged | 9b | e02563b8 |
| cl-evictwire | an evicted path gives its connection ID back (retired, lost and acked like any other) and its slot is reused; aud-s6 and sc-cf-path-evict stay open | merged | 10a | 3213d6b7 |
| cl-retrywire | `Retry` is sent and its token checked by the shell under load (address under the MAC, a stale token never answered with a second Retry); bind-retry stays open | merged | 10a | 59b80b83 |
| cl-callgraph | proof-callers asks for a path from a shipped root, not just a caller; the proofs only unshipped exec fns use are listed and capped (`proof-unshipped.txt`); adapter_ok proved in textgate, `fn:` evidence names one fn by path | merged | 12 | e18e8805 |
| cl-ptoloss | one loss detection timer for all spaces (`ld_timer`, RFC 9002 A.8, A.9): no PTO while a loss time is set; TLS's bytes at their own level over every datagram sent, at most 2^23 packets under each handshake key, no PTO of a space without room; persistent congestion considers every space (§7.6.2, ptol-pc-spaces closed) and an underused window does not grow (§7.8, owed-app-limited closed) | merged | 6 | f501a3aa |
| cl-httpgapsh | the certificate names decide the authority (421), preconditions, 405 and 501, in the static handler (`static_response`); the rfcgap rows it closes say how; the process stated over every system call it makes (`served` or `not_served`), stop signals and graceful shutdown (RFC 9114 §5.2), the reply on each request stream fixed by the bytes heard on it, `accept` refusing only for a stated reason; clause E2 is partial: nothing ensures that the server sleeps only with an empty backlog | merged | 7 | 459d3269 |
| cl-trusted | TRUSTED.md: checks behind a claim are open work until proved; development tools have no row | merged | 12 | b79c90d9 |
| cl-membound | the memory bound per connection and for the server at the shipped limits (102 connections of at most 13,774,848 bytes; theorem_mem_shipped, ensured by Server::boot and turn), the connection's drop charged, crypto_write requires its bytes to fit; the loaded configuration counted, at most 1,416,241,152 bytes for the server (mem-exact-flag open) | merged | 9b4 | c15db27f |
| cl-membound2 | the memory bound's buffers held to their capacity by proof: the name trie's nodes and every `Vec` a mem spec counts twice, in byteq's CapVec (mem-exact-flag) | in progress | cl-membound | - |
| cl-costcid | the connection IDs (issue, receive, retire, route) on the Budget; evicted CIDs too | merged | 9b4 | 25bc0e3f |
| cl-duvetquic | RFC 9000, 9001 and 9002 MUSTs cited or listed as open rows; ACK Delay read with the peer's exponent; boot refuses without the DF bit | merged | 12 | 23c2c976 |
| cl-incr | the Z3 query replay and touched-crate checks for development (no gate of record uses them); 36 budget-less tls twins and the unshipped `build_flight` deleted; the dearest proofs split | merged | 12 | f4b597bd |
| cl-outsdrop | h3 output lists, frame and header parses charged to the Budget where they are dropped or made | merged | 9b4 | 8326b90e |
| cl-outsdrop2 | the backlog and the datagrams take turns, and the server waits for a datagram only with nothing to do, both up to `served` over the call log; clause E6 is partial: no bound per connection, and a timer may be due every turn | merged | 9b4 | 21b6f55c |
| cl-taintsem | noninterference theorem for the taint check over a MIR subset, on the evaluator's own runs; the shipped Drop rule tightened (sc-ct-taint-sem stays open) | merged | 8 | 81c6acc5 |
| cl-devfast | `scripts/dev.sh`: a development proof check on a cut copy of the crate (no gate calls it) | merged | 12 | 7448d372 |
| cl-tlsland | TLS's record tied to the connection's keys and CRYPTO bytes, half-RTT data and SETTINGS before the handshake completes, RFC 8446 alerts with their scope (holds phase-cl-halfrtt and phase-cl-tls8446) | merged | 7 | c0e39236 |
| cl-theorem | the master theorem's statement (`shell::master`) with its critic; its memory, time, clock and Retry key clauses and part of its account ensured by `Server::boot` and `turn`, the rest listed clause by clause in docs/master-theorem.md; `:scheme` and `:authority` checked against RFC 3986 | merged | 7 | 969799fc |
| cl-ptoloss2 | loss recovery and paths as histories over a connection's whole life (`theorem_conn_life`; the shell's `acts_rec`), Stateless Resets with tokens made by a static key drawn at boot, no send past the window while lost packets wait (dq-gate-persist) | merged | cl-ptoloss | 04548d8c |
| cl-ptoland | cl-ptoloss2 joined with the drawn connection IDs of cl-live and the received half of cl-received; the path a client left is always challenged (RFC 9000 §9.3.3; mm-left-path stays open for the lives) | merged | cl-ptoloss2 | 5cefdaff |
| cl-closejoin | every violation closes the connection with the RFC's code, nothing else closes it, only the close is sent afterwards, and no packet is taken after the one that ends it (`closes_ok` in `server_ok_run`, `conn_ends_last`); proved over the run, the lift to the lives stays open | merged | 9b | f1080236 |
| cl-processed | quic says exactly which opened packets of a datagram it takes (`conn_took_logged`), and every life of the account begins with the packet its connection was accepted for (`begins`); mm-rec-acts and the reasons of dropped packets stay open | merged | cl-closejoin | 168beb4d |
| cl-lift | `boot`, `turn`, `part` and `stop` ensure seven conjuncts of `master::accounts` of the server's own lives (`accounts_proved`, in `accounted_by`); `life_ok`, `ids_apart`, `moves`, `received_ok` and `retry_first` stay open (docs/areas/cl-lift.md) | merged | cl-processed | d15a7ff9 |
| cl-tlsens2 | over the server's own lives: a connection's TLS is RFC 8446's server on the CRYPTO bytes its life read (`tls_at`, in `conns_told`), and a datagram as long as its packets is those, each under the keys and generation its act names (`dgrams_sealed`, in `accounts_proved`); a datagram shorter than its logged packets stays open (mm-logged-unsent). Holds phase-cl-tlsens | merged | cl-lift | 5f3c7ffe |
| cl-wipeerr2 | a worker that can fail zeroes the secret buffer it is handed in every outcome, by its contract, in shell, loader, tls, crypto and quic; the P-256 key is in a heap buffer of its own, and packet keys are lent to the opening path (holds phase-cl-wipeerr); sc-wipe-accept, sc-wipe-slots, sc-wipe-rsa-ints, sc-wipe-key-copy and sc-wipe-owners stay open | merged | cl-lift | c747bec4 |
| cl-owes | between two turns no open connection holds output it may send, and every wait ends by every deadline of every connection (`settled::settled`, in `turns_of`); a packet taken makes the ACK debt iff it elicits one; an ACK the amplification limit leaves no room for is not due (MM-100); owes-lift, dq-ack-due (its time over the run), dq-ctrl-out (a retirement leaves its queue only into a packet), dq-close-sent, mm-stream-held, mm-held-records and mm-logged-unsent stay open | merged | cl-lift | 7d6eb579 |
| cl-recov | over the server's own lives, in `accounts_proved`: every STREAM frame was within the client's credit (B9, `credit_kept`); of B10, an ACK or RETIRE_CONNECTION_ID names only what the client's packets gave (`causes_kept`), and the connection IDs issued are numbered in order (`ids_numbered`); B6, B7, B8, D4, D5 and the rest of B10 stay open (docs/areas/cl-recov.md) | merged | cl-lift | f7808f32 |
| cl-witness | `master::accounts` is met whole by a connection that ends by the idle timeout and by a history with a Retry; every clause of master.rs has a critic that refuses its breach (docs/areas/cl-witness.md); MM-94 to MM-99 fixed, of which MM-95, MM-96, MM-97 and the turn of MM-98's draw are proved of the server, MM-94, `retry_apart` and MM-99 not; cl-witness and cl-witness-audit stay open | merged | cl-lift | 4f06051c |
| cl-memturn | quic's lists and rings made once at the size charged and the certificate names' trie at its proved size; what clients that proved nothing can hold, at every view of the run (`share_ok`); a meter of the bytes asked of the allocator (`asked`, `owed`) on quic's receive path and all of h3; the rest of quic, quictls and shell (mem-turn-peak), mem-ask-sites and mem-exact-flag stay open (docs/areas/cl-memturn.md) | merged | cl-membound | 2548fe34 |
| cl-peak | the memory bound in `master`: `peak_ok` of every turn with no premise (the sizes it rests on are asked of `size_of` before boot) and `r.boot <= BOOT_MEM`, the most bytes held at any moment of start-up; which fns ask the allocator is decided on the MIR by proved code (`ctmir::asks`); mem-ask-sites, mem-crypto-table, mem-with-cap and mem-exact-flag stay open (docs/areas/cl-peak.md) | merged | cl-memturn | ed315dda |
| cl-r9 | over the server's own lives, in `accounts_proved`: a Stateless Reset that ends a connection is an act of its life, for a token of an ID that a datagram went under (`acts_reset`); nothing is sent, a close neither, once a key in use or the 1-RTT numbers are used up (`dgrams_unspent`); no close passes over an earlier frame or refused packet that had to end the connection (`closes_first`), and a close with KEY_UPDATE_ERROR, AEAD_LIMIT_REACHED or CONNECTION_ID_LIMIT_ERROR has a cause; mm-close-aead, mm-close-early, mm-close-ids, mm-close-milder and cl-spent-ack stay open, most for a ruling (docs/areas/cl-recov2.md) | merged | cl-peak | 1bf33146 |
| cl-r7 | over the server's own lives: the state of a connection goes only with a ground the history shows (`gone_known`, in `accounts_proved`); of a client at one address, a connection that timed out had been idle for its whole idle timeout or was past its handshake's deadline (`gone_waited`), and a wait it outlived ended by those two (`woken_by`; both in `recovery_proved`); e5-deadlines and mm-wake-backoff stay open (docs/areas/cl-r7.md) | merged | cl-r9 | 8c0e7fc0 |
| cl-soon | what a connection received it has used after a few of its pumps (`soon::lemma_done_soon`, no premise of `moves::theorem_moves` any more: a backlog step reads 8,192 bytes of a stream), and no clock is read at 2^64 - 1; moves-done-soon and moves-last-clock closed, moves-replies-due opened (docs/areas/cl-soon.md) | merged | cl-moves | eb52e16d |
| cl-causes | every close has a cause an RFC gives, with no arm left open (`master::closes_known`); what must end a connection has the errors of request streams and the closing of critical ones too (`errors_end`); a violation is not passed over for a milder code (`closes_timely`); the server no longer closes for IDs that wait to be retired: 16 go at a time; nine rows closed, mm-close-late opened (docs/areas/cl-causes.md) | merged | cl-r9 | be3c74a1 |
| cl-recvfix | cl-received and one fix: every packet of a datagram that opens under keys the server has to try is an act of the life it names, or the history says why not (`all_heard_out`, `all_first_heard`, `all_second_heard`, in `accounted_by`); after the client's close only a close goes out, and again only for an error in front of it in its packet (`theirs_last`), and nothing after a reset (`resets_last`), and an open connection looks for the reset token of every ID a datagram went under (`cid_went::log_marked`, in `conn_inv`); nine rows closed, e4-end-wide, e4-gen-tried, e4-token-retired and mm-theirs-inline opened (docs/areas/cl-received.md, docs/areas/cl-recv.md); second part (deeee5a1a): the walk over a datagram goes on behind a packet in error and holds each packet to the first header's ID, and of `packets_opened`, `errors_answered` and `resets_answered` only named corners are left in `assembly::unproved` (docs/areas/cl-recv.md) | merged | cl-causes | deeee5a1a |
| cl-final | the master theorem put together: `Server::boot` ensures `master` with no premise; `turn`, `part`, `stop`, `run` and `host::served` ensure it but for `assembly::unproved`, seven named premises, of which `lives_asleep` is false of some lawful runs (docs/master-theorem.md, "What is left"); `moves::theorem_moves` has its caller; cl-final stays open until `unproved` is empty (docs/areas/cl-final.md) | merged | cl-causes | e818f711 |
| cl-recacts | a connection is where its client's newest non-probing 1-RTT packet came from, or no path it has there can be sent on and `Act::Path` in its whole life says where it stayed (`roads::roads_told`, in `story::accounted_by`; RFC 9000 §9.3); that `path_ok` allows that act is not proved: mm-path-act and mm-rec-acts stay open (docs/areas/cl-recacts.md) | merged | cl-final | 631fa461 |
| cl-redteam | the master statement read against RFC 9000, 9001 and 9002 for what it lets a bad server do and what it refuses of a lawful one: strangers with forged addresses do not make it full (`crowded`), it has an idle timeout of at most ten minutes, holds no bytes of connections that ended (`held_for`, a conjunct of `master`) and gives up one past its deadline (`wakes_for`); six clauses that were too strict follow the RFC's text; five rows closed, mm-slow-handshake, mm-stop-told and echo-held-records opened (docs/areas/cl-redteam.md) | merged | cl-recacts | 2f92351b |
| cl-wake | how long a connection is kept that has ended: three PTOs in both bounds (without the backoff of the probes since cl-falsify) (`kept_for`, `ended_for`), proved of lives with one address that ended by themselves or for a packet refused (`gone_kept`) or for the first packet taken of a datagram (`gone_took`); a life's last wait has its bound (`waits_open`); the clock's last value is no ground; mm-wake-backoff closed, mm-path-backoff opened, e5-deadlines partly (docs/areas/cl-wake.md) | merged | cl-redteam | 10578648 |
| cl-dq | four conformance rows of the shipped server: a legacy_version other than 0x0303 is refused (RFC 9846 §4.2.2), a certificate is an anchor only when its key identifiers say self-signed (RFC 8446 §4.4.2.2, RFC 5280 §4.2.1.1), a connection stays at the server's address it began at (`master::stays_home`, RFC 9000 §9, §18.2, §9.6), and server_name selects and refuses nothing (ruled, RFC 6066 §3); dq-9846-legacy-version, dq-self-issued-anchor, dq-local-addr, dq-sni, mc-os-local closed (docs/areas/cl-dq.md) | merged | cl-wake | 8ba2674b8 |
| cl-audit | the statement of `master` read for bad servers that it accepts: old read keys kept until a packet under the new ones opens (RFC 9001 §6.1), a close bound by §9.5's ID rule, no response to a request known malformed (RFC 9114 §4.1.2), the second path validation a duty (RFC 9000 §8.2.1), no packet processed after its keys went (RFC 9001 §4.9), and one clause that refused a lawful server (MM-190 to MM-195); audit-schedule-met, audit-late-initial, audit-forgeries, audit-silent-client opened (docs/areas/cl-audit.md) | merged | cl-dq | 696b9e496 |
| cl-owes3 | what an open connection owes at a wait, proved of the server's own lives with one address (`master::rests`, `lifted`, in `recovery_proved`): what was received is used, what was lost goes again, new bytes unless `held_up`, credit, resets, replies, the 1-RTT and Handshake probes, and the wait's end by loss, acknowledgement, probe and idle times; the limits of `able` read path by path (MM-101, 102, 149, 175 to 179, 187, 188); two server bugs fixed (docs/rca/2026-12-25-slept-on-queued-bytes.md, 2026-12-26-short-write-not-flushed.md); mm-stream-held, mm-held-records, owes-streams-lift closed, eight rows opened (docs/areas/cl-owes3.md) | merged | cl-audit | bf5b8ca58 |
| cl-interop | the shipped server against eight real HTTP/3 clients under loss, reordering, corruption and changes of address: AES's S-box as one bitsliced circuit and P-256 on the complete projective formula, both proved equal to the old specs, a client followed over 16 addresses, a 4 MiB socket buffer; clio-crypto-speed, clio-cid-lifetime opened (docs/areas/cl-interop.md) | merged | cl-owes3 | a248bd2af |
| cl-falsify | runs of our own server for which a premise of the master theorem is false: the idle timeout, path validation and closing period take three PTOs without the backoff of the probes, in the server and the statement (102 clients that vanished shut the server), a PATH_RESPONSE no longer waits behind the records kept for probes; seven rows opened, and five of them closed in the statement, each with a critic that still refuses the bad server beside it (`shuts`, `stays_to_close`, `shut_unsaid`, `path_failed`) (docs/areas/cl-falsify.md) | merged | cl-owes3, cl-interop | 176bc01dd |
| cl-replies | a response that is owed goes out: `replies_due` is proved of the run and leaves `moves::theorem_moves` and `assembly::unproved`, which has six premises left; two server bugs fixed (docs/rca/2026-12-26-goaway-holds-replies.md, 2026-12-26-dead-entries-hold-replies.md); moves-replies-due closed (docs/areas/cl-replies.md) | merged | cl-falsify | 7a2fcfe9e |
| cl-speed | the crypto in a loaded server's profile: GHASH's product by carry-less products of 64-bit words (`crypto::clmul`, proved equal to SP 800-38D's Algorithm 1), P-256 by a fixed window of four bits with a constant-time table read (`c_scalar_mult` 576 to 334); clio-crypto-speed restated, clsp-copies opened (docs/areas/cl-speed.md) | merged | cl-replies | a297da4ff |
| cl-debt | the statement accepts the lawful waits and silences it refused: a full send queue or ten busy streams (`held_up`; unsent bytes count only when the client's credit stops them), a stream error after the response (`replied_first`), a draw that repeated an ID, a lapsed connection, each with critics that refuse the bad server beside it; mm-held-up, mm-send-cap, mm-id-draw, mm-reset-late and mm-ended-owes closed (docs/rca/2026-12-27-statement-refused-lawful-waits.md) | merged | cl-falsify | b23c452e0 |
| cl-held | an eviction sets the 1-RTT loss time anew (docs/rca/2026-12-27-loss-time-outlived-its-packet.md); mm-loss-time-kept narrowed, echo-held-records open (docs/areas/cl-held.md) | merged | cl-debt | c17ec601f |
| cl-closed | a connection that sent or took a CONNECTION_CLOSE owes nothing it received, proved of the lives (`shut_owes`), so `moves::lives_asleep` asks less; owes-lift and moves-lift stay open (docs/areas/cl-closed.md); then of one reset by its client too (`end_shown`, `drain_told`) | merged | cl-debt | 029a89348 |
| cl-earlier | no new PATH_CHALLENGE to a path while one sent there is in time, so the answer to an earlier one is taken (docs/rca/2026-12-26-earlier-challenge-forgotten.md); mm-earlier-answer closed, mm-left-outlived opened | merged | cl-debt | 9d4bcfa74 |
| cl-recacts2 | `acts_heard`: a refused packet had its keys; `lost_at` names no time past the clock; a `Persist` counts only what was not counted before (`lasts_anew`): audit-late-initial, mm-loss-sat, mm-persist-anew closed, mm-pto-late opened (docs/areas/cl-recacts2.md) | merged | cl-recacts | c44b1bde0 |
| cl-shake | `master::lifted` has each CRYPTO byte already sent before the handshake is complete (`crypto_sent`); owes-uncounted opened (docs/areas/cl-shake.md) | merged | cl-debt | 86931fa80 |
| cl-resets | the premise `given_answered` is proved: silence only for a token that a connection which was over still held (`held_to`; docs/rca/2026-12-27-silence-for-a-retired-token.md); five premises left; e4-token-retired closed | merged | cl-recvfix | 7742273ac |
| cl-moved | of every life, wherever its client was: input used, control stream written, no handshake data owed, and all of `lifted` before the client first moved (`rests_anywhere`); mm-left-path narrowed (docs/areas/cl-moved.md) | merged | cl-debt | 7f6958471 |
| cl-asleep | the reset of a request that our GOAWAY excluded is in `lifted`; `goaways_in` reads no free choose (docs/rca/2026-12-27-goaways-sent-read-by-a-free-choose.md) | merged | cl-debt | f53bbc3a8 |
| cl-echo | `lifted` has the answer to a PATH_CHALLENGE while the table of packets sent has a place; mm-echo-cap closed | merged | cl-debt | 637c842e7 |
| cl-bugs | a client with a zero-length connection ID that moves is followed (docs/rca/2026-12-27-moved-client-without-a-cid.md); dq-migrate-zero-cid closed | merged | cl-falsify | b2ee54612 |
| cl-newid | `lifted` has Retire without exception: `retires_out` counts the IDs with a RETIRE_CONNECTION_ID on its way (docs/areas/cl-newid.md) | merged | cl-debt | 16fd3dd0e |
| cl-close-opened | the statement asks for old 1-RTT keys only until a packet of the next generation came (`shown_before`) and nothing of a connection that was over (`over_then`), so `packets_opened` leaves out only a generation left behind and a packet turned away out of its order; e4-gen-tried narrowed | merged | cl-recvfix | 5342d3418 |
| cl-replyturn | no response of the application's to a request whose stream error was read in the same turn (`may_reply`), and two excuses had for nothing narrowed (docs/rca/2026-12-28-reply-in-the-turn.md, docs/rca/2026-12-27-excuse-had-for-nothing.md); mm-reply-same-turn closed | merged | cl-debt | 06c117c28 |
| cl-dos | a refused Initial is answered with CONNECTION_REFUSED or INVALID_TOKEN (docs/areas/cl-dos.md); bind-maxconns closed, mem-per-address stays open | merged | cl-interop | 4e275f4e8 |
| cl-rt4 | one spin bit for each connection ID, the draw's, over every life (`dgrams_spun`), and H3_REQUEST_REJECTED is never echoed; rt4-spin-free and rt4-rejected-echo closed | merged | cl-redteam | 4e383c7b2 |
| cl-h3holes | a RESET_STREAM does not stand for an answer that is owed (`cuts_answer`; docs/rca/2026-12-28-owed-answer-reset.md); h3holes-rejected-unwritten opened | merged | cl-redteam | daf2c5401 |
| cl-asleep2 | `lives_asleep_rest` leaves out what is proved at every clock read (`queued_duty`, `rested_duty`, `rest_credit`), `lifted` has the duties before the client's first Handshake packet (`early`), and a starved draw drops no datagram of a connection there (docs/rca/2026-12-28-starved-draw-drops-a-datagram.md); owes-uncounted closed, owes-pathless and unlucky-too-wide opened, moves-lift stays open | merged | cl-asleep | 794dfb118 |
| cl-close-resets | a reset token counts only from an address of its connection's paths (`shell_route`), a stream reset with H3_REQUEST_REJECTED has no reply over every life (`resets_unreplied`), and `resets_answered` leaves out a connection that was over and a datagram of which no key opens a packet, long headers too; an Initial or unknown version ending in another address's token goes on as without it (`quic::route::rfc_past_token`); reset-token-addr and cl-reset-corners narrowed | merged | cl-recvfix | 7b7e0f935 |
| cl-rulings | the owner's rulings R2c, R3 and R4a (2026-12-28) on stateless resets, in `master.rs`, `master/errors.rs` and `master/progress.rs`, with their critics; the approval was given in another session and relayed to the integrator | merged | cl-close-resets | 3824a5938 |
| cl-asleep3 | a connection that is over and shows none of its end owes no `Tls`, `Read`, `Fin` or `Reply` duty but for the reasons of `shut_silent::unshown` (`lemma_silent_owes_none`); of a queued one whose recovery queue is empty, what was sent once, every count, HANDSHAKE_DONE, and the probes and CRYPTO data of a handshake not yet under way; moves-lift and echo-held-records narrowed, stay open | merged | cl-asleep2 | aaf4f9182 |
| cl-opened2 | a log's entry names the place where the walk took its packet (`got_run`, `placed_told`; docs/areas/cl-opened2.md); a packet in order is not excused for an ID or keys out of use (`packets_left::turned_oddly` asks it only of one in error); `packets_opened` stays a premise and gate-log-offsets open | merged | cl-close-opened | 2776fddd4 |
| cl-gentried | the keys before the last used are asked for until a packet under the last one came, also where the server began a generation within the turn (`gen_held.rs`); the corner `left_behind` of `packets_opened` is gone, e4-gen-tried narrowed, stays open | merged | cl-opened2 | 0c8b10972 |
| land-goneshut | the lane of the closes and the resets: a closing or closed connection's duties, a connection told of a reset behind another's ID, every owner of a reset token asked, closes at the AEAD limit and on probed paths (holds phase-cl-goneshut, phase-cl-toldcorner and phase-cl-toldrun to 53bd8a61b); `lives_asleep_rest` and `resets_answered` stay premises | merged | cl-gentried | 084130ea6 |
| cl-pathact | a client that moved, by the server's own acts: every connection ID of the peer's is on a path, held back or to be retired, a new path is given an unheld one, and a path left with no ID means every ID was given; with it the challenges a path was asked, told and still waited for (holds phase-cl-recpaths to phase-cl-recpaths11, and joins phase-land-goneshut); mm-rec-paths and mm-late-answer stay open | merged | cl-gentried | 8abb99943 |
| cl-recpaths11 | the server's challenges by its own acts: a sent challenge that can still fail is kept over every unit but a transmit, a timed one past its deadline on an address not validated has failed (`chal_told`, `live_told`); follows phase-cl-recpaths to phase-cl-recpaths10; mm-rec-paths stays open | merged | cl-pathact | 2d563c66c |
| land-paths | the next main: two proofs split, pins, patches, roadmap rows and the uncalled list, then seven fns over the rlimit cap on some seed split | merged | cl-recpaths11 | aad2e4cfa |
| cl-pathact2 | a client that moved, the no-ID arm: `set_aside` asks `counts_for`, `act_ok::path_left` wired where a run left a path with no connection ID, `conn_inv` and `path_followed` say what the record of the paths has of the client's IDs (holds phase-cl-pathact; follows cl-pathact); mm-path-act stays open | merged | cl-pathact | 677e074ea |
| cl-gonemoved6 | gone_ok of a client that moved: the road and round-trip lemmas of the arms, the lone ID taken back in quic; the lemmas wait for the road induction (rows mm-path-act, cl-gonemoved-tls-road stay open) | merged | cl-gonemoved | 9c6e789d2 |

"design spec" is `docs/superpowers/specs/2026-10-27-verified-http3-design.md`; "Phase 9 spec" is
`docs/superpowers/specs/2026-11-05-phase-9-acceptance-and-closes-design.md`; "audit" is `docs/audit-2026-11-09.md`.
The `9t` ids are trust-base sub-phases after 9c, sharing order 7: 9t1-9t6 are the Phase 9 spec's (`:268-276`); 9t7-9t9
were added by the 9r3 Task 5 review (I3) and the controller's ruling on it, so that no TRUSTED row a proof could remove
stays `never`.
`t1` has no slot in the owner's order: it is a design, done before any toolchain upgrade.

## Open phases

### 10a: admission and bounds

- Scope: the server's DoS goal. The handshake deadline (F2, a bug: RCA, class and catch), MAX_CONNS admission and
  slot eviction under RFC 9000 §10.1's 3·PTO floor, Retry or a per-source handshake limit, the SipHash CID and token
  index, path-slot eviction, the RSA key loader that establishes `rsa_key_wf`, the shell's per-datagram walk (F14),
  the per-connection memory figure (F15), transmit-loop termination, path validation history, and proved server-level running-time and
  memory bounds. Owns catalog class C10.
- Owner decision (2026-11-10): Phase 6 goes before 10a (orders 5 and 6; 10a shares 6 with 9b/9c's `conn.rs` parts), so 10a's handshake deadline is proved once, on
  Phase 6's re-proved `open_timeout` (`bind-timers`). F2's slot exhaustion stays open until 10a.
- Sources: audit F2 (`:72-87`), F10 (`:176-189`), F14, F15; 3d2 plan `:799`, `:804-805`; 3e plan `:445`; 4c plan
  `:680`; `docs/rca/catalog.md:206-209`; TRUSTED.md `:34`.
- Carryovers: `aud-F2`, `bind-maxconns`, `bind-retry`, `bind-siphash`, `aud-s6`, `tr-34`, `aud-F14`, `aud-F15`,
  `aud-s4`, `sc-cf-path-evict`, `sc-cf-validated-history`, `sc-cf-poll-termination`, `cat-C10`, `cat-C15-ratio`, `cat-C18`, `mem-fs-copy`, `req-10a`.

### 9b: spec-only acceptance lemmas and rule 2(b)

- Scope: P3 (one `allowed_x` and one lemma per `rfc_*` codec spec) and P4 (the CONNECTION_CLOSE is emitted, through
  `poll_transmit`). P3 touches no `conn.rs` send or recovery path and runs at order 4, before Phase 6; P4 goes after
  it, at 6. The `Frags` index that was Task 1 is phase 9b1.
- Sources: Phase 9 spec `:50`, `:131-141`; audit F6, F7 (inputs to the plan).
- Carryovers: `mem-h3-0705`, `mem-h3-21`, `mem-gen-tables`, `mem-naming`, `req-9b`.

### 9b1: a Frags index (C15)

- Scope: 9a2's sparse CRYPTO store (`quic::frags::Frags`) on a verified join-based AVL of chunks (`quic::avl`), with a
  worst-case cost per call proved in the ensures, the cost-charge gate and its demos, and mutants 9b1-M1..M4.
- Sources: `docs/superpowers/specs/2026-11-10-phase-9b1-frags-index-design.md`; `docs/rca/catalog.md:232-235`.
- Carryovers: `cat-C15` (closed by this phase).

### 9b2, 9b3, 9b4, 9b5: the 2026-11-12 cost sweep and the per-call rule

- Scope: the sites of `docs/rca/2026-11-12-cost-sweep.md` where network input pays std's amortized growth, a front
  drain or a shift: 9b2 the quic/tls byte buffers (one verified de-amortized byte queue), 9b3 h3 (the quadratic
  cookie merge first, with its RCA), 9b4 the rest and the sweep as a gate, and a semantic check of 9b1's cost charge
  (`cat-C15-semantic-cost`: 9b1's cost-charge gate is structural, so the amount charged is checked by hand). Owner decision 2026-11-12: they run after
  9b1, before Phase 6. Owner decision 2026-11-12: the per-call rule is O(d + log n), d the bytes that call was given,
  so a call delivering a run of r bytes does not meet it: 9b2 also makes in-order delivery lazy (CRYPTO and
  Reassembly), and 9b5, after 9b4, parses TLS handshake messages, h3 frames and QPACK field sections incrementally.
- Sources: 9b1 spec D10 and D6; `docs/rca/2026-11-12-cost-sweep.md`; owner decision 2026-11-12 (9b5).
- Carryovers: `cat-C15-9b2`, `cat-C15-9b3` (closed), `cat-C15-9b3-slots`, `cat-C15-mir-cost`, `sc-h3-budget`, `cat-C15-9b4`, `cat-C15-semantic-cost`, `cat-C15-stream-parse`.

### sc: scaffold (interfaces first)

- Scope: the owner's rule 14 (2026-11-21): every remaining interface is specified and stubbed top-down from the
  end-to-end theorem, and the bodies are filled against the frozen interfaces. It supersedes 9b4's Tasks 4-16 and 9b5's
  Tasks 8-fix to 19. Its cost work is the Budget on every network-driven `_b` chain; retiring `tools/cost_charge.py`
  and the every-loop-pays class (`sc-budget-unticked`) moved to 9t4 (rulings SCT-R9, SCT-R11, 2026-12-11). Coordinator ruling SCT-R2, 2026-12-09: `tools/rfc_quantity.py`'s
  replacement and its resolver gaps moved to 9c; the mutant compile-check catch to 12.
- Sources: the scaffold design spec of 2026-11-21 (drafting); 9b2 Task 11's rescoped brief (controller, 2026-11-21).
- Carryovers: `sc-9b2-cost-demos`, `sc-9b2-mutants`.

### 6: loss recovery and congestion control

- Scope: RFC 9002 RTT estimation, PTO with probes instead of the E8 placeholder that declares records lost, NewReno,
  per-path congestion state, and the proved invariants (bytes in flight <= cwnd). It rewrites `fire_pto` and
  `Recovery` in `conn.rs`, which is why it lands before 9b/9c's `conn.rs` parts. 21 requirements rows (`open:6`: the 19 RFC 9002 rows and the two RFC 9000 recovery halves, §9.4 and §13.3).
- Sources: design spec `:118-119`; 3d2 plan `:29` (E8), `:808-815`; TRUSTED.md `:37`.
- Scope also: ACK processing limits and the cost of `on_ack` (`sc-cf-ack-process`).
- Carryovers: `sc-cf-ack-process`, `tr-37`, `bind-amp-path`, `bind-timers`, `bind-path-amp`, `bind-sent-size`, `req-6`.

### 9c: frame errors, h3 to quic closes, tls own limits

- Scope: P5 (rule 1 and 2(a) for frame errors inside packets), P6 (h3 to quic closes), P7 (the tls own-limit
  escapes), the quictls `apply`/`feed`/`tls_step` lift, STREAM flow control and final size in both directions, and the
  acceptance and close-code gate widening of audit F6 and F7, and `tools/rfc_quantity.py`'s replacement by a Verus-side
  check of what an `allowed_*err` reads (its resolver's fail-open gaps and the allowlist vouches; SCT-R2). Parts that touch no `conn.rs` send or recovery path (the
  gate widening, P7's tls predicates, the h3-side lemmas) may run at order 4; the rest goes after Phase 6, at 6.
- Sources: Phase 9 spec `:51`, `:143-161`; audit F6 (`:123-136`), F7 (`:138-150`); `docs/rca/catalog.md` C5-C9.
- Carryovers: `aud-F6`, `aud-F7`, `cat-C5`, `cat-C6`, `cat-C7`, `cat-C8`, `cat-C9`, `mem-tls-close`,
  `mem-stream-fc`, `r9a2-vstd`, `r9a2-p5`, `r9a2-resolver`, `r9a2-sup-body`, `r9a2-accept-rl`,
  `cat-C5-insert`, `sc-rfcq-resolve`, `sc-rfcq-meaning`, `req-9c`.

### 9t1 to 9t6: trust-base sub-phases

Each is its own sub-phase with a plan, after 9c (Phase 9 spec `:270-276`).

- 9t1, `decode_crate` functional: the CT front end's schema decoder is a function of its input. Carryovers: `tr-45`.
- 9t2, `mir_run` fuel monotonicity. Carryovers: `tr-49-fuel`.
- 9t3, quic packet protection, quictls key handling and the tls key-schedule glue as CT roots (RFC 9001 §9.5), plus
  the other secret compares outside crypto and per-call-site label summaries. Carryovers: `tr-42`, `tr-35-36`,
  `mem-labels`, `req-9t3`, `sc-ct-taint-sources`, `sc-ct-taint-addr`, `sc-ct-taint-tag`, `sc-ct-taint-len-pun`,
  `sc-ct-taint-sem`, `cth-cframe`, `cth-std-rows`. Scope also: the secret-reach taint model's open layers and the ctmir heap's
  CFrame and std rows (CT-H; SCT-R6).
- 9t4, cost bounds for network-driven fns (8b's unmet DoS aim): ctmir's relative bound on the registered network entry roots, and retiring tools/cost_charge.py (rulings SCT-R9, SCT-R11: the every-loop-pays class with it). Carryovers: `tr-51`, `sc-budget-unticked`, `sc-budget-roots`.
- 9t5, `respond`'s stop-at-first-Busy ordering proved or moved into verified code. Carryovers: `mem-busy`.
- 9t6, never-Stuck for bounded roots via their cost proofs. Carryovers: `tr-49-stuck`, `mem-signed-cast`.
- 9t7, ct-front's 37-line `main` and the decisions in `scripts/ct-check.sh` (dump, run, coverage join) moved into verified
  code, file IO aside, and the Verus-configuration record of `scripts/ct-lib.sh` (vrun); the report's statements stay the claim's definition. Carryovers: `tr-46`, `fd6-vrun-flags`.
- 9t8, vest_lib's 31 `external_body`, 3 `assume_specification`, 1 axiom and 1 `external_type_specification` proved
  in-tree (verified replacements, a vendored and proved copy, or dropping the dependency), and the derived `Clone`/`Copy` impls of TRUSTED (hand-written verified, SCT-R8). Carryovers: `tr-28`.
- 9t9, crypto trust items a proof can remove: each declassified value that is the fn's own public outcome proved a
  function of that outcome (TRUSTED `:52-55`, `:58`; the RFC 6979 retry rows `:59-61` rest on a probability argument and
  stay `never`), `SHA256_K`/`SHA256_H0` derived from the prime roots and `P256_P` equal to its formula by compute.
  Carryovers: `tr-52-58`, `tr-67`, `tr-70`.

### 4d: key update and AEAD limits

- Scope: RFC 9001 §5.3 (third MUST), §5.5, §6.1-§6.4, §6.6; 7 requirements rows (20 MUSTs).
- Sources: `docs/requirements.md:19`; 4c plan `:674-679`; 3e plan `:444`.
- Carryovers: `bind-4d`, `req-4d`.
- Interface: `crates/quic/src/api_spec/p4d_pipe.rs`, `crates/quic/src/api/p4d.rs` (`ConnKpApi`, `H3sKpApi`),
  `crates/quictls/src/api_spec/qs_kp.rs` (P4D-IF3); the 7 stubs are filled (P4D-PIPE, P4D-H3SKP); fill P4D-QSG closes both rows.

### 7: full conformance and browsers

- Scope: h3spec, h3i, quic-interop-runner, Chrome and Firefox with a local-CA P-256 certificate; a duvet report with
  no unannotated MUSTs (no script checks this exit today); the binary-level CT items 7a left ("Remains" in the design
  spec), and sending a Stateless Reset (RFC 9000 §10.3, a MAY; SCT-R5).
- Sources: design spec `:120-122`; 3e plan `:450`; audit F16.
- Carryovers: `aud-F16`, `sc-cf-stateless-reset`, `cat-C14`, `mem-binary-ct`, `mem-duvet-7541`, `mem-exceptions`, `req-duvet`.

### 11: composed end-to-end theorem

- Scope: state at `QuicServer`'s API what the lower layers prove. First re-export the clauses the quictls wrapper
  drops (`one_response`), then request to response, which frames may appear in which space, STREAM bytes equal
  written bytes, peer limits respected, a `Request` event comes from authenticated bytes, and the keys are TLS's.
- Sources: audit F8 (`:152-164`); TRUSTED.md `:38`.
- Carryovers: `aud-F8`, `tr-38`, `req-11`.

### 12: production readiness

- Scope: logging and metrics, CI, a handler API beyond the one static body, an async shell with its decisions in
  verified code, zeroisation of secrets, certificate-derived `chain_schemes`, the shell's ignored errors, and the
  class catches no phase has taken yet (C1 prose claims, C2 doclint, C4's remaining ct-check stages, C13, C16, C17,
  the smaller gate holes of the audit), the mutant compile-check catch (`mutants.sh` builds each patch) and the
  `tools/proof-uncalled.txt` parked proofs.
- Sources: audit F10 (`:186-188`), "Smaller items" (`:251-258`); design spec `:32` (the missing production-readiness
  document); 4c plan `:680`; TRUSTED.md `:43`, `:65`; `docs/rca/catalog.md` C1, C2, C4, C13, C16, C17.
- Carryovers: `tr-43`, `tr-66`, `bind-chain-schemes`, `aud-prod`, `aud-s1`, `aud-s2`, `aud-s3`, `aud-s5`, `cat-C1`,
  `cat-C2`, `cat-C4`, `cat-C13`, `cat-C16`, `cat-C17`, `sc-mutant-compile`, `sc-cf-shell-exceptions`, `sc-proof-uncalled`, `mem-escape-checked`, `mem-ct-spaces`, `x-shellcheck`, `req-12`, `r9a2-plan-mut`, `cat-C3-resid`, `x-dev-deps`.

### t1: toolchain upgrade procedure (design only)

- Scope: a written procedure, not an upgrade (the toolchain stays pinned). It must settle: how `tools/rlimit-ceilings.txt`
  is reset when a new Verus or Z3 raises measured rlimits (the ratchet has no reset today, `docs/rca/README.md:45-47`),
  and which functions are restructured first for headroom (`rl-9b2-drift`); how `docs/crypto-binary-digests.txt` is re-read when
  objdump or codegen changes (`docs/crypto-binary-audit.md`'s update protocol); how the MIR schema specs that mirror
  rustc 1.98.1 (TRUSTED.md `:45`) are re-checked; how vstd stays equal to vest_lib's pin; and how a dependency version
  bump is gated (deps-gate checks names only).
- Sources: audit F12 (`:198-201`); `docs/rca/catalog.md:266` (C11).
- Carryovers: `aud-F12`, `cat-C11`, `x-dep-bump`, `mem-rlimit3-fs`, `mem-case-splits`, `mem-sbox-rl3`.

## Where each audit finding went (docs/audit-2026-11-09.md)

- F1 (work not backed up): the owner pushed main and phase-9a2 on 2026-11-09; each later push needs its own go-ahead.
  No row.
- F2 (a client holds a slot forever): phase 10a, row `aud-F2`. It is a bug and needs an RCA, a class and a catch there.
- F3 (no roadmap): this file and `docs/carryovers.tsv`, gated by `scripts/carryovers.sh` (9r3 Task 5), row `aud-F3`.
- F4 (the mutant gate accepts an unrun run): fixed in 9r3 Task 2 (`docs/rca/2026-11-09-audit.md`), row `aud-F4`.
- F5 (a green run not tied to its commit or Verus): fixed in 9r3 Task 1 (`docs/rca/2026-11-09-audit.md`).
- F6 (acceptance gate skips non-`Result` error paths): phase 9c, row `aud-F6`.
- F7 (literal-code closes invisible): phase 9c (H3Server's in 9b or 9c), row `aud-F7`.
- F8 (no end-to-end statement): phase 11, row `aud-F8`.
- F9 (requirements rows marked done): 9r3 Task 6, row `aud-F9` (closed: the Status column and `scripts/requirements.sh`); the rows still open are `req-*` rows of their owner phases.
- F10 (the DoS goal has no phase): phase 10a for admission and bounds, phase 12 for logging, CI, the handler API and
  the async shell; row `aud-F10` (closed), each item a row owned by 10a or 12.
- F11 (phase order): decided by the owner; the order column above follows it. No row.
- F12 (a toolchain upgrade cannot land): `t1`, row `aud-F12`.
- F13 (interop never re-checked; test floor): fixed in 9r3 Task 4.
- F14 (every datagram walks all connections): phase 10a, row `aud-F14`.
- F15 (memory per connection): phase 10a, row `aud-F15`.
- F16 (the binary gate hashes code only): phase 7, row `aud-F16`.
- F17 (the dependency gate covers one crate): fixed in 9r3 Task 3.
- F18 (TRUSTED's removal column): each `TRUSTED.md` row now names a phase above or `never (` and a reason, checked by
  `scripts/carryovers.sh`; row `aud-F18`.
- F19 (old evidence worktrees): the owner had them deleted; the committed citations of their logs are rewritten and
  gated (row `aud-F19`); 9a2's own citation was rewritten on its branch (row `x-9a2-evidence`, closed
  with 085b46f by the merge of main into 9r3).
- Smaller items: `aud-s1`, `aud-s2`, `aud-s3`, `aud-s5` (phase 12), `aud-s4`, `aud-s6` (phase 10a).
