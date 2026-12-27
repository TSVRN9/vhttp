# Area: memory (cl-membound)

What is proved, what the number is made of, and the order in which to bring it down. Sizes are bytes.

## Proved today

`mem_shipped` (`crates/shell/src/cost.rs`), ensured by `Server::boot` and by every `Server::turn`: at most 102
connections, each at most 13,774,848 (13.14 MiB), and slots and tables together at most 1,416,241,152 (1.32 GiB). It
follows from the containers' caps: `H3Conn::lemma_mem`, `Connection::lemma_mem`, `lemma_streams_mem_cap` and
`lemma_h3s_mem_parts` sum them upwards.

Not proved in that number: `mem-exact-flag` and `mem-with-cap` (`docs/carryovers.tsv`, open). No proof ties the name trie's `exact` flag, or
the factor 2 for a `Vec` that grew, to the capacity.

Outside the number: memory allocated and freed inside one turn.

`mem_tables` is 11,206,656: the certificate names 6,291,468, the slots' table 1,671,168, the route table, the loaded
configuration and the rings 1,048,576 each, and the receive buffer 65,535. The configuration (`ServerConfig::mem_len`,
`CFG_MEM`) is one chain: its entries are capped by the loader at 65,536 octets, and an RSA key has at most 4096 bits, so no
new limit was needed. Its buffers are charged twice their length, since they grow by pushes.

Reviewed and approved: 966ea00c.
Offered: ae1d8481, which prepush.sh passes whole (five seeds).

## What one connection's cap is made of

| Part | Cap | Main terms |
|---|---|---|
| QUIC (`conn_mem_cap`) | 4,325,376 | stream map with the queued events 2,147,848; CRYPTO receive 3 x 385,023; recovery 655,360; CRYPTO send 2 x 156,608 |
| h3 (`mem_h3`) | 4,122,560 | 100 request streams at 39,559; 8 peer uni streams at 20,816 |
| held request heads (`held_max`) | 3,904,700 | 100 at 39,047 |
| the glue's pending queue | 1,048,576 | responses not yet written to the transport |
| TLS, the glues and rounding | 301,892 | the handshake's buffers 204,800; the stashed datagram 65,535 |

## Done

| Change | Before | After | Seen by a peer |
|---|---|---|---|
| Peer uni streams bounded by the 8 we offer, not 100 | h3 +1.9 MB, stream map +0.3 MB | | no |
| CID rings (`SmallQ`) counted at the capacity they are made with, 16 bytes a slot, not 8 a queued entry | 1,696 | 2,256 | no |
| A section's bytes and its line records share the 32 KiB budget (`sec_fits`: a line counts 32 bytes more than its name and value, RFC 9114 section 4.2.2, and its record takes 20) | 62,496 a head | 38,663 | no |
| A received byte is in a ring or in a queued event, never both (`lemma_heap_ev_bytes`, `dead_ev_ok`) | 3,196,424 | 2,147,848 | no |
| The CRYPTO send cap follows `TLS_SEND_MAX` | 2 x 303,424 | 2 x 156,608 | no |
| Every heap buffer in a sum has its own term, bounded by proof: the connection IDs in the transport parameters (`TransportParams::mem_len`, in the parser, in its result and in our own), the route table's nodes (`nod3`, `conn_nodes`) | justified by comments | proved | no |
| Every size a sum charges is checked by rustc (`const` asserts), not by a test. A held head's node and own fields were charged 64 bytes and take 328 | 64 a head | 384 | no |
| The transport parameters' parser lives only while a ClientHello may come, when there are no streams, so it is counted in their share (`lemma_mem_early`). A handshake that failed inside a ClientHello kept the parser until the connection was dropped; it is now freed at the failure | 532,540 | 0 | no |
| The certificate names' trie is copied once into a buffer of its exact size (`Trie::fit`) | 12,582,936 | 6,291,468 | no |
| Caps set near their sums; h3's parts named by h3 (`h3_conn_parts`), not by buffers it no longer has | 22,806,528 a connection | 13,774,848 (with the row above) | no |
| Each batch of lost packets keeps the RTT estimate of each of the 16 paths (128 KiB; RFC 9002 §7.6.2 judges a loss by the estimates it was found with). Paid from the caps' slack: `mem_h3` at its sum, the glue's queue 0xF_D000 (`H3S_PIECE_CAP`, so what a response may be, as before) | 13,774,848 | 13,774,848 | no |

## Back-pressure for headers: the obstacle

Heads and trailers are 7.8 MB of the 13.8 MB: each of 100 streams may hold a head waiting for its answer and a trailer
section being decoded. The plan was to leave a field section undecoded, its flow-control credit withheld, until budget
is free. It cannot be proved live as stated:

1. Request A is decoded and holds the budget. Its answer needs its body.
2. Sixteen other streams send 64 KiB each that we leave unread. They hold the whole connection window
   (`LOCAL_MAX_DATA`, 1 MiB).
3. A's body cannot arrive, so A never ends, and its budget is never freed.

Returning the connection credit for the unread bytes removes the deadlock but not the memory: each stream may then hold
its own window, 64 KiB, which is more than the 38,663 of the decoded head.

What does work, each a decision for the owner:

- **A smaller `MAX_FIELD_SECTION_SIZE`.** It is advertised in SETTINGS. At 16 KiB a head takes 22,279, which saves
  3.3 MB a connection. Larger headers are then refused.
- **A smaller limit for trailers alone**, refused above it. RFC 9114 has no separate setting for it.
- **Answers that never wait for a body.** The shipped handler answers from the head, so the budget would always drain;
  the proof would then hold for this handler only.

## Next

1. Bound what one turn allocates and frees, and put it into `mem_shipped`, so that nothing the process holds is left out.
   Counted with an allocator around `Server::turn` over the shell's rustls tests (ordinary traffic, not a bound): at
   most 9,999 bytes in a turn, 109,802 before `parse_payload` stopped reserving an 88-byte frame per payload byte. A
   payload of more than 16 frames still reserves that, up to 5.8 MB for a 65,535-byte datagram. Verus keeps no record of
   allocations, so a bound needs a ghost meter through the fns that allocate; its form is asked of cl-live.

## Looked at and left

- The CRYPTO receive stores, 385,023 each: a node of 64 bytes is charged for each of 4096 one-byte runs. A page ring with
  a bitmap would take about 95,000, but only over a bounded span of offsets, and the store takes the 4096 bytes of RFC
  9000 section 7.5 at any offset (`lemma_crypto_floor`). A ring would refuse frames that are accepted today.

- A smaller piece for the glue's pending queue (1,048,576, mostly room for a first piece of up to 983,040): built, and
  taken back. At 69,632 it saves 917,504 a connection, but `allowed_h3s_send_err` and `allowed_qs_send_err` allow
  `Rejected` where `h3s_resp_over` holds, so a smaller `H3S_PIECE_CAP` widens an allowed error, which the user's rules
  forbid. The user's to lift.
- A stream's delivered head and its head's decoder are never there at once, but this saves nothing: the trailers use the
  same decoder (`ReqStream::hd`, `head_bytes_max`) while the head waits for its answer, so a stream still takes both.
- Dropping the trailers, which the shell discards unread: ruled out. `SpecOutput::RequestEnd` promises their content, and
  an application API will want them.

## Not started

- Compare the limits with quiche, quinn and ngtcp2, from their source, before fixing the numbers above.
- Containers reserved at their cap up front: not surveyed.
- Removing one h3 request entry frees its trailer lines in one call: charged, not split.

Proposed wording for rows this branch does not own (their text is unchanged):

- `bind-maxconns`: the memory side is `theorem_mem_shipped`; what is left is admission and eviction.
- `cat-C10`: the slots' and tables' sizes are bounded; what is left is growth on a gated packet only, and the CPU figure.
- `sc-cf-path-evict`, `aud-s6`: no change; path slots are fixed at `MAX_PATHS` and add nothing to the bound.

## Proof notes

`hide` is not free: each one adds a fuel axiom, and in `lemma_refeed_end` that axiom alone took 78,000 instantiations and
the whole rlimit. Splitting a lemma so that each part opens one step cost 0.44M where hiding cost over 12M.
