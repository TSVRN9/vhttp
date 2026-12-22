# Area: memory (cl-membound)

What is proved, what the number is made of, and the order in which to bring it down. Sizes are bytes.

## Proved today

`theorem_mem_shipped` (`crates/shell/src/cost.rs`): a connection holds at most 25,427,968 (24.25 MiB), there are at most
102 slots, and slots and tables together hold at most 2,610,429,952 (2.43 GiB). `H3Conn::lemma_mem`, `Conn`'s
`lemma_mem` and `lemma_streams_mem_cap` derive the parts from the containers' caps.

The bound is true but too large: it lets each of 102 peers cost 24 MiB.

## What one connection's cap is made of

| Part | Cap | Main terms |
|---|---|---|
| h3 (`mem_h3`) | 8,650,752 | 100 request streams at 63,264; 100 peer uni streams at 20,816 |
| QUIC (`conn_mem_cap`) | 7,340,032 | stream map 2,488,616; event data 1,048,576; CRYPTO receive 3 x 385,023; recovery 655,360; CRYPTO send 2 x 303,424; about 1.3 MB of headroom |
| held request heads (`held_max`) | 6,256,000 | 100 at 62,560 |
| the glue's pending queue | 1,048,576 | one connection window |
| TLS, the server glue and rounding | 2,132,608 | the remainder of the cap |

Decoded field sections are 12.5 MB of the 25.4 MB: each stream is charged a whole section twice, once in its decoder or
trailer section and once as a held head.

## Order of work

The savings are estimates from the table, not proofs.

1. **Bound peer uni streams by what we offer.** The shipped parameters offer 8 (`units_g/impl_units.rs:186`), but
   `local_tp_ok` and `H3_MAX_PEER_STREAMS` admit 100 and the bound charges for 100. Split `MAX_LOCAL_STREAMS` into a bidi
   and a uni limit. No peer sees a change. Saves about 1.9 MB in h3 and 0.28 MB in the stream map.
2. **One budget per connection for decoded field sections.** Decoders, trailer sections and held heads draw on it; a stream
   that would pass it is rejected and the connection lives. At 1 MiB this saves about 11 MB. 100 concurrent requests stay
   (RFC 9114 section 6.1 asks for no fewer) while their heads are small, which is the usual case.
3. **Count received bytes once.** The stream rings, the event queue and the glue's pending queue are each charged a whole
   connection window (1 MiB). Check first when credit is returned: if only on consumption, one window bounds all three.
4. **Then set the caps to the derived sums**, so no part carries headroom, and state the theorem at the server's top API
   from the configuration.

Steps 1 to 3 should leave about 7 to 9 MB a connection, under 1 GB in all. Going lower means a smaller `LOCAL_MAX_DATA`,
which costs throughput on long paths.

## Decisions that are the owner's

- Step 2 changes what a peer sees: requests are rejected when many large heads arrive at once.
- The budget's size in step 2, and whether `LOCAL_MAX_DATA` stays 1 MiB.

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
