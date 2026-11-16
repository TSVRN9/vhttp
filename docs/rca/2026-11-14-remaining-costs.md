# RCA: the 2026-11-12 cost sweep missed sites and read none of them mechanically (phase 9b4)

Skeleton (9b4 Task 1). Task 16 completes the Catch and Evidence bullets once the gates are wired.

- **Defect:** these are the network-input sites that grow, shift or drain in amortized or output-sensitive steps.
  - The rows of spec §1: quic Q13-Q27 and Class B, tls T7, T8, T10, T11 and the chain row, and server S1-S9
    (docs/superpowers/specs/2026-11-14-phase-9b4-remaining-costs-design.md).
  - Thirteen sites the 2026-11-12 sweep did not list (spec §1, "Missed by the sweep"), named in eleven entries:
    - `parse_ack`, a per-range push into attacker-sized input, before the handshake;
    - `unpend`, `used_tokens`, `reversed`, `keep_cids` and `validated_paths`;
    - `push_removes`/`push_adds`;
    - pipeline.rs:353;
    - quictls server.rs:613 and :898;
    - `put_ncid_body`;
    - `transmit`'s `clear`.
  - One sweep row is an error. Q24 (`stream_run`) was filed as receive-path, but its only caller is the ACK path.
  - Task 1's MIR walk (spec §9a) found more that §1 does not list:
    - 34 GROW/SHIFT/COPY sites in `crypto` (HKDF expand, AES-GCM seal, ECDSA DER, bignum padding); owner: plan Task 7a
      (exact-capacity buffers, digests re-pinned with a recorded disassembly review; owner decision 2026-11-16);
    - a growth hidden in a body-less third-party call (`<Vec<u8> as vest_lib::..::OutputBuf>::write_byte` under
      `QuicVarInt::serialize_into`); owner: the builders task (Task 13), and the gate fails closed on it until then;
    - two recursive frees on the input path: the Handshake `CryptoStream` replaced on key discard (quic conn.rs:3244)
      and `CryptoStream::restart`'s `Frags` (crypto_stream.rs:328); owner: re-checked when 9b2 merges (9b2 Task 6
      retires crypto stores into teardown slots), else Task 12;
    - three loops inside std bodies that re-enter workspace closures (`deadline`, `index`, `on_datagram`'s `addrs`
      scan); owners in spec Appendix B (10a, Task 15, Task 15);
    - the two `Rng` calls (server/src/lib.rs:154, :283), unresolved fn pointers: the gate fails closed on them until
      Task 4 makes `Server` generic over its RNG.
  - The "loop that calls nothing" class: a loop that only reads makes no growth or shift call, so no call-based list
    sees it. 9b5's R10 is one: quictls `on_params` parses a whole transport-parameter value in one call.
  - The gate's own first version (9b4 Task 2) had gaps, found in review. Each now fails with a demo in
    scripts/input-cost-demos.sh. The class: a catch anchored on where something is made or named, not on what reaches
    the boundary.
    - Fn pointers and `dyn` values made outside a scanned block were missed: a field set at startup, a static,
      LazyLock, or a value behind Box, Rc or Arc. A workspace `Display` impl reified by std for `_eprint` was missed
      too. The gate now decides by the argument's type at every call into non-workspace code.
    - A `vec::IntoIter` or `Drain` drop was classed by its type, not its glue.
    - Loops inside `run`'s event loop were exempt with the loop itself.
    - The dump-key F4 rule missed `std::intrinsics::catch_unwind`.
    - A budget parameter outside `verus!` exempted a loop.
    - Fix round 1's type check still let four shapes through. In each, the pointer hides in a non-generic std
      struct, or the call is a vtable drop:
      - an `io::Error` holding a workspace error, printed;
      - a `Box<dyn Any>` of a recursive type, dropped;
      - an `io::Error` with a recursive payload, dropped;
      - a `RawWakerVTable` of workspace fns.

      A shell-local `macro_rules! verus` defeated the text-matched budget exemption.
    - The class: catches anchored on where a pointer is made, which is open-ended.
    - Fix round 2's call-site rule modelled pointer and vtable dispatch, not link-time symbol binding. A workspace
      `#[global_allocator]` made every std allocation run workspace code that the MIR never shows calling. An
      `INDIRECT` allowance keyed by a generic key vouched for any instantiation (`drop_glue::<dyn Any>`).
      - The catch: these attributes, and `#![feature`, fail at the source. An allowance names its full instance, its
        targets are checked against the dump, and it is pinned to its sites. Each has a demo.
    - Fix round 3's mechanisms each matched one spelling.
      - The class: a text rule must match the name, not one spelling of it, and an allowance must not vouch by name
        across type erasure.
      - Escapes found:
        - `cfg_attr`, `$meta`, `#[path]` and `include!` got past the attribute ban;
        - aliases and `syscall` got past the signal ban;
        - a full instance name hides what sits behind a `dyn` or fn pointer;
        - the body pin dropped which static a constant points at.
      - The catch:
        - token bans, with `#[path]`/`include!` targets read and no build.rs or proc-macro;
        - a libc allow-list;
        - a binary symbol-table check;
        - an erasure check that backs each non-diverging allowance;
        - allocations canonicalized in the body pin, and static reads refused.
      - Each has a demo.
    - Fix round 4's file list and allocator check still came down to directory walks and name matches.
      - Escapes found:
        - `cfg_attr(path)`, `include` aliases, nested `#[path]` modules and `src/**/target/`;
        - workspace fns named `__rdl_*`;
        - a `package =` rename;
        - asm outside the input path;
        - a transmute that launders a pointer's type;
        - a reified fn item, or a callee body, that the body pin did not see.
      - The class: a rule that reads a stand-in (a directory, a name) for what the compiler and linker actually did.
      - The catch: rustc's dep-info as the source list, the server binary dumped, shims disassembled, more token
        and manifest bans, reified fn items named, and callee bodies pinned. Each has a demo.
      - Threat model (ruling): the gate catches honest regressions and fails closed on what it cannot analyse.
        Deliberate hiding is the review's job.
    - The catch (controller ruling): decide where it is called. Every reached indirect call fails closed, unless the
      std table allows that call site with its target set. A budget is exempt only in a crate verify.sh verifies.
      Demos for each shape.
- **Escape:**
  1. The sweep was a grep of source text, read by an agent. It had ghost noise (`Seq::push` in proofs), no
     reachability from the entry points, and no classification of what std calls cost. Nothing re-ran or re-checked
     it, so a missed site stayed missed.
  2. The 9b1 cost charge is structural. `scripts/cost-charge.sh` checks that loops update the ghost `work`, but the
     ensures are upper bounds the code states, so an undercharged loop still verifies (`cat-C15-semantic-cost`).
  3. The rfc-quantity gate resolves names by text (C8), so a constant reached through `use`, a trait path or a macro
     can resolve to the wrong item, or fail to resolve.
  4. The sweep's classes were growth and shift calls. A loop that only reads calls none of them, so the class could
     not see R10.
- **Class:** C15 (algorithmic cost not in contracts), and C8 for D4's name resolution.
- **Catch:** scheduled, 9b4 (Task 16 completes this bullet).
  - D2, `scripts/input-cost.sh` / `tools/input_cost.py`:
    - It reads the release MIR the compiler emits for the closure from the workspace fns that `server::run`'s loop
      calls.
    - Its classes come from a digest-pinned std table.
    - GROW, SHIFT, DROP and RCLONE may come only from listed wrappers.
    - Every reachable loop or recursion must be budgeted or listed in the shrink-only `tools/input-loops.txt` with an
      owner. Other violations go in the shrink-only `tools/input-cost-open.txt`.
    - A body-less, indirect or `dyn` callee fails closed.
    - It skips cleanup (unwind) blocks, because nothing catches a panic (an unwind ends the process): it fails closed
      on any `catch_unwind`, `resume_unwind`, `panic::set_hook`/`take_hook`, `std::thread` use or workspace `impl
      Drop`, each with a demo (F4 ruling).
  - D3, a linear ghost `Budget` decreased by every loop and recursion in the gated files. Verus's termination check
    then refuses a charge below what runs.
  - D4, rfc-quantity names resolved from Verus's VIR.
- **Evidence:** (Task 16 adds the gate demos and the mutants.)
  - The spec commits c1682dd, e65c3ee, 9eeffad and cebead4 (§1's re-read rows, Appendix A's mechanical list).
  - Spec §9 and §9a: Task 1's dump, the reachability counts, the loop seed, the DROP census, and the budget spikes
    with their mutants.
  - Later, Task 2's `--list` output, committed under `tools/gate-demos/input-cost/`.
