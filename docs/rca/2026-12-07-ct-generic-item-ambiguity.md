# Every h3 CT root was rejected as ambiguous behind a red E9 block (phase sc, F-CTA)

Status: fixed on phase-sc-cta (f06c034). The fix makes `ctmir::rel::item_may_be` exact for every instance-less item
whose name holds a `<`, proves it against the keys such an item's instances can have, and pins it with two fixtures.
C13, compounded by masking (the class of `docs/rca/2026-12-07-ct-binary-red-across-merges.md`, on phase-sc-ctbin).

- **Defect**:
  - A manifest root must name exactly one item of the dump (`root_of`). `item_may_be(m, k, root)` decides which items
    could be the root. An item with no instance whose name held `::<` matched every root unless it was a closure (F-CT's
    rule, `docs/rca/2026-12-06-ct-root-ambiguity.md`, which left exactly this case open as "conservative").
  - The H3-HC merge (9de9a99) brought h3's `ReqStream<H>` (generic over its `HeadDec` seam, commits 2449fa7..222f4f5).
    rustc prints its fns as `h3::req_stream::ReqStream::<H>::on_data_b` and so on; none has an instance in h3's own dump
    (the server instantiates it). h3's shipped dump holds 18 such items, 11 of them not ghost. Each made every h3 root
    ambiguous, so `ct-check.sh` failed at `selftest parsers (h3)`: each of its 14 `fail h3::..` lines was `root is
    ambiguous: several fns of the crate share its key`.
  - A second gap of the same rule, latent: a generic item whose name holds a `<` but no `::<` (a qualified path:
    wire's `<wire::varint::QuicVarInt<MINIMAL> as vest_lib::prelude::Parser<&'i [u8]>>::parse`, byteq's
    `<T as byteq::capvec::Elem>::blank`) matched only a root equal to its name, while its instances' keys print the
    substituted arguments (`QuicVarInt<true>`). Such an item could share a root's key without the check seeing it. No
    root has hit it, because coherence keeps a monomorphic fn from printing as an instance of a generic trait impl. The
    checker did not rely on that, and it rests on no premise that says so.
- **Escape**:
  - The parsers selftest runs after the E9 real-tree block in ct-check.sh. E9 was red on phase-sc from before H3-HC until
    F-E9R (cb9b44e), so no ct-check run reached the selftest while h3 changed under it. F-CT's "selftests passed"
    predates the H3-HC merge.
  - Same masking as CT-BIN's defect 1: a gate accepted red stops reporting anything new. The fixtures had no generic
    impl, so the one stage that runs before E9 never exercised the arm.
  - The rule's soundness was argued in a doc comment, with no lemma stating what a possible key is, so the qualified-path
    gap went unnoticed.
- **Class**: C13 CHECKER IDENTITY (which fn a name denotes), compounded by masking: a red gate hides a later failure.
- **Catch**:
  - Proof, for the whole class:
    - `rel::may_key(name, key)` states the keys an instance of an instance-less item can have: the name itself if it has
      no `<`, otherwise the name's head (its text before its first `<`, less the `::` of a `::<..>` list), any text,
      then its tail (the text after its last `>`), ending in `}` if the name does.
    - This is the MIR-channel naming fact the rule always rested on, now stated in full: rustc prints generic
      parameters, and an instance's arguments for them, only between angle brackets, and `ct_key` removes `::<..>`
      lists.
    - The fixture dump shows the fact: the item `ct_fixtures::fx::gen_impl::<impl ct_fixtures::fx::Gen<T>>::twice` has
      the instance key `..::<impl ct_fixtures::fx::Gen<u8>>::twice`. So comparing paths with only the `::<..>` lists
      erased would wrongly exclude such an item.
    - `item_may_be`'s instance-less arm is `name == root`, or the name holds a `<`, F-CT's closure rule holds, and
      `frames(name, root)` holds: the root starts with the head and ends with the tail, the two apart.
    - `lemma_may_be_complete` proves that every possible key makes the item a candidate, so the ambiguity check stays
      sound. `lemma_may_be_exact` proves the converse, so the rule rejects nothing beyond the naming fact.
    - The exec twin (`lower_fn::may_be`, `x_angle_frames`) is checked against the spec, and the CT theorem quantifies
      over `item_may_be`.
  - Fixtures, diffed by ct-check.sh against `tools/ct-fixtures/expected.txt`:
    - `pos_root_beside_generic_impl` (`ok`) sits beside `Gen::<T>::get` and `gen_impl::<impl Gen<T>>::twice`.
    - `Amb::run` stays `reject .. Root`: its key is also a possible key of the instance-less `Amb::<[u8; N]>::run`.
  - Not closed: the masking. A red gate accepted across merges still hides what lands behind it. CT-BIN proposed a pin
    of a red gate's exact lines; the coordinator decides.
- **Evidence**:
  - The fixtures with ct-front built from the old rule: 61 verdict lines differ from expected.txt. Every root that was
    not already a `Root` reject turns into `reject .. Root`.
  - With the fix they match expected.txt.
  - Replaying the new rule over the shipped dumps (crypto, wire, h3, quic, tls, quictls), every manifest, parser,
    selftest and cost root has exactly one candidate.
  - The real `scripts/ct-check.sh` on f06c034 runs to the end with exit 0: `selftest parsers 39/39`, `fixtures 64/64`,
    `e9 real tree 6142 roots ok`, `glue ok (15 roots: tls, quictls, quic)`, `dumps 56/56`.
