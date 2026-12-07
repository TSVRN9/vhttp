# Every root of quic, tls and quictls was rejected as ambiguous (phase sc, F-CT)

Status: fixed on phase-sc-fct (the commit that adds this file). The fix narrows `ctmir::rel::item_may_be` (and its exec
twin in `lower_fn.rs`). The catch is a fixture of the verified checker's run, `tools/ct-fixtures` root
`pos_root_beside_impl_closure`, pinned `ok` in `tools/ct-fixtures/expected.txt`. C12.

- **Defect**:
  - A manifest root must name exactly one item of the dump (`root_unique`). `item_may_be(m, k, root)` decides which
    items could be the root. An item with no instance whose name holds `::<` matched every root: its instances' keys
    could not be predicted from its name.
  - A closure's item never has an instance of its own. When a closure sits in a fn of an impl block written in another
    module than its type (all of quic's `conn/` submodules), rustc prints that item as
    `quic::conn::tx_collect::<impl quic::conn::Connection>::crypto_frame::{closure#0}`, so it holds `::<`.
  - quic has 583 such items (most are the closures Verus's `Ghost(..)` wrappers produce), tls 124 and quictls 37. Each
    one made every root of its crate ambiguous, so no root could pass in these crates.
  - The checker failed closed (a false reject, never a false accept), but CT roots outside crypto were impossible.
- **Escape**:
  - Every CT run so far analysed crypto, whose impl blocks all sit beside their types, and the fixtures, which had no
    closure inside such an impl. No input exercised the `::<` arm of `item_may_be` with a closure item.
  - The parser runs (wire, h3, quic) use `cost-root` lines, which resolve through instances only, so they never met
    the rule.
- **Class**: C12 SEMANTICS UNFAITHFUL/UNEXERCISED: a conservative rule of the verified checker that no input reached.
- **Catch**:
  - The rule is now exact for closures: a closure item's name, and the key of each of its instances, ends in its
    `{closure#N}` segment, a `}`. So it may be a root only when the root's key also ends in `}`
    (`ends_brace`). Verus checks the exec twin against the spec, and the CT theorem quantifies over `item_may_be`.
  - The fixture `pos_root_beside_impl_closure` sits beside `cl_impl::<impl ct_fixtures::fx::Cl>::get::{closure#0}`, an
    instance-less closure item whose name holds `::<impl ..>`. ct-check.sh diffs the fixtures' verdicts against
    expected.txt. Under the old rule every fixture root's verdict turns into `reject .. Root`, so the diff fails.
  - Not closed here: a non-closure generic item with no instance (a generic impl's fn) still matched every root. h3's
    `ReqStream::<H>` hit it at the H3-HC merge. Closed by `docs/rca/2026-12-07-ct-generic-item-ambiguity.md` (F-CTA):
    the rule is now exact for every instance-less name with a `<`.
- **Evidence**: before the fix, the first probe of the F-CT roots (quic, tls, quictls dumps of the shipped build)
  rejected every root with `Root .. root is ambiguous: several fns of the crate share its key`. With the
  fixture added and the old rule restored in ct-front's build, the fixtures' verdicts differ from expected.txt in 60
  `reject ct_fixtures::fx::.. Root` lines (every root that was not already a Root reject). With the fix they match
  expected.txt.
