# Index (db/btree, crate dbtree): design

A B+-tree on 4092-byte pages, updated in place inside one atomic batch of the layer below. No escape hatch; nothing of this
crate is in `TRUSTED.md`. To trust it, read `store.rs` (what it asks for), `BTree`'s `ensures` in `btree.rs`, and `holds`.

| module | what |
|---|---|
| `store` | the trait `PageStore` (read, write, alloc, free, with ghost counters) |
| `order` | `dbspec`'s key order as broadcasts, `less`, `copy` |
| `node` | cells, sizes, the page codec (`enc`, `encode`, `decode`, `lemma_enc_inj`), search, the split point |
| `page` | a page read where it lies: `Node` finds a key by its offsets, `lemma_one_place` says it is the place `node::find` finds in the decoded page |
| `tree` | the ghost tree: `wf`, `stored`, `has_kv`, `step`; splice, join, cut and height lemmas |
| `update` | one put or delete: `emit`, `rebalance`, `update` |
| `btree` | the public API, `holds`, `lemma_unique`, `lemma_frame` |
| `check` | is there a tree in pages of unknown content? `node::parse` is its total decoder |
| `chain` | one long value on pages of its own: write, read, free, check |
| `big` | the map with long values: `BigTree` over `BTree` and `chain` |
| `mem` | a store in memory, proved to meet the trait |

## Decisions

1. **Cells are (key, bytes) in both kinds of node.** An inner cell is (start of the child's range, child page), so a node has as
   many keys as children (btrfs, LMDB). Search, split and join are then one piece of code and one proof for leaves and inner
   nodes. Cost: one more key per inner node.
2. **Balance by bytes, not by count**, for keys and values of any length: every node but the root is at least a quarter full
   (`MIN_FILL`), and a cell is at most a quarter of a page (`MAX_CELL`, SQLite's rule). Hence an overfull node always has a
   legal cut, and an inner node has at least two children, which gives the height bound.
3. **One write path.** Whatever changed below, a node goes out through `emit` as one page or two; an underfull child is joined with
   a neighbour and goes through `emit` too. A changed separator can be longer than the old one, so a *delete* can split the
   parent: the known trap of variable-length keys needs no case of its own here.
4. **The root page never moves** (SQLite). A split root's left half moves to a fresh page; a last child is copied up.
5. **No sibling pointers.** `scan` finds the next leaf from the parents, so an update touches one path only and pages can later be
   copy-on-write.
6. **Meaning is membership.** `has_kv(t, k, v)` says some leaf holds the entry; order is needed only to show that search finds it.
   Every structural change is a `splice` of a list of subtrees over the same key range, so splits and joins keep the meaning
   by index arithmetic alone.
7. **Cost through the store.** `reads()` and `writes()` are ghost counters of the trait that every operation advances by one, so
   a bound on them cannot be met by forgetting to charge.
8. **Errors.** The handle is unchanged on an error and the caller rolls the batch back; no undo in the tree. The caller goes back to the
   handle it `save`d at the start of the batch.
9. **The check decodes, encodes again and compares**, so a page is accepted only if it is byte for byte what `encode` writes, and the format
   is described once. It follows no pointer to a page already taken, so circles and shared pages end it; the depth limit keeps a
   made-up file from exhausting the stack, and `lemma_depth` shows that no real tree is that deep.

10. **Long values are a layer, not a case in the tree.** The tree stores a byte 0 and the value, or a byte 1, the length and the first page of a
   chain (SQLite's overflow pages, but the whole value goes there: no prefix stays in the leaf, which keeps
   leaves small and the format simple). No proof of the tree changed. A change writes the new value's pages, then the
   tree, then frees the old value's pages, so at each point every page has one owner. Cost: one byte an entry, and 1017 bytes
   where 1018 fit.
11. **Chains are followed by length**, not up to a 0: the last page's link must be 0, but a reader never follows more pages than the length asks
   for, so a made-up file cannot send it in circles.

12. **A page is searched where it lies.** `Node` reads the length of each cell (one pass, two bytes a cell) and then searches by halves in
   the bytes; only what is returned is copied. What a page means is still said by `enc` and `decode` alone: `Node` promises the
   cells of the decoded page, and the proofs above it did not change. A slot table in the page would save the pass over the lengths, but it is
   another format; the pass costs less than the read of the page. An inner page is decoded only when it is rewritten.
13. **A write gives back what it replaced.** The path is walked anyway, so whoever needs the old value (`Mvcc`) looks nothing up before.
14. **No cursor that keeps its path.** A scan goes on by key, with a descent for each leaf (`span`), so a write between two steps needs no rule
   and a step holds no page. The inner pages of a descent are in the pager's cache.
15. **A node that overflows at its end is cut near its end** (`Cells::split_for`): the left part keeps all it can while the right one is legal,
   about three quarters. Keys that come in order, as in a copy or an append, never return to the left part, and a cut in the middle left all
   pages half full. Any other cut is in the middle.

## Bounds

Height `h <= lg(n)`: a non-root node of height `h` has at least `2^h` keys below it (`lemma_many`). `get` reads `h + 1`
pages; `put` and `delete` at most two a level and one at the root; `scan` two descents. `2` is the worst case, for 511-byte
keys; with 16-byte keys an inner node has 32 children or more. That better bound is not stated.

Work between page operations is a constant number of passes over at most three pages' cells. That is by reading, not a theorem:
the counters count page operations only.

## Limits and next steps

* A value over 2^30 bytes returns `TooBig`. The limit is ours, about SQLite's default; the format has 8 bytes for the length.
* A key over 511 bytes returns `TooBig`. Longer keys need the same treatment in both kinds of node, and a comparison then reads pages.
* A leaf that stays between the least and the greatest fill is changed by moving its bytes (`page::Node::spliced`); only one that is cut or joined, and an inner node that gets or loses a cell, is decoded and encoded as a whole. Half of the work of a load was that.
* `scan` goes forward only. A backward scan is the mirror image of `descend`'s neighbour.
* A full-range read costs a descent per leaf; a cursor that keeps its path would cost one read per leaf.

## The review (`../reviews/btree.md`), finding by finding

| # | now |
|---|---|
| 1 handle after a dropped batch | `save`, taken when the batch begins; `dbpager::kv` uses it |
| 2 entries over 1018 bytes | `db/pager` did not cover it. Values up to 2^30 bytes now (`big`); keys over 511 bytes and batches over the log are refused at commit as `TooBig`, and `dbkv::api` checks a `put` at once |
| 3 no word about crashes | said in `store.rs` and the interface |
| 4 `scan` may return one entry | a batch that began at a `next` holds a quarter of a page or more, and none more than a page, in the `ensures` |
| 5 counts are of calls | the tables say so |
| 6 a page between `alloc` and `write` | `alloc` ensures it has `PAGE` bytes |
| 7 `destroy` | takes `&self`; the limit on dropping a large tree is stated |
| 8 an error needs no cause | `faulty`: a failed `read`, `get` or `scan` implies it. Not for writes: the pager's read-only store refuses them, and `alloc` can find the file full |
| 9 names after the merge | one trait and one `lemma_unique` are left. Not renamed: a cosmetic change to files several sessions edit |
