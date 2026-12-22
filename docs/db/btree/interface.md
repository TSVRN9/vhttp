# Index (db/btree, crate dbtree): interface

Status: everything below is implemented and verified. Exact contracts: `db/btree/src/{store,btree}.rs`.

## Below: `store::PageStore` (the pager implements it)

Pages of `PAGE` = 4092 bytes (a block less `db-disk`'s checksum) by `u64` id, inside one atomic batch. Spec state: `wf()`,
`pages() -> Map<u64, Seq<u8>>`, ghost counters `reads()` and `writes()`. Ops: `read`, `write`, `alloc`, `free`. `base()`, of a type the implementer picks, is
what no call changes; every tree operation keeps it (the pager puts its committed state and past there).
On an error a `write` or `free` may leave its one page in any state. The tree never sees a torn or corrupt page: `read` returns
what was written, or an error.

## Above: `btree::BTree`

    pub struct BTree { pub root: u64, pub m: Ghost<Map<Seq<u8>, Seq<u8>>>, pub foot: Ghost<Set<u64>> }

`t.inv(pages)`: the pages `t.foot@`, and no others, hold a B+-tree at `t.root` whose entries are exactly `t.m@`.
`root` never changes, so a catalog can store it (SQLite's rule).

| call | result | page reads | page writes, allocs, frees |
|---|---|---|---|
| `create(store)` | empty tree on one fresh page | 0 | 2 |
| `open(root, Ghost(pages), Ghost(m), Ghost(foot))` | the handle again, e.g. after recovery; requires `holds` | 0 | 0 |
| `get(&self, store, key)` | `m[key]` | `lg(n) + 1` | 0 |
| `put(&mut self, store, key, val)` | `m.insert(key, val)`, returns the old value | `2 lg(n) + 2` | `5 lg(n) + 6` |
| `delete(&mut self, store, key)` | `m.remove(key)`, returns the old value | `2 lg(n) + 2` | `5 lg(n) + 6` |
| `scan(&self, store, from, to)` | one batch, at most a leaf, in key order, and where to go on | `2 lg(n) + 2` | 0 |
| `destroy(self, store)` | frees the root; requires an empty map (empty it by `scan` and `delete`) | 0 | 1 |

`n` is the number of entries, `lg(0) = 0`, `lg(n) = floor(log2 n)`. The bounds hold on the error paths too.

* Keys: at most `MAX_KEY` = 511 bytes, memcmp order. Key and value together: at most `MAX_ENTRY` = 1018 bytes. Outside that,
  `put` returns `Error::TooBig` (exactly then) and changes nothing. Longer values: the layer above splits them over keys.
* `scan` returns `(entries, next)`: exactly the entries of `[from, min(to, next))`, sorted; `next` is `None` when the range is
  done, else it is above `from` and `entries` is not empty. Go on with `from = next`.
* Recovery: `holds(pages, root, m, foot)` is the invariant as a predicate on pages, and `lemma_unique` says `m` and `foot` are
  determined by `pages` and `root`, so a recovery function can take them by `choose`.
* `Kv::seek(from)` is `scan(from, None)`'s first entry.
* Frame: pages outside `foot` are untouched, new pages were not allocated before, no page leaks. `lemma_frame`: a tree whose
  pages did not change keeps `inv`, so several trees (tables, indexes) share a store when their `foot`s are disjoint.
* Errors: on `Error::Store(e)` the handle is unchanged and only pages of `foot` (or fresh ones) may have changed. Roll the store
  back to the pages before the call and the handle is valid again.
