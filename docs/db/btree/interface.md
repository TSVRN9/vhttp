# Index (db/btree, crate dbtree): interface

Status: everything below is implemented and verified. Exact contracts: `db/btree/src/{store,btree}.rs`.

## Below: `store::PageStore` (the pager implements it)

Pages of `PAGE` = 4092 bytes (a block less `db-disk`'s checksum) by `u64` id, inside one atomic batch. Spec state: `wf()`,
`pages() -> Map<u64, Seq<u8>>`, ghost counters `reads()` and `writes()`. Ops: `read`, `write`, `alloc`, `free`. `base()`, of a type the implementer picks, is
what no call changes; every tree operation keeps it (the pager puts its committed state and past there). `faulty(base)`: the devices below may
fail; a `read` that fails implies it, so on sound devices `get` and `scan` never return `Err`.
Nothing here speaks of a crash. The implementer must make all writes between two commits reach the device atomically;
that is `dbpager::vol::Vol::commit`'s theorem, and `lemma_unique` lifts it to maps.
On an error a `write` or `free` may leave its one page in any state. The tree never sees a torn or corrupt page: `read` returns
what was written, or an error.

## Above: `btree::BTree`

    pub struct BTree { pub root: u64, pub m: Ghost<Map<Seq<u8>, Seq<u8>>>, pub foot: Ghost<Set<u64>> }

`t.inv(pages)`: the pages `t.foot@`, and no others, hold a B+-tree at `t.root` whose entries are exactly `t.m@`.
`space::lemma_space`: `foot` has at most one page for each 490 bytes of the entries (`mass`, 5 bytes more for each), and one. It follows from the least fill of a node, 1022 bytes, and
from values of at most 506 bytes never having pages of their own (`big::LONG`).
`root` never changes, so a catalog can store it (SQLite's rule).

| call | result | calls of `read` | calls of `write`, `alloc`, `free` |
|---|---|---|---|
| `create(store)` | empty tree on one fresh page | 0 | 2 |
| `open(root, Ghost(pages), Ghost(m), Ghost(foot))` | the handle again, e.g. after recovery; requires `holds` | 0 | 0 |
| `get(&self, store, key)` | `m[key]` | `lg(n) + 1` | 0 |
| `put(&mut self, store, key, val)` | `m.insert(key, val)`, returns the old value | `2 lg(n) + 2` | `5 lg(n) + 6` |
| `delete(&mut self, store, key)` | `m.remove(key)`, returns the old value | `2 lg(n) + 2` | `5 lg(n) + 6` |
| `scan(&self, store, from, to)` | one batch, at most a leaf, in key order, and where to go on | `2 lg(n) + 2` | 0 |
| `save(&self)` | a copy of the handle, to go back to if the batch is dropped | 0 | 0 |
| `destroy(&self, store)` | frees the root; requires an empty map (empty it by `scan` and `delete`) | 0 | 1 |

`n` is the number of entries, `lg(0) = 0`, `lg(n) = floor(log2 n)`. The bounds hold on the error paths too. They count calls, not device
operations: the pager's `alloc` may read a page of its free list, and a written page goes to the log and later to the file.

* Keys: at most `MAX_KEY` = 511 bytes, memcmp order. Key and value together: at most `MAX_ENTRY` = 1018 bytes. Outside that,
  `put` returns `Error::TooBig` (exactly then) and changes nothing. Longer values: `big::BigTree`, below.
* `scan` returns `(entries, next)`: exactly the entries of `[from, min(to, next))`, sorted; `next` is `None` when the range is
  done, else it is above `from` and `entries` is not empty. Go on with `from = next`. A batch is at most a page of cells, and one that began
  at an earlier batch's `next` and does not end the range is at least a quarter of a page (`MIN_FILL`), so a scan of `b`
  bytes of cells takes at most `b / MIN_FILL + 2` batches (each batch's size is an `ensures`; the sum is by hand).
* Recovery: `holds(pages, root, m, foot)` is the invariant as a predicate on pages, and `lemma_unique` says `m` and `foot` are
  determined by `pages` and `root`, so a recovery function can take them by `choose`.
* `span` is `scan` before anything is copied: the leaf, and which of its cells are in the range. `BigTree::outline` and `Kv::chunk` read from it.
* Frame: pages outside `foot` are untouched, new pages were not allocated before, no page leaks. `lemma_frame`: a tree whose
  pages did not change keeps `inv`, so several trees (tables, indexes) share a store when their `foot`s are disjoint.
* Errors: on `Error::Store(e)` the handle is unchanged and only pages of `foot` (or fresh ones) may have changed. Roll the store
  back to the pages before the call and the handle is valid again. A store that can only drop the whole batch goes back
  further than that: then use the handle `save` returned when the batch began.
* `destroy` empties nothing itself: dropping a large table is a `delete` per entry, and all in one batch may exceed what the log
  takes at once. Drop it over several commits, the catalog entry first.
* `check::tree(store, root, avail)`: is there a tree at `root`? For pages that may hold anything. Reads each page at most once, takes
  the tree's pages out of `avail`, is at most 64 deep, and is exact: what it accepts `holds`, and it accepts whatever does.

## Values of any length: `big::BigTree`

The same calls with values up to `MAX_VALUE` = 2^30 bytes; keys as before. What the pager uses. `inv`, `holds`, `lemma_unique` and `lemma_frame`
mean what they mean for `BTree`, and `foot` includes the pages of long values, so none of them leaks either.

| call | result | calls of `read` | calls of `write`, `alloc`, `free` |
|---|---|---|---|
| `get(&self, store, key)` | `m[key]` | `lg(n) + 1 + pages_for(value)` | 0 |
| `put(&mut self, store, key, &val)` | `m.insert(key, val)`, returns the old value; `TooBig` exactly when `!big::fits(key, val)` | `2 lg(n) + 2 + pages_for(old)` | `5 lg(n) + 6 + pages_for(old) + 2 pages_for(val)` |
| `delete(&mut self, store, key)` | `m.remove(key)`, returns the old value | `2 lg(n) + 2 + pages_for(old)` | `5 lg(n) + 6 + pages_for(old)` |
| `scan(&self, store, from, to)` | a batch, as `BTree::scan`'s, every value loaded | `2 lg(n) + 2` and the values' pages | 0 |
| `outline(&self, store, from, to, most)` | the next entries of `[from, to)`, at most `most` and one leaf; a long value is only marked (`Slot::Long`), its pages not read | `2 lg(n) + 2` | 0 |
| `create`, `open`, `save` | as `BTree`'s | | |
| `check(store, root, avail)` | as `check::tree`, values included, each of their pages read once | not bounded in the contract | 0 |

`pages_for(n) = ceil(n / 4084)`, an upper bound: a value with `key + value <= 1017` stays in the leaf and has no pages. `put` and `delete` return no old value.
Not here: reading or writing a part of a value (every call holds whole values in memory), sharing or compressing pages.
