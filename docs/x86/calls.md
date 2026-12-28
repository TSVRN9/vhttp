# Control flow and calls: the plan of the area

The goal: every CALL, tail call, jump table and loop of the shipped `.text` taken by the checker `tv` for all functions, and the accepted functions
composed into `whole::main_refines`. The checker itself is `design.md` §8. The measure is the census, `tests/tv_survey.rs` over the static executable.

## 1. The census (static executable, 851 function symbols)

This is the count from which the decision of §2 was made. Of 2026-12-22, with the rules of `design.md` §8.4: 21 accepted with all they call and 21 more but for a callee, 645 stopped at the signature, 84 on the MIR side,
49 loops without cuts, 11 at the return, 11 without a MIR body, 9 at a callee's entry. Giving `core::intrinsics::cold_path` a meaning in `ctmir::sem` moves none of the 84: each stops at the next reason (`TV_COLD=1`).

| Functions | Refused at |
|---|---|
| 645 | the signature: `abi_val::repr` gives it no meaning in registers and memory |
| 106 | the MIR side: a statement, or a callee without a MIR body or a signature |
| 54 | a loop: nobody proposes its cuts |
| 14 | (accepted with everything they call) |
| 11 | no MIR body of that name |
| 21 | the return, a callee without a row, or one instruction |

`&mut` parameters alone moved 6 functions out of the first row and accepted none. By their MIR locals, of 840 functions 358 have a raw pointer, `Box` or `Vec` in
the signature, 226 more have one in a local only, and 233 have none nor call a function that does (a number too high: generic callees count as plain).
Calls with `&mut` arguments are taken since; they moved no function by themselves, because their callers stop elsewhere first.

The 106, by the first thing that gives up:

| Functions | Refused at |
|---|---|
| 35 | nothing to do: the MIR never returns (`unreached`, the panic paths of `core` and `alloc`), so no `fn_refines` row says anything of them; the eff side shows they are not reached |
| 23 | `Transmute` (constructors of `Vec`, `CapVec`, `ByteQueue`; `Vec` in a local) |
| 18 | the cap on terms or fuel: a tree of paths, not a sum |
| 14 | a leaf function without a rule (`mem`'s routines, slices to arrays) |
| 10 | a callee that is marked, or has no MIR body |
| 6 | `==` on something that is no int, a read at an index of an array of aggregates |

## 2. The decision: rows over `sem_eff`

A `fn_refines` row speaks of `Val`s, in which an owner of heap memory has no address, so it cannot be stated for about three quarters of the
functions, whatever the checker learns. `main_refines` is stated over `ctmir::sem_eff_run::eff_run`, whose `Mem` has objects of bytes, raw pointers,
allocation and system calls. So everything below `rt_start` is checked over that semantics, and `fn_refines` rows stay for the leaf
functions that have a leakage clause (crypto).

Rejected: `Vec` and `Box` as special `Val`s in `repr` (each container of `alloc` would be trusted instead of run, and `main_refines` would still need a
bridge); inlining everything into one row for `rt_start` (no composition, and 850 functions in one certificate).

### 2.1 One simulation, no claim per function

`rt_start` serves for ever, so claims of the form "if the MIR call completes, the machine returns" cannot be put together into `main_refines`. The eff side is
therefore one simulation of whole configurations: a relation between `sem_eff::Cfg` and `MState`, and for each cut a finite piece of
both runs that leads from related states to related states. Function entries, returns from calls and loop heads are cuts alike. A call pushes a
suspended activation, a return pops one; a callee's run is never looked at under another stack, so no frame lemma is needed. Cuts are checked one by one, and
the theorem is an induction over the pieces.

**Where objects lie.** `Places` maps the shape of memory to an address, and every new object lengthens that shape, so a placement is a list of addresses by object
number, made along the run, and beside it the answers to `mmap` (`ef_sim::Ch`; `Er::Env` must be shown never to happen: `room`). **A placement is not where the
machine has the object.** LLVM merges equal constants, keeps one copy for two locals, builds a result where the caller wants it. So the relation gives each live public
object a machine place of its own (`eff_abi::Lie::at`), and its MIR address only needs room: a heap block's is computed from its place in the
allocator, every other object lies below (that both have room: `ef_room.rs`): a global or a
local has 2^20 addresses to itself (the largest local has 65535 bytes), the locals of all activations numbered through, so a call, a return and a loop that makes a local anew find
their places by counting (`ef_frame::laid`). A local that LLVM keeps in registers or removes is *private*: it has a MIR address and no
machine place, and its bytes are terms.

**Stack and address space.** Each suspended activation has a bound on what its callees take of both, a function of its arguments (`need`), because 102
functions of the image recurse; at a call the callee's bound and the frame fit in the caller's.

**The relation on memory.** One direction only: a MIR byte `By(b, _)` of a public object is the machine's byte at the object's machine place; `Un` says nothing. So
typed copies, padding and `MaybeUninit` need no cases. Of what is left of a pointer that was overwritten in part it claims nothing, so a write need not show that it cuts none. Live objects do not overlap, so what a load gives depends on the address, not on the
provenance; the provenance matters only for whether MIR goes on. Public bytes and arguments never carry the provenance of a private object, which is why
code that follows an address it was given cannot reach one.

**Permissions are facts.** Where MIR loads `n` bytes at `p` without undefined behaviour, `[p, p + n)` is in a live object, hence mapped for the machine: a fact
of the path, `Can(n, writable, p)`, and the machine's accesses are checked against such facts as they are against regions now.

The step rules take them so (E5). `Rho::may` is the set of bytes the run may read, and of those it may write; the term `Node::Can(w, p, n)` is 1 exactly if all of
`[p, p + n)` is in it, so a permission is an ordinary `Fact` and needs no way of its own through forks, cuts and case splits. `tv_sym::pin` says what `may` stands for: its
bytes are mapped and, if they may be written, writable (`tv_mem::may_ok`). `can_at` finds the fact that covers an access: one of constant length, whose term the
address exceeds by a constant. A load off the frame needs a region or a permission, a store a region or a permission to write. A row whose claim is `fn_refines` has `may` empty (`no_may`), and
its cuts refuse a fact of this kind.

A local that others may reach lies in the frame, where the machine state keeps terms by offset. Such bytes are a *hole* (`MS::hs`): no slot meets one, and an access that starts in one goes the way of an access
off the frame, permission and write log. What is private to the call is its part of the stack less the bytes that may be read (`tv_mem::priv_at`). Holes change only at cuts.

**After a panic** the machine may only report it and exit (`ef_sim::dies`, as `whole::dying` asks): the piece that ends in one shows it, once, of the panic handler.

**Risks, known.** (1) `main_refines` runs with `strict: false`, under which two `&mut` that overlap are no undefined behaviour, but LLVM assumes they do not. Where it
reorders accesses on that ground the piece is refused; the remedy is the claim under `strict: true`. (2) A pointer cast to an integer, or compared with another, shows its MIR address, which is not the machine's: `eff_abi` keeps the two equal modulo 4096, and any other use is refused.

**What carries over** from `tv`: terms and rules, every step file, the image's constants, case splits, the write log and its reads (`tv_log`). **New**: the simulation theorem,
the memory relation, the MIR side over bytes, permission facts, the comparison of both write logs at a cut.

| Stage | Files (`crates/x86/src`) | State |
|---|---|---|
| E0 the start: from every entry `_start` makes the MIR body begins, with a place for each global and local (4096 bytes to choose from, so also the machine's address modulo 4096); `check_begin` runs on the dump. The constants of the MIR are in the file: `check_known` takes a table of where, compares each byte and each pointer inside one, and gives `eff_abi::Known` | `ef_begin.rs` (`theorem_begin`), `ef_known.rs` (`thm_first_rel`) | proved: `ef_frame::rel` holds between the first two memories, and any relation of the pieces that has the pair at the entry (`taken_up`: from each of its pairs `ef_go::goal`) gives `stepped`. `tests/image.rs` finds the table by search: 259 of the 388 constants are in the file, the others are not (panic texts, values the code has as immediates). A global that the MIR writes to is refused; the shipped dump has none |
| E1 the simulation theorem: local steps give `main_refines` | `ef_run.rs`, `ef_sim.rs` (`theorem_main`) | proved |
| E2 the relation on memory; load, store, new object, death of an object keep it | `eff_abi.rs`, `ef_mem.rs`, `ef_wrote.rs` | proved: `thm_load`, `thm_store`, `thm_local`, `thm_see`, `thm_private`, `thm_frame`, `thm_kill_all`; E3 to E6 are to call them |
| E3 the MIR side: bytes as terms; places, operands, rvalues, statements | `ef_val.rs`, `ef_state.rs`, `ef_place.rs`, `ef_rv.rs`, .. | x86-tvtypes; values are proved (`bytes.md`) |
| E4 terminators: calls unfolded in place, returns, intrinsics, drops | `ef_frame.rs`, `ef_term.rs`, `ef_callee.rs` | proved on memory (`thm_call`, `thm_ret`, `thm_live`, `thm_dead`; `thm_laid`: all else keeps the layout, which the start has, `ef_begin::thm_first_laid`) and on terms: after a call, a return, `StorageLive`, `StorageDead` or a jump the symbolic state is that of MIR's configuration (`thm_called`, `thm_popped`, `thm_alive`, `thm_dead_st`, `thm_jumped`), and values and places mean what they did (`kept`). The callee of a named function with its untupled arguments (`target`), the glue a drop calls (`drop_to`), the sizes of the locals (`sizes`). `Goto`, `SwitchInt` and `Assert` are ways with the facts that lead there (`ef_branch.rs`: `thm_switch`, `thm_assert`). Open: the copy of each argument at its parameter's type and the write of the result (E3: `ef_norm.rs`, `set`); calls through a vtable or a function pointer; `spread_arg`; intrinsics |
| E5 permission facts in the machine's steps, and frame bytes that others may reach | `tv_mem.rs`, `tv_step_rg.rs`, `tv_step_wr.rs`, `tv_words.rs` | proved for permissions of constant length; `tests/tv_can.rs`. Refused: a load after a write that may meet it, and a length that is a term |
| E6 a piece from cut to cut, both logs compared, calls and returns between machine frames | `ef_go.rs`, `ef_seg.rs`, .. | x86-tvcall. `ef_go.rs` is proved: `goal`, what is left to show from a pair, and its rules from the end of a piece backwards (machine steps, a step of MIR, undefined, a panic, the related pair; `lemma_closed` gives `theorem_main` its premise). `ef_seg.rs`, the same on terms (§2.3), is proved. `ef_act.rs`, `ef_cut.rs`: the relation at a cut with the activations that wait (§2.4), what a piece leaves of them, and arrival, are proved. `ef_call.rs`: a call puts the caller into the chain (`thm_enter`). `ef_ret.rs`, `ef_back.rs`: a return takes it out (`thm_back`, `thm_seg_ret`). The checks of all of these are proved (§2.4). The walk: §2.4a |
| E7 leaves: the allocator, `sys6`, exit (§2.5) | `ef_leaf.rs`, `ef_sys.rs`, `ef_out.rs`, `rt_mid.rs`, `rt_re.rs`, `rt_al.rs`, `ef_re.rs`, `ef_al.rs`, `ef_piece.rs`, `ef_piece_heap.rs`, `ef_piece_sys.rs`; on terms: `ef_left.rs`, `ef_older.rs`, `ef_put.rs`, `ef_toleaf.rs`, `ef_leafcall.rs`, `ef_one.rs`, `ef_stand.rs`, `ef_leaves.rs`, `ef_leaves_sys.rs`, `ef_ending.rs`, `ef_args.rs`, `ef_routine.rs`; the checks: `ef_left_x.rs`, `ef_dest_x.rs`, `ef_routine_x.rs`, `ef_seg_leaf.rs` | x86-tvdiv. Proved, each from the call to the return with MIR's step: `__rust_alloc`, `__rust_alloc_zeroed`, `__rust_dealloc`, `__rust_realloc`, every system call that returns, `mmap`, and `exit`, which ends both runs. The walk applies them |
| E8 after a panic: `check_dies` runs the panic code of the image on known, `rsp`-relative and unknown words, both sides of a branch it cannot decide; what it passes is `panics`: a piece that leads to such an entry shows `dies`. `rust_begin_unwind` first, whose pass ends the runs of the others | `ef_die_fx.rs`, `ef_die.rs` | proved; passes on the shipped file from 12 entries (`tests/image.rs`) |

### 2.2 The inside of a piece

**One environment is enough** (`ctmir/src/sem_eff_blank.rs`). `piece` and `ending` ask for one result under every environment that follows the choices `ch1`.
A walk looks at the step under `spot(ch1, f)`, which puts the objects of `ch1` where they lie, has no room for a later one and no answer that the kernel may
give. `thm_blank`: a step that is not `Er::Env` there and makes no exchange is the same step under every environment that agrees on those objects. `f` gives the numbers of a pointer's
bytes (`EEnv::num`): `ends` asks for one end under every `f` that agrees with those settled in `Ch::nu`, so a read that takes such a number must have its key there. So a rule may
compute with `step` and needs no statement about all environments.

### 2.3 A piece on terms

`ef_seg::seg(g, ns, facts, m, st, go)`: every pair that the machine's symbolic state `m` and MIR's `st` describe under one valuation where `facts` hold has `ef_go::goal`. The
rules, all proved: a step of the machine (`thm_seg_mach`, on `tv_glue::steps`), a step of MIR (`thm_seg_mir`), a case split, facts that contradict each other, arrival.

**What stages E3 and E4 give it**: `mir_goes(w, n0, f0, st, n1, ws, die)`. From every configuration that `st` describes where the facts `f0` hold, one step of
`sem_eff_run::step`, a whole basic block, under `ef_go::spot` for some choices `ch1` of the new objects' addresses, is undefined, or leads to one of the ways `ws` (new facts, new state), or, if `die`, panics.
`ws[j].facts` are all the facts that hold then, not the new ones alone. A load of a seen object may add `Node::Can`: `reach` says that `Rho::may` has the bytes of every seen object.
`calm` is what the piece owes the activations below it: no object of the cut moves or comes back to life, and their private ones (`Bk::rest`) are as they were. `kept`: no write to a
seen object meets the allocator's own bytes. A step keeps both, because no pointer that the code can have names a private object of another activation (`eff_abi::ptr_rep`).

**A panic** needs `dead_end`: the machine walks on to the entry of the panic code (`ef_die::panics`) before MIR's side takes the step that panics.

### 2.4 The relation at a cut

A pair at a cut is a chain of activations (`ef_act.rs`): the one that runs, at a cut described by a node over its own variables (`ef_cut::Stop`), and those below, each waiting at
a call of its code (`Site`, `Act`). No function gets a claim of its own, so functions that do not return need no measure. Recursion needs a bound: the frames have to fit on the stack (`LEVELS`).

- **The machine's frames lie one after the other**: from `rsp` at the call up to the caller's return address (`zone`). An activation of the machine is one or more of MIR, those that LLVM
  inlined; the first of them is marked `SFr::out`, for where its result goes and what runs next is known to the caller alone (`act_dest`).
- **What is known of one that waits is said by terms without memory** (`ef_cut::plain`): slots, private objects and registers that a callee preserves are variables of the site. So nothing
  in it goes stale, and `act_mem`, `act_mir`, `act_clear`, `act_dest` say the rest of the present memories.
- **At every cut `s0` is the machine's state there**, with the registers of the entry, and `Rho::may` is made anew: the bytes of the seen objects, of the constants, the area lent for the
  result, the holes of the function's own frame (`may_is`). So it says exactly what a piece may write, which is why the frames below survive it.
- **The area lent for the result** is part of the caller's frame. The callee may write there what no MIR object has yet, so the two memories may differ there at a cut (`logs`), unless the
  function has objects there that others see (`Fun::sees`).

Proved: `thm_chain`, a piece leaves all that wait as they were; `thm_arrive`, a node that `joins` the cut is at it, with the hypothesis `begun` for the next piece. `begun` is the
`hy` that `ef_seg::seg` carries. `thm_enter` (`ef_call.rs`): at the entry of a callee the caller's activation is one that waits. `ef_seg::told` says of every number the run was told
(`Ch::nu`) that the memory it was told in is `before` the present one, so no later step can ask for it again.

**A waiting activation keeps for its return** (all opaque, opened by the lemmas of their own file): `stands`, its frame lies on the part `We` gives to the stack; `rooted`, the first
function never returns, so whoever returns has a caller; `Act::from`, the objects made since its piece began; `Act::given`, the bytes lent by those below it, where it sees only its own objects.

**A return** (`ef_ret.rs`, `ef_back.rs`). `gives` is what the check of a node before RET says: every callee-saved register is as at the entry, `rsp` is one word up, the log is MIR's but for the
area lent, and the result's bytes `cs` are where `Fun::res` says (a register, or an offset of the area), piece by piece. The caller's cut after the call (`Rets`) is checked once per site,
over fresh variables for the registers that a callee may change and for the parts of the result: `takes`. A part has bounds as well (`Rp::lo`, `hi`): each return of the callee is asked for them
(`ef_ret::part_held`), and the caller's site gets them as facts (`ef_after::told`), for LLVM goes by them and leaves out the caller's test (`join_b` never gives `None`). MIR makes the whole return in one step, so it comes last:

- `mir_rets(w, n0, f0, st, n1, y, cs, rt)`, owed by the step rules for the block that ends in `Return`: under some choices the step is undefined, or it is `ret_to`, MIR's return from the
  state `y` (after the block's statements, the activation still there) with the result `cs`. `lemma_ret_to` says that `ret_to` is what `sem_eff_run::ret` does.
- `mir_sets(w, ns, facts, st0, d, cs, st1)`, owed by the rule for a write: the bytes `cs` written to the place `d` lead from `st0` to `st1`, or the write is undefined.
- `thm_seg_ret`: with both, for every site that calls the function, `seg` holds before RET.

### 2.4a The walk

**The table** (`ef_led::Tb`) has the functions (`Fun`), the calls in them (`Site`), the cuts (`Stop`), the calls of routines (`Lc`), and for each call the state after its return. `inv_of` is the relation of the
simulation: the pair is at one of the cuts or right after one of the returns. `ef_led::led` says of a node, a pair of symbolic states, that from every pair it describes, in every run of the program on the image, both sides
come to a pair of `inv_of` or to a common end. Its rules are `thm_led_*`, one for each check; `theorem_led` puts them together.

**The walk** (`ef_walk::walk`) goes once from each cut and each return. The machine goes first; at an address where a cut, a call or a routine may take the node it waits, and MIR takes blocks until a check accepts the pair. Where
the machine lacks a fact, MIR goes ahead for it (`ef_ahead`). A way on which the facts contradict one another ends there (`none_x`, by the intervals of `ef_iv::refute`). What the walk accepts is `led`; it may refuse anything.
`ef_table` checks the table itself.

| For | Check |
|---|---|
| a block of MIR | `ef_block::block_x`, over `ef_reads`; refused: `CopyNonOverlapping` (its own rule, §2.6 and §3), `SetDiscriminant`, `CopyForDeref` |
| arrival at a cut | `ef_arrive::joins_x` |
| a call, and the state after it | `ef_enter::calls_x`, `ef_after::after` |
| the return | `ef_exit::gives_x`, with `ef_block::ret_block_x` |
| a routine of the runtime | `ef_seg_leaf::leaf_x` (§2.5) |
| a panic | `ef_die::panics` |

**What a read says of the number read** (`ef_range`). A typed copy of a value that its type does not have is undefined, and LLVM relies on it (`!range`). So a read of a pattern type, a `bool`, an enum that is all tag, or a
struct around one, gives the facts `t < hi + 1` and `t >= lo`. `core::ptr::Alignment` is an enum of the 64 powers of two: its read also gives `t & (t - 1) = 0`, which `ef_pow::pow_x` looks for where `finish_grow` calls
the allocator. `ef_iv::refute` knows that a product whose high half is 0 is exact: two factors that are not 0 do not give 0.
A reference to a slice or a `str` spans at most `isize::MAX` bytes (`sem_eff_ty::norm_ptr`), so its read also gives `len < isize::MAX / size + 1` (`ef_long`); LLVM drops the overflow check of `len + 1` for it. A raw pointer says
nothing of its length.
A read of a `NonNull`, and of a struct around one such as a `Box`, says that the pointer is not 0 (`null_x`), so that the branch for `None` which LLVM drops is dead on MIR's side too. No more is said of a pointer,
since the machine's address is another than MIR's.
A move of a whole struct says the same of the numbers within it (`ef_inner`), for the copy goes field by field. The walk takes only the numbers that leave out most values of their size, for there
an enum around the struct keeps its variant: without them the walk follows variants that no value has. Not covered: what lies within one variant of an enum, and arguments at a function's entry.

**What is proposed and not trusted**: the cuts (`tests/walks`, `tests/walk.rs`), and at each arrival what the cut's variables are (`ef_match`). The checks decide.

**What a cut may say of memory**, beyond permissions: at a place that may be read there is this value (`Rd::w`), as long as the bytes are none of the allocator's, or for so many first bytes plainly (`Rd::h`, the place is
*held*: alive, in a block the allocator has given out). A call keeps the first where the callee is `still` (`ef_olds`), the second where it `keeps`, that is gives no block back. A new block is apart from all that is held
(`ef_apart`).

**Holes, and the frame's own bytes.** Locals that others may reach lie in *holes* of the frame (`Fun::hs`): there the two logs say what is in memory, elsewhere in the frame the slots do.

| What LLVM does | What the walk does | Module |
|---|---|---|
| reads stack bytes that nobody has written: padding, the unused bytes of an enum | a slot for them that holds a load of the memory at the piece's beginning (`Fun::raws` names the bytes) | `ef_raw` |
| copies padding along with a struct | MIR's log takes, for bytes of no value, what the machine writes there. The machine's writes to come are only hints (`SSt::hint`), found by running it ahead over permissions that nobody has checked | `ef_store::log_un`, `ef_peek` |
| stores a value where a local will lie before MIR has the local, with a call in between | MIR's log takes the write too: no object that others may reach has those bytes | `ef_early` |
| goes through a table of tables by `(i >> 2) * 0x21 + i * 0x18` where MIR has `(i >> 2) * 0x81 + (i & 3) * 0x18` | in a sum, `(i >> j) * 2^j + (i & (2^j - 1))` is `i`; a place at a bounded, variable distance from a base is apart from another area, and may be read, by that bound | `tv_whole`, `tv_gap::off_of`, `ef_apart::far_by`, `ef_cans::within_can` |
| compares signed, by SF and OF, what a check before has bounded | the bound that a fact `x + c < m` gives, and for a multiple of 8 the next smaller multiple | `tv_signed` |
| has compared a byte of the table, which MIR compares again under its own way of writing the place | the old comparison is told the new answer, and a way on which they differ ends | `ef_twice` |
| and MIR writes it only after the call | the site of the call lists the bytes (`Site::bare`): no object that others may see is there at the call (`ef_sight::pubs_off`), and none can come there while the caller waits, so nothing above writes them (`ef_act::lemma_bare_same`); after the return the machine's log has them | `ef_bared` |
| keeps values in the frame over a call that gives blocks back, or in registers what it has written to the frame and to a new block | what is in a hole is held, and may be read: the frame is no block, and a block that is made next lies elsewhere | `ef_outright` |
| reads a field after a store through an index | the two places are apart if the facts bound their distance | `tv_gap` |
| has a callee write through a pointer while the callee's own frame is in use | what the caller hands over with a permission is off the callee's frame and return address, as facts at the callee's beginning. Where the function calls itself, what it needs of the stack is not all there is: MIR is not past its last level (`sunk` ends the piece), so one level more is there | `ef_beneath`, `ef_led::lemma_led_deep` |
| passes a pointer to a by-value argument that the callee sees as any other object | a place that the facts put off the frame may be where such an object lies | `ef_sight::clear` |
| writes a word over bytes that MIR may write one after the other | write permissions side by side are one, if one read permission covers them (which rules out that they wrap) | `tv_step_rg::parts_w` |
| reads a local of MIR that has been moved from, or whose callee is done with it | a local's place that is known to be alive stays so (`LK::Pub`'s flag), until MIR ends its life | `ef_ahead::alive_x`, `ef_frame::once` |
| compares an address in the image with one that is not relative to it | the file's base is 0, a fact added at a return if the check fails without it | `ef_walk::based_x` |
| reads the frame after a store to the area lent for the result | the area lies above the frame, as two facts from the function's entry on | `ef_table::off_frame` |

**A way that no run takes.** The machine may take a branch before MIR has told what decides it. So where the walk would be refused it asks of every fact whether the others refute it (`ef_walk::void_x`): by what they decide of the comparison,
or because no value is left between the bounds they give (`tv_few`).

**One form for one value.** The two sides come to a value by different ways, and a fact is found by its term. The rules that this took:

| Rule | Module |
|---|---|
| MIR copies a string out of its constant, and LLVM has the bytes as numbers in the code: a load of a word of the image that no run changes is that number, as a fact | `ef_told_rom` |
| a jump through a table is followed for each value of the shifted byte that is the index, not for each value of the byte | `tv_case::atom` |
| two parts of one word, or two loads side by side, one above the other in a sum, are one of twice the size, at a place that is a multiple of it | `tv_rule_pair::pairs` |
| of a sum shifted down, what lies wholly above the shift is left | `tv_rule_msk::above` |
| that two parts of loads are equal is told of the narrower loads too | `ef_same::eq_fact` |
| the bytes of a word put together from bytes, by sums or by OR, are those bytes | `tv_dig`, `tv_simp::strip` |
| two loads side by side, the upper one shifted above the lower, are one load of both: a move of 16 bytes that begins inside of a word gives two pieces of a word | `tv_term::join_bytes` |
| the first bytes of a word that a fact knows are the low bytes of what it is; the ones after them `part` gives | `tv_was::first` |
| one bit of a word has many forms (`y & 2^k`, `(y >> k) & 1`, the top bit of its low bytes, and those compared with a constant); a fact about one decides the others | `tv_rule_bit::told` |
| the larger of two words, made by a CMOV, is the one that a fact says is not below the other | `tv_chosen::chosen` |
| `x - y < x` where a fact makes `y` at least 1; `h + (x - g) <= v + k` where `h <= g <= x <= v + k`, or one more where `h < g` | `tv_ord::{some, le_onward}` |
| two addresses whose difference no single sum shows are compared as linear forms | `tv_ret::x_off` with `far` |
| `((y & 2^k) == 0) == 0` is `(y >> k) & 1`; a mask of a load is a mask of the narrower load | `tv_rule_bit` |
| an OR is below the bound of its parts with all lower bits set; a shift of a range that has one value has it; a range of one value is that value | `tv_term::range`, `known` |
| two sums are equal if their difference is 0 as a linear form | `tv_lin::lin_eq` |
| a write is not at a place if a fact says that the two are further apart than its size | `ef_far`, `ef_swap` |
| a fact about bytes shifted out of a wider load is told of the load of those bytes too | `ef_same::parted` |
| a comparison that leaves its side one value pins it: the case is walked with that value, and with its low bytes | `ef_same::pinned`, `lows` |
| a permission is told once more at the address as the other facts have it (`p + 8 * n` where `n` is 1) | `ef_same::there` |
| a mask by `2^k - 1` goes through an OR and a difference; a shift compared with a constant is the number compared; `!u < y` is the carry of `u + y` | `tv_rule_lin` |
| `(p + w) - p` is `w`, and `((p + w) + c) - p` is `w + c` | `tv_rule_lin::{r_undo, undo_past}` |
| what may be read or written ends where the addresses do: `x` is at most `2^64 - n` where `n` bytes at `x` may be; what is above something is not 0 | `tv_term::range0` |
| `u <= v + w` where `u <= v` and the sum does not wrap; `u < c` through `u <= w` and the bounds of `w` | `tv_ord::{le_part, le_top}` |
| two are equal if a fact says that their parts are as far apart as the constants in them (`n` is `k + 1` where `n - k` is 1) | `ef_same::level` |
| the same for an order: `u <= v` through a fact `p <= v` where an equation gives `u - p`, or through `p <= v + e` where `v + e` does not wrap: a place in an array one longer than what is copied to its end | `tv_lin::off`, `tv_ord::le_apart` |
| MIR's `p.add(n)` that is defined goes up: the sum of a pointer and a count of elements is not below the pointer | `ef_off::up`, `ef_rval::shown_off` |
| the logs of the two sides may end with the same writes: where they are not the same as they stand, they are compared without those | `ef_logs::logs_same` |
| two `&mut` may be of one place, for all that the machine knows (`-Zmutable-noalias=no`), and the logs differ in their pieces or in what comes after | a place is read from both without the writes that are elsewhere, and then without those that both end with | `ef_logs::agree_far` |
| a case is none if the new fact, put into an older one until nothing changes, denies it: the machine found a reduced index past the end before MIR told on which side of the length it was | `tv_case::{settle, retold, never}` |
| the facts are put to each other, each to all the rest, where the walk would be refused, at the end of a run too | `ef_void`, `ef_end` |
| which facts are put to the others | those on a variable of one of the last 64: the facts of a cut go together, and what is at odds with them has been told since | `ef_void::near` |
| of `u * c - w * c = k * c`, where `w <= u` and `u * c` does not wrap, `u - w = k`; of `!=` always | `ef_scale` |
| `(b + i * k + d) - l * k` is `b + (i - l) * k + d`: LLVM takes the length of a ring off the address of an element, MIR off its index | `tv_rule_lin::r_at` |
| an equation of the facts makes the two sides of an order one | `tv_ord::le_level` |
| two sides of an `==` differ where other two terms, which the facts hold apart, differ by a multiple of what they do: a counter in bytes has not come to its end while the one of elements has not. And of `m * y == c`, `y == c / m` where the product does not wrap | `tv_stride::{apart_by, factor_x}` |
| a narrow load from inside a word whose content has a name is those bits of the name: LLVM reads a pair of `u32` as one word and MIR one after the other | `ef_halve` |
| the bytes of a word are alive if parts that make it up are: MIR reads eight fields one by one, a cut names the words they are in | `ef_parts` |
| bytes that MIR reads one by one are a word that may be read: nothing that may be read is in the last word of the addresses (`eff_abi::full`), so places side by side do not wrap | `ef_joined` |
| a copy into a hole of the frame that a callee's result lies in, through a pointer out of that result | nothing said that the object is off the hole. The facts that MIR's next block shows (`ef_ahead`) hold for every `Rho::lv` that has the bytes of all objects, so also for the one without the bytes written to the hole, where no object is (`ef_sight::lemma_off_all`); what is alive there is off them. MIR goes first where the bytes copied are not known (`ef_walk::vague`) | `ef_hole` |
| a load after a store to the area lent for the result, at a place that a pointer found in memory points at | a function that does not see its area has no object there, and nobody else has: `Rho::lv` leaves the area out (`ef_seg::hid`), so what is alive is off it. What such a function tells a callee of memory it tells only of what is alive (`ef_call::sure`), since the callee's `lv` may have the area again, and nothing is said to be alive over an area in one of the caller's holes (`ef_call::clear`) | `ef_lent` |
| 128-bit sums, products and shifts are pairs of words | `ef_u128`, `tv_mir_wide` |
| a slot written in parts and read whole, and the reverse | `tv_slots` |
| `x - (0 - p)` and `x - p * (-1)` are `x + p`, `x + (0 - p)` is `x - p`: LLVM goes round a ring by adding a negative length | `tv_rule_lin::r_plus` |
| `u <= v + k` where the facts say that `v - u`, taken modulo `2^64`, is at least `2^64 - k`: `u` is less than `k` above `v` | `tv_ord::lemma_beyond` |
| some bits of an address (that it is a multiple of 8) are those that a fact gives of the same address written otherwise: `(h + i) - n` and `h + (i - n)` | `ef_same::like_fact` |
| a place may be read, and has in it what the cut says, at an element of the array that a fact names by another index of the same value | `ef_cans::over_can`, `ef_match::named` |
| what is alive is off the area lent, asked once more where a stop takes the node in no other way, and at the return of the function itself | `ef_walk::{off_x, told_x}` |
| padding has no value, so a result is checked at the return without what no field has | `ef_pad` |
| a pointer that MIR follows is aligned, and any part of an aligned word that may be read stands for the word | `ef_level`, `ef_wide` |
| the number of an rvalue is all of its register where the facts bound it below `2^32` | `ef_trim` |
| a block that an allocation returned meets nothing that was held before it, told as two facts about differences of addresses; for a size that is no number, with the least that its range gives | `ef_apart` |
| the low bytes of `sum >> 8`, where the two sums add the same up in another order | `tv_span::one_sum` |
| `saturating_add`, `saturating_sub` are the choice that a `cmov` is | `ef_sat` |
| a choice that the machine has made by `x < y` and compared is settled by MIR's `y < x`, or by either under an `== 0` | `ef_same::settled` |
| `x * m + c - x * m`, and `((x * m) << k) - ..`: a remainder that LLVM makes with a multiplication is `x % k`; `x % k OR c` is their sum where `c` has no bit below what `x % k` can be; a shift under facts is the product or the sum it stands for | `ef_shls::{r_rem, r_digit, shift, sum_of}` |
| `x OR c` is `x + c`, and `(x + c) & m` is `c & m`, where a fact says that `x` has none of these bits: the place of a block that begins at a multiple of its size | `tv_orb` |
| a bit that a branch asked for as `y & (1 << s)` is the same as `(y >> s) & 1`, which the other side may have asked for | `ef_taken` |
| with no comparison left to tell two ways apart by, the lowest bit of a word does: a mask made of it as `b - 1` or as `-b` | `ef_same::open_cmp` |
| a place is off so many bytes from another where the facts put larger places apart: an area in a caller's frame, and an argument that is off all of that frame | `ef_gap::off_x` |
| two terms are one where only one of them has been rewritten by the facts: a part that they bound where it stands for itself, and not inside the register around it (the round constant of AES' key schedule) | `ef_same::crossed` |
| a place in the frame where a dead local was that others could see is lent, or given to another local: LLVM colours the stack so in every lap of a loop | `ef_term::hush`: what is alive at a dead local has no byte, so `ef_sight::beside` asks nothing of it |
| what is told of a load, `load ^ t == 0`, stays with the load first when the facts are written anew for a case: with a fact each way the two are put for each other in turn, and the range of a jump table's index is not found | `tv_case::load_first` |
| two sums of one term with constants are compared: `x + n - 1 < x + n - 2` has the value that the interval of the term gives where neither of them wraps, or both do (the overflow check of a length) | `ef_iv::stepped` |
| `c - x` lies between the differences of the bounds where `x` is no more than `c`: an index beside a counter that goes down | `ef_iv::less_it` |
| the variant of an enum whose tag is in the unused values of a field, `((x + a < n) * (x + b)) == k`, is a question of `x` | `tv_rule_tag` |
| a load whose upper bytes are cut off is a load of fewer bytes; a byte moved up inside a wider load, and a question of some bits of `c - x`, are of the byte and of `x` | `tv_rule_swap` |
| a sum whose parts are cut to 1, 2 or 4 bytes, and which fits, is the sum without the cuts; `b ^ 1` and `1 - b` of a bit are `b == 0`: the borrow of a subtraction byte by byte | `tv_span::uncut` |
| `y - 1 < y` is `y != 0`; `(x + c) & m` is `x & m` where `c` has no bit of `m`, and a number whose last bits are 0 is at most the last such one below its bound: what a loop unrolled twice knows of its counter | `tv_rule_swap::{counted, even}`, `tv_term::evened` |
| SHA-256's majority and choice, in the forms that LLVM and MIR write them, have one form each; `c - x` under a mask of `c`'s bits is `x`'s complement | `tv_rule_pick` |
| a table of the image read at an index that the facts bound is a load there, not a case for each value; an array that one fact lets the run read may be read at an index that stays in it | `tv_step_tab::{sym_tab, in_can}` |
| an array that MIR reads at an index is the row of loads of the file or of the memory that its elements are, and so an element at an index is one load | `ef_tabled`, `ef_lookup` |
| the machine reads at an index before it compares, MIR after, when only one value is left: the index is that value, and the load is what the file has there | `ef_told_rom::at_index` |
| a table is read as one load only where a MIR body that runs there reads an array at an index; the compiler's own table for a `match`, or for its jumps, is taken apart value by value | `ef_tabled::has_rows`, `ef_walk::walk_on` |
| `x + p < x + w` where a fact has `p < w` and neither sum goes round: an array `i + n + 1` long, written at `i + j` for `j < n + 1` | `tv_beside::beside` |
| `x` is between `c + l` and `c + h` where a fact has `x - w` as `c` and others bound `w`: what a loop that is at its end knows of its count | `tv_beside::onward`, `tv_term::range` |
| `w + (u - w)` is `u`, anywhere in two sums | `tv_rule_gone::gone` |
| `y - j` is below `y` where some `v < y` is `y - m` for an `m` not below `j`: a counter near its bound | `tv_beside::behind` |
| two terms are equal where neither is below the other: the machine tests with `jb` and MIR with `<`, one after the other | `tv_lin::says_eq` |
| a load or a store at an address that only the facts simplify: as it stands first, and then as `simp` makes it | `tv_step_rg::by_facts`, `tv_step_wr::wr_by_facts` |
| two pairs compared in one, `(x ^ y) \| (z ^ w) == 0`, where MIR compares one and then the other | `tv_naught::naught` |
| a comparison of a byte with one of MIR's constant, which the machine has as a number in its code: the constant's load is that number | `ef_told_rom::rom_told` |
| what a function returns comes out of a table that LLVM made of a `match`: where the facts leave only entries of one number, the load is that number | `ef_told_row::row_told` |
| a node that no machine state has: a choice by a condition of which each side says so, or an `\|` that is 1 and has neither side | `ef_void_by::void_by` |
| the bytes of `8 * len`, which MIR shifts down, are bytes of `len`, which the machine takes from there; a narrow half shifted down is the word | `tv_rule_shl::shl` |
| `t = x + y`: `t < x` and `t < y` are one question | `tv_over::over` |
| two terms that are made of one byte are the same if they are for each of its 256 values | `ef_byte::by_byte` |
| the last one, two or three bits of a word are told by those that a fact gives of one some steps away: in the middle of a round of the machine's that is two of MIR's the counter is odd, and one more is even | `ef_cong::steps`, `ef_same::like_fact` |
| two terms are the same if each of their 64 bits is the same XOR of bits of the names they are made of (carries followed), where a load is one name with another whose place is the same number in this way, and what both have as summands is left out | `ef_bits::by_bits` |
| `a ^ b` is below the power of two that `a` and `b` are below | `tv_term::top` |
| an address of the frame that has the number in the base register and the frame in the index register | `tv_step_rg::turned` |
| what the machine is to write next, a `memcpy` of a constant length included, which MIR takes for bytes of no value, has its places as the facts have them | `ef_peek::{placed, ahead}` |
| the same where LLVM swaps two structs in a loop (`Option::take`): MIR's `None` has no payload, the machine leaves there what was in its frame | the look ahead takes a branch whose side is known, so it goes through the loop | `ef_peek::ahead` |
| writes into a hole of its frame, past what MIR's next block reads | the read is off the hole where no local lies (`ef_hole`). What the machine is about to write counts as well as what it has written, and running it ahead goes past loads whose permission is not known yet, since it is a hint only | `ef_walk::mir_on`, `ef_peek` |
| an object that nothing has been written to and nothing points to stays MIR's own wherever the two sides are compared, until a block cannot go on without its address: its place may be lent to a call for its result | `ef_see::blank` |
| the borrow that goes on from one word to the next, by `add`, `setb`, `sub`, `sbb` or as MIR writes it, where the facts say that the one that came is a bit | `tv_rule_brw::goes_on` |
| a number put together from its bytes that MIR branches on: as a sum too | `ef_same::restate` |
| an index that the facts fix is that number | `ef_path::settled` |
| two numbers of one width are equal if the sums they are cut from are, whatever is cut, added and multiplied inside in which order | `tv_span::one_sum` |
| the file is loaded at 0, so an address of the image is a number: asked at returns, calls and calls of routines | `ef_walk::{based_x, enter_x, leaf_on, out_x}` |
| a cut may say of an object how many bytes it has and no more, in whatever pieces it arrives | `ef_cut::unsaid` |
| `mem::swap`, `mem::replace`, `mem::take` (`typed_swap_nonoverlapping`) are two typed reads and two typed writes | `ef_swap` |
| the machine comes to a place in a ring by a sum that is written otherwise than MIR's; its load is made at the term that the permission and the facts about the bytes have | `tv_named::named` |
| a variable of a cut that is a place in a ring, chosen by a mask that the facts decide, is proposed as the place itself, under the name that the permission has | `ef_match::chosen` |
| a comparison that the machine has made of a selection, where an earlier fact tells the side, is written once more without the selection; that of the low bytes of a difference is written once more with the order of its sides | `ef_sided::sided` |
| the low bytes of `x + c`, `x - y` or `x - y - 1` in a comparison are the sum itself where the facts keep it within them: the machine counts down in 4 bytes what is left of a count, MIR counts up to it | `tv_fit::fit` |
| a saturating sum: the choice of all ones by a mask is an `\|` with the mask; `x \| !0` is `!0`; `x - !u` is `x + u + 1` | `tv_rule_ones`, `tv_rule_lin::r_less_compl` |

**How the producer joins two ways that meet.** It runs in rounds: walk, take the nodes where the walk stopped, make cuts of them, join those of one place. Three rules decide how much survives:

**What a cut of a loop over arrays needs** (`sha256::compress`). Where the machine is out of every loop and MIR's block is in one, MIR's state at the loop's head is taken; of states at one block, the one that names the most of
what the registers hold. An array that both have twice in the frame is found by the names of its elements, too, and each copy that is read at an index becomes a hole. A word that one side names whole and the other by its halves is
named by its halves in the join.

- MIR's dead locals are forgotten first (`tests/walks/live.rs`): what differs between two ways is often a local that nobody reads again.
- A byte that is a choice between two that have names is written as that choice (`J::larger` in `tests/walks/join.rs`). The balancing of the AVL tree needed it: a height is `max(l, r) + 1`, the two ways know which is larger,
  and what they have in common does not.
- A flag, and a sum with a byte that MIR has still to load, are written over the values they come from (`Tr::asks`, `Tr::sum` in `tests/walks/mod.rs`), for the other side computes them later.
- A sum of three parts or more that is the sum of two terms with names is written as that sum (`Tr::both`).
- MIR waits at a call that the machine is yet to make, and a state in which MIR has left a loop is no cut at that loop's head (`pin` in `tests/walk.rs`).
- A byte that is a number on both sides, and one more than that of a pair that has a name, is written as that one and 1 (`J::next`): the height of a subtree and that of the higher one below it.
- An argument that is the same place of the image at every call is that in the entry (`args::In::At`), as a constant is: LLVM writes it into the callee.
- A register that holds the larger of two, where MIR has gone one of two ways, gets the name of what MIR has (`Tr::same`): both ways are in one cut then, and the cut knows that the two sides agree.
- An entry says between which bounds an argument is at every call (`args::Fits::hi`): LLVM carries the range into an internal function, and drops what it rules out (`grow_one` for elements of no size).
- A loop's counter that ends at an argument is written as that argument, and MIR's running length as the machine's sum less 1 (`Tr::level`, the first rules of `J::term`): `Vec::extend_with` counts `len + 1` in each lap in MIR, and the machine
  makes `len + n - 1` of it after the last.
- What the machine has left of a count, in a register of 4 bytes, is written as the low bytes of the count in memory less MIR's counter (`Tr::rest`, `J::left`), and the cut says that the counter is below the count
  where both sides show it: without that MIR's next test goes both ways.
- A register made of a selection (`p + (h - (n ^ (n & -(h < n)))) * k`) is written at a cut as the term of MIR's that the facts make it equal to (`inside` in `Tr::new`), and `h + i` in a register beside `h` names the ring's base (`ring_base`).
- A pair of constants, 0 and 1, counts laps only where no index has gone on by as much itself: a flag that has become 1 is no count (`itself` in `tests/walks/join.rs`).
- Where the machine writes before a block of MIR reads what the write may have changed, the cut goes before the write (`before` in `tests/walk.rs`): both logs are empty there.
- A count is no more than the address that goes up beside it, if both ways know so (the end of `J::facts`): this is what shows that MIR's overflow check of the count passes. LLVM dropped it because the count is at most a capacity.
- Where three joins in a row each lose one value of a row of like places (an array that a loop fills, seen one element later each time), the whole row is dropped at once (`whole_row` in `tests/walk.rs`).
- A function whose entry has changed begins its rounds anew, a dozen times at most (`again_of`).
- An index into a ring is `x`, or `x - c` where it is not below the length `c`: where MIR has gone one of the two ways and the machine selects, the pair is the machine's selection (`J::wrapped`). The length must have a name on both sides.
- Of what is read across words that have names, the word across has a name too, and the cut says of each byte that two of them share that it is the same (`across`, `Tr::astride`): a value of an enum goes by its tag and by the 31 bytes after it in the machine, and
- A pair of the arrival that is another pair less a variable of the entry (`off = max - len`) is written so, with the fact that the subtraction does not wrap (`J::short`).
  by four words in MIR.
- A sum of three words or more, some of them taken away, is paired word by word with that of the other side (`J::summed`): what is left of a packet is its length less all that has been read (`parse_ack`).
- A register that the callee keeps holds a number of MIR's, or a word that MIR has whole, if the facts tell so though the terms differ (`alike` in `tests/walks/mod.rs`): `0x24 - (ok ^ 1)` where `ok` is known. Else the join would name
  one counter twice. The trials for that respect what the facts say of a value's low byte alone, as of a truth value that came back in a wider register.
- Where MIR was past a call of the lap when the machine left for the head of its loop, MIR's arrival at the beginning of its own is the end of the lap, and the cut is there; where it had only gone in, the node before it is taken (`straight` in `tests/walk.rs`).
- An entry that has been told a place of the frame says more than when its callers were walked, so they are walked again; and at the end all is walked once more against the table as it is then. A function counts only after that.
- MIR's count may be a term over the machine's, `1 - x` where the machine counts down; that it is not past its bound and not 0 is asked of it as of a name (`counts` in `J::facts`). A name that is `c - x` is known as `x * -1 + c` as well, as MIR writes it.
- A counter that is known by its next value, `x - 1`, is named first, and so is a variable that two terms are multiples of: an address that many elements on is then told by it (`cut_of`, `Tr::term`).
- What the machine counts down is the bound less MIR's counter, and that it is not 0 is told as `i < n` (the end of `J::facts`). A length in memory times a constant is written so (`Tr::term`), for the machine keeps an array's size in bytes.
- A pair that is told by another that is told by it gets a name of its own (`J::term`).
- Where one stop of the machine may stand for two loops of MIR the later one is tried first, and when the function is lost by that it is begun anew with the first (`Early` in `tests/walk.rs`): MIR may be past the first loop by a guess.
- A register that nothing reads any more at the place of a cut (`tests/walks/regs.rs`) has a name of its own there, so what two ways left in it keeps no two nodes apart.
- A register with an address that MIR has too gets MIR's spelling of it (`pin` in `tests/walk.rs`); an index one round on is written over the index and the length (`Tr::term`).
- Two capacities of which one is 0 and the other stands for no vector at all are joined with the fact that the machine asks for, that the word is not above 0 as a signed number.
- An argument that both ways know not to be 0, and the low bytes of one whose upper bytes one way has cleared, are facts of the join.
- A counter's bound is one of the numbers that the function's code compares with (`ASKED` in `tests/walks/join.rs`), and so is what it is not below: the first rounds tell only how far they went.
- A register that is by the facts what MIR has (`low4(n - (found ^ 1))` where `found` is 1) is MIR's term at a cut, and what was asked of it is asked of that (`pin`).
- A pair that is the sum of two that there are and a constant is written so (`added` in `tests/walks/join.rs`), a multiple of a counter over the counter (`strided`), and an order that both sides know over the names of the join, also where a range only
  touches its bound (`x < top`). A fact about the low byte of a pair is said of its name.
- Where MIR has gone into a loop without a stop, because the first test needs no answer, its state at the loop's head is a lap ahead of the machine: the cut is made of the first state inside (`inside` in `tests/walk.rs`).
- Of the loops of MIR that a stop may stand for, that one is taken which is in as many loops as the machine's (`nested`), where a function is walked by itself.
- A word of which the machine holds two parts or more, each read by itself, is named whole, and the parts are written over it, in a cut (`words_of`) and in a join (the beginning of `J::ms`). LLVM compares two arrays with a word in one branch
  and with bytes in the next: only over one name do the two say the same.
- Before an allocation a cut says of each place how much of it is known to be alive, also where nothing is known of what is there (`lives` in `tests/walks/mod.rs`): the new block is then apart from it.
- Where MIR passes a loop's head more than once in a lap of the machine, as in an unrolled loop, the state is taken in which MIR has written most of what the machine has (`made` in `tests/walk.rs`).
- A register is MIR's term also where only the simplified forms of the two agree, or where `ef_same` holds them equal (`make` in `tests/walk.rs`). A bound is asked of the simplified form too (`small`).
- An array of the frame that the machine goes through by a register is memory on both sides (`arrays`, `indexed`): a slot has a fixed place. A local that is there from the entry on is told its place in the entry's cut, and of the states at
  a loop's head one with the array in its place is taken first. If the array is the result, the machine gets a stop behind its loops (`exits`): the copy then reads what is in memory, whatever the last lap wrote.
- A mask and its complement are written over one name (the `Xor` rule of `Tr::term` and `J::told_by`).
- A difference whose base is only in memory keeps its form (`far` in `Tr::term`).
- Where six jumps or more go to one place, as the exits of an unrolled comparison do (`CROWD` in `tests/walk.rs`), the place gets a cut. MIR waits there where it has guessed nothing yet (`sure` in `pin`), before the head of
  the loop that the machine goes on with: between two cuts both sides must move.
- Where such a place has no node of MIR in as many loops as the machine is in, the walk gets more nodes before a cut is made of what there is; at most twice as many in one round.
- A relation between a register and memory is told only when both have a name, so it comes last (`small` in `tests/walks/mod.rs`).
- A pair that is a difference of two words is written as that (`left` in `tests/walks/join.rs`) before a choice is tried. A choice is written by a test that both sides have decided, each its own way, before one that only one of them has; then by an order with a number that the code compares with; then by the latest (`chosen`). `sha256_cat` pads one block or two by `r < 0x38`, and other tests happen to tell two callers apart as well.
- An array of MIR's gets the place in the frame where the machine has at least half of the bytes that MIR knows, no byte under another name, and never one where a register of the caller's is kept (`arrays`, `kept` in `tests/walks/mod.rs`).
- Where MIR has copied a local that others see into one of its own, word by word, the cut says of the first's place what is in it, by the second's words (`doubled`): the machine never made the copy, and reads the first at an index.
- Two ways have one cut only if the same locals of MIR's have places in both (`alike` in `tests/walk.rs`): one that was never written on a way has none there.
- After a block is given back the cut says nothing of what was in it (`after_leaf`): before, it knew that its caller's area is elsewhere because the block was alive.
- A cut may be made at an earlier node of the same way than the one that asked for it, but at none that knows more (`sooner`).
- Of two loops one after the other in a third, MIR is at the one where it has made what the machine has (`LOOPS` in `tests/walk.rs`): the compiler may have unrolled the first whole.
- Before the rules are asked for a proof that two terms are the same, both are worked out in a few states that the facts allow (`tests/walks/trial.rs`). A difference ends it. This saves time only: the walk never sees it.
- The bounds that a cut tries for a counter are those that a branch back is made by, and those that the counter itself is compared with; a number that a lap has gone past is not followed by the next (`BOUNDS`, `with` in `tests/walks/join.rs`).
- What a function always gives is learnt from its returns once all of the table has been walked (`gave`, `GIVES` under `SHOW`), and its callers that were lost before are walked again.
- A cut has its variables first and its sums in the order of the rules (`ranked` in `tests/walks/slim.rs`). The order goes by places in the arena, and terms put together from two others came in any order: one address was two terms.
- MIR may be at another call of a routine than the machine by a guess. A node whose routine is handed something else asks for a cut before it is one of the lost (`astray`).
- The producer asks whether a callee's entry fits a call with what the check of the call knows, the facts of `ef_beneath` too (`fits` in `tests/walks/args.rs`).
- An argument that nothing in the function reads is dropped by LLVM, and those after it move up. The producer guesses the entry from what MIR reads of its arguments and which registers the machine reads before it writes them (`args::closed`, `CLOSED` under `SHOW`). A fact on an argument moves with it.
- A loop of the machine that only moves words a constant number of times (LLVM's swap of two structs) is gone through and has no cut (`moves` in `tests/walk.rs`).
- A term whose value is known as a number is no sign that MIR and the machine are at the same lap (`told` in `pin`).
- A bound is proposed for a counter only if one more lap keeps it (`J::keeps` in `tests/walks/join.rs`); else each lap would refuse the bound and try the next number that somebody asks for.
- What a register's old stack slot holds counts as written only as far as somebody wrote it, places with an index that is a number now included (`unwritten`).
- An index into a ring, `if i < n { i } else { i - n }`, is a difference with a choice in it whose two words are both still in memory, or counted on by a constant since. A cut keeps its form instead of a new variable, and two cuts are joined piece by piece (`ring` in `tests/walks/mod.rs`, `ringed` in `tests/walks/join.rs`): the bounds check after it needs both.
- A value that the machine has put into a hole of its frame before a call of the allocator, while MIR has it in a private local, gives that local its place there (`spilled` in `tests/walks/mod.rs`). A value that nobody reads again is known by its size only.
- A register whose word MIR has too, put together in another way, takes MIR's term at a cut once `ef_same::same_val` has proved the two equal (`ALIKE` under `SHOW` names those it could not). Of the laps that ask for a cut, those where MIR has made much less of what the machine has are left out (`holds`).
- A chunk of 1, 2 or 4 bytes in a cut says only the low bytes of its term (`ef_cut::low_as`): the machine often has a flag in the low byte of a word whose other bytes MIR does not know. The producer writes such a chunk as `Low(n, word)`.
- A truth value that MIR gets by two tests, the second only if the first does not settle it, the machine has as an `or` or an `and` of both. The producer proposes the operation (`J::either`); `same_val` decides.
- `cmov` from memory (`tv_step_cmov`): the place is read whether or not the condition holds. There are eight in the file.
- A number of 3, 5, 6 or 7 bytes, which is left where one byte was laid over a word, is written in pieces of 1, 2 and 4 (`ef_whole`).
- What a block of MIR reads is asked for (`ef_hole`) without the writes that the machine has put early where no object lies (`ef_unput`): a read through them is refused as long as nobody knows that it is off them, and the block is what says so.

**The three states nothing is said of**: a run that has gone deeper than the stack is measured for (`ef_act::sunk`), one about to make a copy that may cut a pointer in two (`ef_haul::torn_at`), and
one about to send the kernel a byte of a pointer (`ef_spill::spills_at`): MIR knows of such a byte only the address that it gave the object itself, and a function that is handed a buffer cannot tell.
From a pair at a cut the runs go on to another, or end, or come to one of these (`ef_led::inv_of`). `ef_tame::theorem_tame` makes a simulation of it under `main_tame`, which speaks of MIR alone: no run of `rt_start`'s
body comes to such a state. For the depth, `byteq::avl::wf` bounds the height of a tree by 126.

**The first pair** (`ef_first::thm_first`). `rt_start` is entered with two arguments in registers, nothing on its stack and none of its locals seen by others: that is a node of terms (`begins`), and
the entry's cut an arrival from it like any other (`ef_cut::thm_arrive`). `first_x` tests the cut, `root_x` that the function is the run's, that it never returns, and that the stack is enough for it at the depth that
`LEVELS` allows; `tests/walk.rs` runs both on the file (`FIRST`). MIR chooses where its locals are, and it is told to choose where the machine puts them (`ef_known::seat_at`: local `j` is `ps[j]` below the return address,
on the page that its alignment asks for). All copies of a read-only constant have the same bytes in the file (`ef_known::copies_same`), which is `twins` at the first relation. `we0` has no heap.

**Two tables** (`ef_rows`, `ef_turn`, `ef_warm`). A pair at a cut asks for `we.heap`, and the run begins without a heap. So there is a table for the run up to the return of `rt::alloc::init` into `rt_start` (`check_first`),
in which no function touches the allocator, and one for the run from there on, whose first cut is that place: no local of `rt_start` is seen there and no word is said to be an address, so the relation of the first table is one of the second with the heap
set up (`thm_rows`). That the records are a heap there is `raw(i, k)`, the contract of `init`: a hypothesis on MIR, as `main_tame` is. The first table is accepted on the shipped file.

**Open:**

- The functions that are refused, by class: the ledger (`tasks.md`).
- `sends_plain` for the system calls that send.

### 2.5 The leaves

A leaf is a call whose callee MIR does not run (`sem_eff_leaf::leaf`). `ef_piece::Mid` is where both sides are around one: placement, memory, exchanges, machine state. `served(w, a, t, l, rt, b, bs, h)`:
the machine goes from `a` to `b` in `h`, and under every environment that follows `b`'s choices the leaf `l`, called with `t`, leaves `b`'s memory and exchanges and gives the bytes `bs`.

| Theorem | For | Gives |
|---|---|---|
| `thm_piece_alloc` | `__rust_alloc`, `__rust_alloc_zeroed` | `served` and the new relation (`granted_at`), null included; or undefined, for 0 bytes |
| `thm_piece_dealloc`, `thm_piece_realloc` | the other two | the same; or undefined, where the pointer, size or alignment is not that of a live block |
| `thm_piece_sys`, `thm_piece_mmap` | `rt_sys6` | `served` and `answered_at`; or undefined, where the call has no meaning in MIR (`sem_eff_sys::scall`, `named`) |
| `thm_piece_exit` | `rt_exit` | `ending` with `EOut::Exit` |
| `thm_leaf_piece`, `thm_leaf_ub` | a block that comes to the call (`comes_to`) | from `served` the `piece` of `ef_sim`; from an undefined leaf its `ending` |

**From terms to `goal`** (`ef_seg_leaf::thm_seg_leaf`, on `ef_routine_x::thm_routine`). A block of MIR that calls a leaf, the machine at the routine's first instruction, has `ef_seg::seg`, the statement that the walk composes. `ef_seg_leaf::leaf_x` is the one check to call: it decides
`checked`, all that the terms have to show. `tests/leaf_call.rs` has it accept a call written by hand, and refuse nine altered ones.

| Hypothesis of `thm_seg_leaf` | Says | Decided by |
|---|---|---|
| `checked` | the node is the cut at the entry (`joins`); registers and slot hold MIR's arguments, the alignment is a power of two by the facts (`ef_pow::aligned`), the number of the system call is known (`rou_ok`); the cut after the return is over the variables of the one before and nine new ones (`comes_back`); the return address lies a multiple of 16 below the entry's rsp; the result's place is a private object of the function, or the result has no bytes, and its size is that of the type (`dest_to`, `way`); with the result written and MIR in its next block the next cut is joined (`lands`) | `leaf_x` |
| `exits` | the instance called for `rt_exit` is not one that panics | `exits_x`, once for a program |
| `row` | the image has the routine there | the checks of the image (`runtime.md` §6) |
| `stmts_go`, `leaf_goes` | the block's step of MIR up to the call. The result's place takes a write (`fits`), an 8-byte argument has one provenance (`whole_args`) | nothing yet: the producer is E4's |
| `sends_plain` | where MIR gives the system call a meaning, no byte sent to the kernel is part of a pointer | `silent_x` where the kernel reads no memory; for write, bind, setsockopt, sendto, recvfrom, openat and ppoll the pair before the call is one that nothing is said of if it is not so (`ef_routine::spill_ok`, `main_tame`) |
| `holds_at` | the next cut has the invariant | the walk |
| `we.heap`, `recs`, `env_ok` | the heap is set up, and its table where the image has it | hypotheses on where the simulation begins |

The walk calls them (`ef_walk::leaf_on`). `rt_exit` needs a cut after the call though it never returns; any that a return would come to does.

**Calls that `leaf_x` refuses**, counted in the static file of 22 December: 73 of the 693 calls of `__rust_dealloc` are a jump; `Asm::sys6`, one of the 12 callers of `rt_sys6`, takes the number as a parameter. A result stored where others can see it is refused too.

**What the walk has to show at such a call**, the hypotheses that are not about the image: the arguments are MIR's (`num_at`, `args_ok`); the alignment is a power of two (above 2^40 no area has room, so the answer is null: `ef_room::thm_block_room`); the bytes sent to the kernel are no part of a pointer. No theorem here says anything
of the leaks: `main_refines` has no leakage clause.

**Arguments on the stack.** The words above the return address are variables of the activation (`V_ARG`..`V_CUT`), fixed as `V_RET` is, and `RLen::Arg(k)` is the region that says where word `k` lies
(`tv_mem::arg_ok`). They are part of the caller's frame, so `link` asks that each be a slot of the caller's cut (`arg_kept`), and all else follows from what is known of one that waits:
`ef_act::lemma_sent`, they are there in every later memory; `lemma_sent_lone`, no object that others may see and nothing lent lies there. So nothing may write them (`may_ok`, up to `abi::high`). The
first function has none (`rooted`).

**When an object gets its place** (`ef_walk::meets`, `seen_x`). A local whose address is taken stays MIR's own until both sides are compared or a block of MIR cannot go on without the address. As long
as it is private no pointer from elsewhere can be one to it, so a read through an argument is not confused with what was written to the local. And a read is worked out knowing that its place may be read
(`ef_held`): outside every living object it is undefined.

### 2.6 A copy of a number of bytes that the facts fix

`copy_nonoverlapping` with such a length is a few moves in the machine, so MIR's block ends in a copy and no routine is called. `ef_short` reads the bytes and writes them without a type: as words where whole words move from
multiples of 8, as bytes of no pointer otherwise. A copy that is neither may cut a pointer in two, and there the pair is one of `ef_haul::torn_at`, of which nothing is said (§3). `ef_led_short::thm_led_way` puts it in the walk; it asks that the
machine has not returned, for the relation at the end is without such pairs.

## 3. Calls of the byte routines

LLVM writes `memcpy` and `memset` where MIR copies or fills, so the MIR path has no call there. `tv_memcall` takes one as a step of the machine alone, with any MIR leaf: from
the routine's address (`Cx::mt`, which `check_mem` has compared with the image) to the return address in the slot at `rsp`. What it asks: both
ranges where the caller may read or write them, by the check a callee's regions pass (`tv_area::place`); the length a constant under the facts. The run is `lemma_cpy`
or `lemma_set`, its leaks a node `PT::Mem` of the row's leakage tree, whose addresses and length must be public as any leaked operand (not the
byte `memset` stores).

What it knows afterwards: the source is read as a list of words, the widest the state has, and written at the destination in the same words (`tv_words`), so a copy
of a struct costs a term for 8 bytes. A byte that nothing is known of, such as padding or a `MaybeUninit`, becomes a variable of its own under the
valuation at the return; it is refused only if the MIR result needs it. Overlap needs no case, for all is read before anything is written.

**A length that is not constant** (65 of the 212 calls of `memcpy`) is no step of the machine alone: a write of symbolic length has no place in the log. The walk takes it as it takes an allocation, with a cut
before and one after. MIR makes the copy in the middle of a block, `CopyNonOverlapping` as the last statement, and the cut after it stands there.

- `ef_bulk::thm_copied`: MIR's read and write of `n` bytes against a copy of bytes keeps `mem_rep`.
- `ef_bulk_run::thm_moved`: the routine runs from its first instruction to its return and leaves what a leaf leaves (`ef_left::left`).
- `ef_haul`: MIR's step cut in three, before the copy, the copy, the terminator.
- `ef_bulk_seg::thm_seg_haul`: from every pair at the start of the block, the machine at the routine, the runs come to the cut that the terminator leads to, or to a common end.
- `ef_haul_x::haul_x`: the check; `ef_led::Tb::hauls`: the copies in the table; `ef_led_haul::haul_on`: the walk, where the machine is at `memcpy` and cannot step.

A copy of single bytes may cut a pointer in two: MIR then keeps the bytes' provenance, and the relation has no word for a part of a pointer. `ef_haul::torn_at` says that a state is about to make such a
copy; it is a state of the relation that nothing goes on from, as `sunk` is, and that no run of MIR comes to one is a hypothesis of the simulation, still to be shown. It is false for a type whose alignment and size are multiples of 8.

**`ptr::copy`** is the same step. There MIR's copy is the call of a leaf, `intrinsics::copy`, as the terminator of its block: the "copy" of the three parts is the leaf's effect and the "terminator" is the
jump to the block after the call (`ef_haul::{copies_by,lemma_haul_call}`). The ranges may overlap: the model reads all before it writes, and the routine at `memcpy`'s place, which `memmove` was merged with, copies backwards where
it has to. The result is a unit, so nothing goes to its place. It is taken only for elements whose size and alignment are multiples of 8, so that no such copy is torn (`lemma_never_torn`) and the hypothesis on `torn_at` does not grow.

Open: `ptr::copy` of elements that are not whole words; `memset` of such a length, and `write_bytes`; `bcmp`, which no shipped code calls; the tail jumps
`jmp memcpy` and `jmp memset` (one of each).

## 4. The order

| Step | State |
|---|---|
| CALL to a row, direct and through the GOT | done: aggregate results, result areas, exclusive regions that are the caller's or its slots |
| Jump tables, constants of the image | done |
| `&mut` parameters: entry, writes in MIR, stores and read-modify-write of regions, the return | done for shapes with fixed offsets; a store at an index only bounded is refused |
| A caller of a row with `&mut` parameters | done (`tv_back`), for pointees of a size the shape gives; `&mut [T]` is refused |
| Calls of `memcpy`, `memmove`, `memset` | done (`tv_memcall`, `tv_words`) for a constant length up to 4096, and for `memset` a constant byte; no shipped function is accepted by it alone, since those that call them are refused before (89 of 111 at the signature) |
| Tail jumps | done in the walk (`OUT`): the callee returns to the caller's caller. Refused: a result in a hole of the frame |
| Arguments on the stack (42 functions) | done in the walk for up to 8 words that are only read (§2.4). Refused: a tail jump to such a function, and one that writes to them |
| Eff rows, stages E1 to E7 above | E0 to E5, E7, E8 proved; E6: the walk is proved, and accepts part of the functions (`docs/areas/cl-x86bg.md` has the count) |
| The producer of cuts for loops, unverified | done for `fn_refines` rows with one cut per loop, calls in the loop included (`tests/cuts/mod.rs`); 49 loops are left. The eff side has its own (`tests/walks`, §2.4a) |
| `main_refines` from the table | with E1. The row (`ef_rows::check_rows`) has two tables: the first, up to where the allocator is set up, is accepted on the shipped file (`COLD=1` of `tests/walk.rs`: 8 functions, 18 calls, 20 calls of routines; with a call left out, or with a fact that no caller gives, it is refused). The second is the server's, and waits for the functions that have no walk yet |
