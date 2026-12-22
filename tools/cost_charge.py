"""Cost-charge gate (9b1 D6a). Usage: python3 -I tools/cost_charge.py ROOT
In ROOT/crates/quic/src/frags/*.rs (FILES; avl.rs left the list with FD-7's template lane, scaffold T17A: it is read as a byteq
file below),
ROOT/crates/quic/src/crypto_stream.rs, ROOT/crates/quic/src/ranges.rs, ROOT/crates/quic/src/send_stream.rs (9b2 Task 8a)
and ROOT/crates/quic/src/ring.rs (9b2 Task 9), inside `verus!` (comments and strings blanked, fns found by
tools/acceptance.py's parser):
  - every `while` has an `invariant` (or `invariant_except_break`) clause naming `work`, the ghost cost accumulator, and
    its body updates `work = work + E` with E not `0`;
  - every exec fn (not spec/proof) with a fn-level `decreases` or a `while` in its body returns a named result holding a
    `Ghost<nat>` (the whole return, or a top-level tuple element) that its ensures read: `NAME@`, or `NAME.K@` for
    element K; a recursive one's body updates `work = work + E` with E not `0`;
  - PRIMS, byteq's stand-ins for std helpers, return no cost: they assert their exact total instead;
  - every assignment to `work` is `work = work + E;`;
  - no bound callee cost is left unmentioned in its fn: a call to an exec fn of these files that returns a `Ghost<nat>`
    (the costs; `NAME(`, `path::NAME(` or `.NAME(` on any receiver, for NAME such a fn; a std method of another name,
    such as `out.append(..)`, is not one) is the tail of a block (its value passes on), or a `let` whose pattern binds each cost as `Ghost(x)`, and from there to the next
    binding of the same name `x` appears in a `work = work + E` update, in a `Ghost(..)` the fn builds (not a call
    argument), or, in frags.rs's public wrappers Frags::insert, Frags::after_insert, Frags::take_front and Frags::run_end,
    crypto_stream.rs's CryptoStream::on_crypto and send_stream.rs's SendStream::on_data_acked, on_data_lost, poll_data,
    next_off, want, reset and write only (keyed by file and impl path: an `insert` in another impl is no wrapper), in
    an `assert`; any other fn that calls one
    returns a cost itself;
  - no `loop`, `for .. in` or `exec_allows_no_decreases_clause` (loops and recursion this gate does not see);
  - no `use .. NAME as ALIAS` of a cost fn's NAME (its calls would go unmatched; 9b2 Task 10d).
In the per-fn files ROOT/crates/quic/src/conn/mod.rs (9b2 fix round 1, I6) and
ROOT/crates/quic/src/pipeline.rs (9b2 Task 10d: the receive pipeline's costs), their exec fns returning a Ghost<nat> are
callees too, and every fn there is held to the callee-cost rule above, with no public wrappers and no allowed drop
(9b2 Task 10d charged the last one, validate_hs_path's discard, and removed the allowance); their whiles and loops are
not this gate's. NOT_COSTS keys, by (file, fn, callee), the calls in those fns that only share a cost fn's name (a call
matched by name, the class 9b4's path/type resolution ends: carryover cat-C15-semantic-cost): pipeline.rs's
`out.clear()` on a Vec (RangeSet::clear is), and conn.rs's
`RecvPns::on_packet` calls inside `Connection::record_packet` (split out of `Connection::on_packet`, a cost fn of the
same name, in scaffold Task 4); an entry no call matches fails, and so does one whose target fn (named per entry) returns a Ghost<nat>.
ROOT/crates/quic/src/streams/*.rs and recv_stream.rs are callee-only (9b2 Task 10d fix round 1): their Ghost<nat>-returning
fns are cost fns for every checked file (a conn.rs call dropping `on_frame_acked`'s or `deliver_some`'s cost fails), but
their own bodies are not checked. In every ROOT/crates/byteq/src/*.rs (found by listing the directory, so a new byteq file is read; one with no `verus!`
block may hold no fn) and, since FD-7's template lane (scaffold T17A), in every checked file, the bodies of fns whose
signature takes `Tracked<&mut Budget>` are skipped (9b4 Task 6a, narrowed by its review I1) but for one rule: such a fn
calls no cost fn that does not take the Budget itself (its ghost cost would go unticked: call its budgeted `NAME_b`
twin), unless that fn's ensures pin its cost to `== 0` or the call is UNTICKED_OK's (file, fn, callee): empty since QC6-CUT5
moved `on_frame_b`'s ACK branch onto `rs` (`on_ack_frame_rs`); an entry no call matches fails. Nor does it call
a fn NAME (cost fn or not) that has a budgeted `NAME_b` twin in a checked file (call the twin; L-QC2, RCA
docs/rca/2026-12-03-conn-write-map-unticked.md), unless the call is TWIN_OTHER's (file, fn, callee): another type's
fn of that name without a twin, named per entry (an entry no call matches, or whose target is missing or has a twin,
fails). The rules are a structural check that carries no guarantee: its limits are open work (TRUSTED.md, the cost-charge
gate row, which says "Open work, not accepted"), closed by ctmir's cost_rel_mir (carryover sc-budget-unticked). Verus checks their cost bounds against their own ticks, so a deleted tick or a swapped callee fails there when the
fn's cost ensures are exact (push_slice_b, take_front_b, drop_front_b), but not a budget-less non-cost callee or loop a
budgeted fn reaches in general (carryover sc-budget-unticked, owner ctmir's `cost_rel_mir`). Every other byteq fn (the
old avl fns among them) is checked like quic's (whiles, `loop`/`for`, callee costs). byteq's cost fns are callees of the
still-unconverted quic files (a frags.rs call dropping `CapVec::push_slice`'s cost fails). Limit: a call between their fns that drops a cost is not seen (their fns share names
with std and cost fns; carryover cat-C15-semantic-cost, 9b4, resolves callees by path). In every file: every assignment to `work` is
`work = work + E;`; a fn binds `work` once (`let ghost [mut] work` twice restarts the count); a fn returning a cost
binds no ghost but `work` to a literal (`let ghost [mut] X: nat = N;`, a deleted callee's cost stubbed, the T3b-F1
shape) and builds no literal `Ghost(N)` after its first callee cost call or charge of work (a stubbed return), but for
LITERAL_OK's keyed fns (avl::bal, frags::walk, frags::walk_run: match arms returning literals after a recursive arm's
text; an entry that no longer fires fails).
Fails naming file:line; fails closed on a missing file (frags/*.rs, crypto_stream.rs, ranges.rs, send_stream.rs,
ring.rs, conn.rs, pipeline.rs, or no byteq src/*.rs), no verus! block, or no looping or recursive fn or bound cost.
Limit: a stubbed literal cost arm in avl::bal, frags::walk or frags::walk_run is not seen (LITERAL_OK; owned by
carryover cat-C15-semantic-cost, 9b4). Limit: a stub helper cost fn (a fn returning a literal Ghost(N) before any call,
bound and charged by its caller) is not seen (cat-C15-semantic-cost). Limit: a structural check, not a proof that the amount charged is right (the cost ensures are upper bounds, so an
undercharge still verifies; carryover cat-C15-semantic-cost); a cost used on one path and dropped on another, a Ghost(x) built and then discarded, and a charge written work += E or work + 0 + 0 are not seen (the same carryover); a call is matched by name, so a
std method named like one of these cost fns would be flagged (fails closed); recursion is recognised by a fn-level `decreases`,
which Verus requires of every recursive exec fn here (the attribute that waives it is refused)."""
import os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import acceptance as acc  # noqa: E402

FILES = ['crates/quic/src/frags/mod.rs', 'crates/quic/src/frags/runs.rs', 'crates/quic/src/frags/lemmas.rs', 'crates/quic/src/frags/after.rs', 'crates/quic/src/frags/insert.rs', 'crates/quic/src/frags/take.rs',
         'crates/quic/src/crypto_stream.rs', 'crates/quic/src/ranges.rs',
         'crates/quic/src/send_stream.rs', 'crates/quic/src/ring.rs']
# Dirs whose every .rs file is read (a new file is found by listing). In them only the bodies of fns whose signature
# takes BUDGET_PARAM are skipped (9b4 Task 6a, narrowed from the whole dir by 9b4 review I1); those fns' costs are their
# callees' for every checked file, as for CALLEE_ONLY's.
DIRS = ['crates/byteq/src']
BUDGET_PARAM = 'Tracked<&mut Budget>'
# Per-fn files: only their cost-carrying fns (an exec fn returning a Ghost<nat>) and the callers of one are checked, by
# the callee-cost rules; their whiles and other fns are not this gate's (9b2 fix round 1, I6).
PERFN = (['crates/quic/src/conn/%s.rs' % m for m in ('mod', 'accept', 'api_impl', 'app', 'cids', 'close', 'getters', 'helpers', 'log', 'pieces', 'poll', 'rx',
                                                       'rx_frames', 'timers', 'tls', 'tx_build', 'tx_close', 'tx_collect', 'tx_commit', 'tx_spec')]
         + ['crates/quic/src/pipeline.rs'])
# Callee-only files (9b2 Task 10d fix round 1): their exec fns returning a Ghost<nat> are cost fns for every gated file
# (a conn.rs call that drops `Streams::on_frame_acked`'s or `deliver_some`'s cost fails), but their own bodies are not
# checked: their fns share names with std and cost fns, so the name-matched rules would misfire inside them. The calls
# between their fns are this gate's gap, named here: carryover cat-C15-semantic-cost (9b4, callees resolved by path).
CALLEE_ONLY = ['crates/quic/src/streams/' + m + '.rs' for m in ('mod', 'map', 'emap', 'recv', 'send', 'poll', 'acked', 'dead', 'test_support')] + [
    'crates/quic/src/recv_stream.rs']
# Cost fns whose match arms return a literal cost after a recursive arm's text (the literal-return rule's only
# exemption, by (file, fn); an entry that no longer fires fails): their literal arms are cat-C15-semantic-cost's.
LITERAL_OK = {
    ('crates/byteq/src/avl.rs', 'bal'),
    ('crates/quic/src/frags/runs.rs', 'walk'),
    ('crates/quic/src/frags/after.rs', 'walk_run'),
}
# byteq's stand-ins for std helpers return what the std fn did, so no cost, and no rule makes a caller charge them (nor did one
# std's: sc-budget-unticked). Their whiles are checked like any other, and after the last one the body asserts its exact total,
# `assert(work == E)`, for the E named here. An entry with no such fn, or one that does not loop, fails.
PRIMS = {('crates/byteq/src/vecs.rs', f): e for f, e in (
    ('extend', 'n'), ('arr', 'N'), ('insert', 'n - i'), ('remove', 'old(v)@.len() - 1 - i'), ('append', '2 * n'), ('same8', '8'))}
# Calls that share a cost fn's name but are not it (file, fn, callee) -> the fn they are: (file, path) of a workspace exec
# fn, which must exist and return no Ghost<nat> (fail-closed: if it ever returns a cost, its calls are cost calls and the
# exemption fails), or ('std', path) for a std method. Matched by name only until 9b4 resolves callees by path/type
# (cat-C15-semantic-cost). An entry no call matches fails.
NOT_COSTS = {
    ('crates/quic/src/pipeline.rs', 'transmit_b', 'clear'): ('std', 'Vec::clear'),
}

# Budgeted fns that still call an unbudgeted cost fn, by (file, fn, callee): the P1 rule's only exemption (coordinator
# ruling L-QC-1, 2026-12-03). Empty since QC6-CUT5 moved `on_frame_b`'s ACK branch onto `rs`. An entry no call matches
# fails.
UNTICKED_OK: set = set()

# Calls in a budgeted fn that share the name of a fn with a budgeted `NAME_b` twin but are another type's fn, which has
# no twin, by (file, fn, callee) -> (file, path) of the fn they are (it must exist and have no `_b` twin in its file).
# Matched by name only (cat-C15-semantic-cost). An entry no call matches fails.
TWIN_STD = {'push', 'contains'}

TWIN_OTHER = {
    ('crates/quic/src/conn/cids.rs', 'Connection::lost_other_rec_b', 'on_frame_lost'): ('crates/quic/src/cid.rs', 'LocalCids::on_frame_lost'),
}


def ghostless(s, a, b):
    """s with every `proof { .. }` block in s[a:b] blanked (same length): ghost code runs nothing, so a spec call there
    (`Seq::push` in an assert) is no unticked exec work for the twin rule."""
    out = list(s)
    for m in re.finditer(r'(?<![A-Za-z0-9_])proof\s*\{', s[a:b]):
        o = a + m.end() - 1
        c = acc.match_brace(s, o)
        for i in range(o, min(c + 1, b)):
            if out[i] != '\n': out[i] = ' '
    return ''.join(out)


def twin_other_targets(root):
    """Errors for TWIN_OTHER targets that are missing, or whose file holds their `_b` twin (then call the twin)."""
    errs = []
    for key, (tf, tp) in sorted(TWIN_OTHER.items()):
        try:
            st = acc.strip(open(os.path.join(root, tf), encoding='utf-8').read())
        except OSError as e:
            errs.append('%s: twin exemption for %s in %s: cannot read its target file %s: %s' % (key[0], key[2], key[1], tf, e))
            continue
        paths = set()
        for m in re.finditer(r'(?<![A-Za-z0-9_])verus!\s*\{', st):
            a = m.end() - 1
            b = acc.match_brace(st, a)
            paths |= {path[len(tf) + 2:] for path, ret, clauses, ex, k in acc.fns(st, a + 1, b - 1, tf) if ex}
        if tp not in paths:
            errs.append('%s: twin exemption for %s in %s: its target %s is not an exec fn of %s' % (key[0], key[2], key[1], tp, tf))
        elif tp + '_b' in paths:
            errs.append('%s: twin exemption for %s in %s: its target %s has a budgeted twin: call %s_b' % (key[0], key[2], key[1], tp, tp))
    return errs


def not_cost_targets(root):
    """Errors for NOT_COSTS targets that are missing or return a Ghost<nat> (then the exemption would hide a cost)."""
    errs = []
    for key, (tf, tp) in sorted(NOT_COSTS.items()):
        if tf == 'std':
            if not tp.startswith(('Vec::', 'Option::', 'slice::')):
                errs.append('%s: not-a-cost exemption for %s in %s names an unknown std target %s' % (key[0], key[2], key[1], tp))
            continue
        try:
            st = acc.strip(open(os.path.join(root, tf), encoding='utf-8').read())
        except OSError as e:
            errs.append('%s: not-a-cost exemption for %s in %s: cannot read its target file %s: %s' % (key[0], key[2], key[1], tf, e))
            continue
        rets = []
        for m in re.finditer(r'(?<![A-Za-z0-9_])verus!\s*\{', st):
            a = m.end() - 1
            b = acc.match_brace(st, a)
            for path, ret, clauses, ex, k in acc.fns(st, a + 1, b - 1, tf):
                if ex and path[len(tf) + 2:] == tp: rets.append(ret)
        if not rets:
            errs.append('%s: not-a-cost exemption for %s in %s: its target %s is not an exec fn of %s' % (key[0], key[2], key[1], tp, tf))
        elif any(cost_idx(r) is not None for r in rets):
            errs.append('%s: not-a-cost exemption for %s in %s: its target %s returns a Ghost<nat> cost' % (key[0], key[2], key[1], tp))
    return errs
INV = re.compile(r'\b(invariant_except_break|invariant|ensures|decreases)\b')
WRAPPERS = {('crates/quic/src/frags/' + f + '.rs', 'Frags::' + n) for f, n in (('insert', 'insert'), ('after', 'after_insert'), ('take', 'take_front'), ('after', 'run_end'))} | {
    ('crates/quic/src/crypto_stream.rs', 'CryptoStream::on_crypto')} | {
    ('crates/quic/src/send_stream.rs', 'SendStream::' + n)
    for n in ('on_data_acked', 'on_data_lost', 'poll_data', 'next_off', 'want', 'reset', 'write')}
UPDATE = re.compile(r'\bwork\s*=\s*work\s*\+\s*([^;]*?)\s*;')
ASSIGN = re.compile(r'(?<![\w.])work\s*=(?!=)')


def split_ty(t):
    """Split a type list at commas outside (), [], {} and <> (`->` is not a bracket)."""
    out, d, cur = [], 0, ''
    for i, ch in enumerate(t):
        if ch in '([{<': d += 1
        elif ch in ')]}' or (ch == '>' and t[i - 1:i] != '-'): d -= 1
        if ch == ',' and d == 0: out.append(cur); cur = ''
        else: cur += ch
    return [x.strip() for x in out + [cur] if x.strip()]


def cost_idx(ret):
    """The positions of the Ghost<nat> parts of a return `(NAME: TYPE)`: 'whole', a list of top-level indices, or None."""
    m = re.fullmatch(r'\(\s*(\w+)\s*:\s*(.*)\)', ret, re.S)
    if not m: return None
    ty = m.group(2).strip()
    if ty == 'Ghost<nat>': return 'whole'
    if not (ty.startswith('(') and acc.match_paren(ty, 0) == len(ty)): return None
    return [k for k, x in enumerate(split_ty(ty[1:-1])) if x == 'Ghost<nat>'] or None


def charges(body):
    """The `work = work + E` updates in body with E not `0`."""
    return [u for u in UPDATE.finditer(body) if u.group(1).strip() != '0']


def eq_at(s, a, b):
    """Index of the first `=` in s[a:b] outside brackets that is not part of `==`, `=>`, `<=`, `>=` or `!=`, or -1."""
    d = 0
    for j in range(a, b):
        ch = s[j]
        if ch in '([{': d += 1
        elif ch in ')]}': d -= 1
        elif ch == '=' and d == 0 and s[j - 1] not in '=<>!' and s[j + 1:j + 2] not in ('=', '>'): return j
    return -1


def ghost_reads(ret):
    """The ensures tokens that read the Ghost<nat> parts of a return `(NAME: TYPE)`, or None."""
    m = re.fullmatch(r'\(\s*(\w+)\s*:\s*(.*)\)', ret, re.S)
    if not m: return None
    name, ty = m.group(1), m.group(2).strip()
    if ty == 'Ghost<nat>': return [name + '@']
    if not (ty.startswith('(') and acc.match_paren(ty, 0) == len(ty)): return None
    ks = [k for k, x in enumerate(split_ty(ty[1:-1])) if x == 'Ghost<nat>']
    return ['%s.%d@' % (name, k) for k in ks] or None


def bodies(root):
    """[(rel, s, path, name, ret, clauses, k, body start, body end)] for every exec fn with a body, per file."""
    out, rels = [], list(FILES) + list(PERFN) + list(CALLEE_ONLY)
    for d in DIRS:
        try:
            rs = sorted(f for f in os.listdir(os.path.join(root, d)) if f.endswith('.rs'))
        except OSError as e:
            raise ValueError('cannot list %s: %s' % (d, e))
        if not rs: raise ValueError('%s: no .rs file' % d)
        rels += [p for p in (d + '/' + f for f in rs) if p not in rels]  # a named file (byteq's avl.rs) once
    for rel in rels:
        full = os.path.join(root, rel)
        try:
            raw = open(full, encoding='utf-8').read()
        except OSError as e:
            raise ValueError('cannot read %s: %s' % (rel, e))
        s = acc.strip(raw)
        blocks = [m for m in re.finditer(r'(?<![A-Za-z0-9_])verus!\s*\{', s)]
        if not blocks:
            if rel in FILES or rel in PERFN or rel in CALLEE_ONLY or re.search(r'\bfn\b', s):
                raise ValueError('%s: no verus! block' % rel)
            continue
        fl = []
        for m in blocks:
            a = m.end() - 1
            b = acc.match_brace(s, a)
            if b < 0: raise ValueError('%s: unbalanced verus! block' % rel)
            for path, ret, clauses, ex, k in acc.fns(s, a + 1, b - 1, rel):
                if not ex: continue
                nm = re.match(r'fn\s+(\w+)', s[k:]).group(0)
                _, _, end, bodyless = acc.sig_end(s, k, k + len(nm), b - 1, rel, nm[3:].strip())
                if bodyless: continue
                e2 = acc.match_brace(s, end)
                if e2 < 0: raise ValueError('%s:%d: %s: unbalanced body' % (rel, s.count('\n', 0, k) + 1, path))
                fl.append((path[len(rel) + 2:], nm[3:].strip(), ret, clauses, k, end, e2))
        out.append((rel, s, fl))
    return out


def check(root):
    errs, nfn, nwhile, nbound = [], 0, 0, 0
    files = bodies(root)
    lits_seen, nc_seen, unticked_seen = set(), set(), set()
    prims_seen = set()
    costs = {}
    for rel, s, fl in files:
        for path, name, ret, clauses, k, end, e2 in fl:
            ci = cost_idx(ret)
            if ci is None: continue
            if name in costs and costs[name] != ci:
                raise ValueError('%s: two exec fns named %s return their cost at different places' % (path, name))
            costs[name] = ci
    call = re.compile(r'(?<!\w)(%s)\s*(?:::<[^>]*>\s*)?\(' % '|'.join(map(re.escape, sorted(costs))))
    # Cost fns that take the Budget themselves (a `_b` twin still returning its ghost cost): a budgeted caller may call them.
    budgeted = {name for rel, s, fl in files for path, name, ret, clauses, k, end, e2 in fl
                if cost_idx(ret) is not None and BUDGET_PARAM in s[k:end]}
    budgeted -= {name for rel, s, fl in files for path, name, ret, clauses, k, end, e2 in fl
                 if cost_idx(ret) is not None and BUDGET_PARAM not in s[k:end]}
    # ...and cost fns whose ensures pin the returned cost to exactly 0 (`r@ == 0`: ByteQueue::drop_front since the byteq
    # fill): nothing of theirs goes unticked.
    def zero_cost(ret, clauses):
        m = re.match(r'\s*\(\s*(\w+)\s*:', ret)
        return bool(m) and re.search(r'(?:^|,)\s*%s@\s*==\s*0\s*(?:,|$)' % re.escape(m.group(1)), clauses, re.M) is not None
    budgeted |= {name for rel, s, fl in files for path, name, ret, clauses, k, end, e2 in fl
                 if cost_idx(ret) is not None and zero_cost(ret, clauses)}
    # Fns with a budgeted `NAME_b` twin (any checked file): a budgeted caller calls the twin, whether or not NAME returns
    # its cost (L-QC2: `send_room` and `flush` return none, so the rule above missed `stream_write_b`'s calls).
    twinned = {name[:-2] for rel, s, fl in files for path, name, ret, clauses, k, end, e2 in fl
               if name.endswith('_b') and BUDGET_PARAM in s[k:end]} - budgeted
    # Names std/vstd collections also define (Vec::push, Seq::push in a Ghost(..)): matched by name only, every such call
    # would read as the twinned fn's, so the twin rule skips them (a byteq Arena::push called where Arena::push_b is due
    # goes unseen: carryover cat-C15-semantic-cost, callees resolved by path).
    twinned -= TWIN_STD
    tcall = re.compile(r'(?<![\w])(%s)\s*(?:::<[^>]*>\s*)?\(' % '|'.join(map(re.escape, sorted(twinned))))
    twin_seen = set()
    errs += not_cost_targets(root)
    errs += twin_other_targets(root)
    for rel, s, fl in files:
        if rel in CALLEE_ONLY: continue
        bq = any(rel.startswith(d + '/') for d in DIRS)
        line = lambda i: '%s:%d' % (rel, s.count('\n', 0, i) + 1)
        # A cost fn imported under another name is called by a name this gate does not match (9b2 Task 10d: quictls
        # called `pipeline::receive` as `receive_datagram`): refused.
        for u in re.finditer(r'(?<![A-Za-z0-9_])use\b([^;]*);', s):
            for r in re.finditer(r'([A-Za-z0-9_]+)\s+as\s+([A-Za-z0-9_]+)', u.group(1)):
                if r.group(1) in costs:
                    errs.append('%s: `use .. %s` renames the cost fn %s: its calls would go unmatched; call it by its name'
                                % (line(u.start()), r.group(0), r.group(1)))
        if 'exec_allows_no_decreases_clause' in s:
            errs.append('%s: exec_allows_no_decreases_clause (recursion without a decreases)' % line(s.index('exec_allows_no_decreases_clause')))
        for path, name, ret, clauses, k, end, e2 in fl:
            # Budgeted fns (9b4 Task 6a; every file since FD-7's template lane, scaffold T17A): Verus checks their cost
            # bounds against their own ticks, so their bodies are skipped, but for one rule: they call no cost fn of
            # these files (an unbudgeted callee's ghost cost would go unticked; call its `_b` twin). Every other fn of
            # byteq's src/ is checked as before 694c491.
            if BUDGET_PARAM in s[k:end]:
                for c in call.finditer(s, end, e2):
                    if c.group(1) in budgeted: continue
                    if (rel, path, c.group(1)) in UNTICKED_OK:
                        unticked_seen.add((rel, path, c.group(1)))
                        continue
                    errs.append('%s: %s takes the Budget but calls the cost fn %s, whose cost it cannot tick: call its budgeted twin'
                                % (line(c.start()), path, c.group(1)))
                for c in tcall.finditer(ghostless(s, end, e2), end, e2):
                    if c.group(1) in costs: continue  # the rule above's
                    if (rel, path, c.group(1)) in TWIN_OTHER:
                        twin_seen.add((rel, path, c.group(1)))
                        continue
                    errs.append('%s: %s takes the Budget but calls %s, which has a budgeted twin: call %s_b (its work goes unticked)'
                                % (line(c.start()), path, c.group(1), c.group(1)))
                continue
            body = s[end:e2]
            for w in ASSIGN.finditer(body):
                if not UPDATE.match(body, w.start()):
                    errs.append('%s: %s assigns work other than as `work = work + E;`' % (line(end + w.start()), path))
            decl = list(re.finditer(r'\blet\s+ghost\s+(?:mut\s+)?work\b', body))
            for d2 in decl[1:]:
                errs.append('%s: %s binds work again (a second `let ghost work` restarts the count)' % (line(end + d2.start()), path))
            lit = zeroed(s, line, path, ret, end, e2, call, True)
            if (rel, path) in LITERAL_OK:
                if any('builds the literal cost' in x for x in lit): lits_seen.add((rel, path))
                lit = [x for x in lit if 'builds the literal cost' not in x]
            errs += lit
            if rel in PERFN:
                skip = {d[2] for d in NOT_COSTS if d[:2] == (rel, path)}
                if skip:
                    nc_seen.update((rel, path, c.group(1)) for c in call.finditer(s, end, e2) if c.group(1) in skip)
                    pc = re.compile(r'(?<!\w)(%s)\s*(?:::<[^>]*>\s*)?\(' % '|'.join(map(re.escape, sorted(set(costs) - skip))))
                else:
                    pc = call
                errs += dropped(s, line, path, name, ret, end, e2, costs, pc, False)
                nbound += len(binds_in(s, end, e2, call))
                continue
            for bad in re.finditer(r'\bloop\b|\bfor\s+[^{;]*?\bin\b', body):
                errs.append('%s: `%s` in %s: only `while` loops are checked' % (line(end + bad.start()), bad.group(0).split()[0], path))
            whiles = [w.start() + end for w in re.finditer(r'\bwhile\b', body)]
            rec = re.search(r'\bdecreases\b', clauses) is not None
            for w in whiles:
                nwhile += 1
                ls = s.rfind('\n', 0, w) + 1
                le = s.find('\n', w)
                if s[w:le].rstrip().endswith('{'):
                    errs.append('%s: while without an invariant naming work' % line(w))
                    continue
                ind = w - ls
                lb = re.compile(r'(?m)^[ \t]{%d}\{' % ind).search(s, le, e2)
                if not lb:
                    errs.append('%s: while whose body brace is not found' % line(w))
                    continue
                head = s[w:lb.start()]
                parts = list(INV.finditer(head))
                inv = [head[p.end():parts[i + 1].start() if i + 1 < len(parts) else len(head)]
                       for i, p in enumerate(parts) if p.group(1).startswith('invariant')]
                if not any(re.search(r'\bwork\b', x) for x in inv):
                    errs.append('%s: while without an invariant naming work' % line(w))
                wb = s.find('{', lb.start())
                if not charges(s[wb:acc.match_brace(s, wb)]):
                    errs.append('%s: while whose body does not charge work (`work = work + E`, E not 0)' % line(w))
            if rec and not charges(body):
                errs.append('%s: %s recurses but its body does not charge work (`work = work + E`, E not 0)' % (line(k), path))
            errs += dropped(s, line, path, name, ret, end, e2, costs, call, (rel, path) in WRAPPERS)
            nbound += len(binds_in(s, end, e2, call))
            if not (rec or whiles): continue
            nfn += 1
            if (rel, path) in PRIMS and not rec:
                prims_seen.add((rel, path))
                if 'assert(work == %s);' % PRIMS[rel, path] not in s[whiles[-1]:e2]:
                    errs.append('%s: %s returns no cost and does not end by asserting its total (`assert(work == %s)`)'
                                % (line(k), path, PRIMS[rel, path]))
                continue
            why = 'recurses' if rec else 'loops'
            reads = ghost_reads(ret)
            if reads is None:
                errs.append('%s: %s %s but returns no named Ghost<nat> cost' % (line(k), path, why))
                continue
            ens = re.split(r'\bensures\b', clauses, maxsplit=1)
            for r in reads:
                if len(ens) < 2 or not re.search(r'(?<![\w.])' + re.escape(r), ens[1]):
                    errs.append('%s: %s %s but its ensures do not read its cost %s' % (line(k), path, why, r))
    for d in sorted(set(NOT_COSTS) - nc_seen):
        errs.append('%s: not-a-cost exemption for %s in %s matches no call' % (d[0], d[2], d[1]))
    for d in sorted(UNTICKED_OK - unticked_seen):
        errs.append('%s: unticked-call exemption for %s in %s matches no call (QC-6 landed? drop the entry)' % (d[0], d[2], d[1]))
    for d in sorted(set(PRIMS) - prims_seen):
        errs.append('%s: std stand-in %s has no loop' % d)
    for d in sorted(set(TWIN_OTHER) - twin_seen):
        errs.append('%s: twin exemption for %s in %s matches no call' % (d[0], d[2], d[1]))
    for d in sorted(LITERAL_OK - lits_seen):
        errs.append('%s: literal-return exemption for %s matches no literal cost' % d)
    if errs:
        raise ValueError('\n'.join(errs))
    if nfn == 0 or nwhile == 0 or nbound == 0:
        raise ValueError('no looping or recursive exec fn (%d), no while (%d) or no bound callee cost (%d) found: the parser read nothing' % (nfn, nwhile, nbound))
    return nfn, nwhile, nbound


def zeroed(s, line, path, ret, a, b, call, returns):
    """Errors for a stubbed cost in a cost fn (body s[a:b]): a ghost binding of a literal, `let ghost [mut] X: nat = N;`
    with X not `work` (a deleted callee's cost replaced by a constant, the T3b-F1 shape), or a literal `Ghost(N)` built
    after its first callee cost call or charge of work (a stubbed return; with `returns`; LITERAL_OK exempts the match
    arms of avl::bal, frags::walk and frags::walk_run, which return literals after a recursive arm's text)."""
    if cost_idx(ret) is None: return []
    errs = []
    for g in re.finditer(r'\blet\s+ghost\s+(?:mut\s+)?(\w+)\s*(?::\s*nat\s*)?=\s*\d+(?:nat)?\s*;', s[a:b]):
        if g.group(1) != 'work':
            errs.append('%s: %s binds the ghost %s to a literal (a stubbed cost)' % (line(a + g.start()), path, g.group(1)))
    first = [c.start() for c in call.finditer(s, a, b)] + [a + u.start() for u in charges(s[a:b])]
    if first and returns:
        for g in re.finditer(r'\bGhost\(\s*\d+(?:nat)?\s*\)', s[min(first):b]):
            errs.append('%s: %s builds the literal cost %s after a callee cost or a charge (a stubbed cost)' % (line(min(first) + g.start()), path, g.group(0)))
    return errs

def binds_in(s, a, b, call):
    """The `let` statements in s[a:b] whose right side calls a cost fn: (let start, pattern, callee names, stmt end)."""
    lets = []
    for m in re.finditer(r'(?<![\w.])(if\s+|while\s+)?let\s+', s[a:b]):
        if m.group(1): continue  # `if let` / `while let`: a pattern test, not a binding statement
        p = a + m.start() + len(m.group(0))
        q = eq_at(s, p, b)
        semi = acc.top_semi(s, p, b)
        if q < 0 or semi < 0 or semi < q: continue
        lets.append((a + m.start(), p, q, semi))
    out = []
    for l, p, q, semi in lets:
        inner = [(l2, e2) for l2, _, _, e2 in lets if q < l2 < semi]  # a nested let binds its own calls
        names = {c.group(1) for c in call.finditer(s, q + 1, semi) if not any(l2 < c.start() < e2 for l2, e2 in inner)}
        if names: out.append((l, s[p:q].strip(), names, semi))
    return out


def dropped(s, line, path, name, ret, a, b, costs, call, wrap):
    """Errors for callee costs fn `path` (body s[a:b]) drops."""
    errs, ours = [], cost_idx(ret) is not None
    lets = binds_in(s, a, b, call)
    covered = [(l, e) for l, _, _, e in lets]
    for c in call.finditer(s, a, b):
        if any(l < c.start() < e for l, e in covered): continue
        z = acc.match_paren(s, s.index('(', c.end() - 1))
        tail = re.match(r'\s*\}', s[z:b]) is not None
        if not tail:
            errs.append('%s: %s drops the cost %s returns (neither bound by a let nor the tail of a block)' % (line(c.start()), path, c.group(1)))
        elif not ours:
            errs.append('%s: %s passes on the cost %s returns but returns no Ghost<nat> cost' % (line(c.start()), path, c.group(1)))
    for l, pat, names, e in lets:
        idx = {str(costs[n]) for n in names}
        if len(idx) != 1:
            errs.append('%s: %s: one let binds calls returning their cost at different places (%s)' % (line(l), path, ', '.join(sorted(names))))
            continue
        ci = costs[sorted(names)[0]]
        pat = re.sub(r'^(mut|ghost)\s+', '', pat)
        if ci == 'whole':
            els = [pat]
        elif pat.startswith('(') and acc.match_paren(pat, 0) == len(pat):
            els = split_ty(pat[1:-1])
        else:
            els = []
        xs = []
        for kk in ([0] if ci == 'whole' else ci):
            g = re.fullmatch(r'Ghost\(\s*(\w+)\s*\)', els[kk]) if kk < len(els) else None
            if not g:
                errs.append('%s: %s does not bind the cost %s returns as Ghost(x)' % (line(l), path, '/'.join(sorted(names))))
            else:
                xs.append(g.group(1))
        if xs and not ours and not wrap:
            errs.append('%s: %s binds the cost %s returns but returns no Ghost<nat> cost and is not a public wrapper' % (line(l), path, '/'.join(sorted(names))))
            continue
        for x in xs:
            rb = re.compile(r'\bGhost\(\s*%s\s*\)' % re.escape(x))
            nxt = [l2 for l2, p2, _, e2 in lets if l2 > l and rb.search(p2)]
            scope = s[e:nxt[0] if nxt else b]
            if not used(scope, x, wrap):
                errs.append('%s: %s drops the cost %s binds from %s (no `work = work + E` update, built Ghost(..) or wrapper assert names it)' % (line(l), path, x, '/'.join(sorted(names))))
    return errs


def used(scope, x, wrapper):
    """x is read by a charge, by a Ghost(..) built (not a call argument), or, in a wrapper, by an assert."""
    w = re.compile(r'\b%s\b' % re.escape(x))
    if any(w.search(u.group(1)) for u in charges(scope)): return True
    for g in re.finditer(r'\bGhost\(', scope):
        z = acc.match_paren(scope, g.end() - 1)
        if z < 0 or not w.search(scope[g.end():z - 1]): continue
        o, d = g.start() - 1, 0
        while o >= 0:
            if scope[o] in ')]': d += 1
            elif scope[o] in '([':
                if d == 0: break
                d -= 1
            o -= 1
        if o < 0 or scope[o] != '(': return True
        if re.search(r'([\w>]*)\s*$', scope[:o]).group(1) in ('', 'return'): return True  # a tuple, not a call's arguments
    if wrapper:
        for g in re.finditer(r'\bassert\s*\(', scope):
            z = acc.match_paren(scope, g.end() - 1)
            if z > 0 and w.search(scope[g.end():z]): return True
    return False


def main(argv):
    if len(argv) != 1:
        print('usage: cost_charge.py ROOT', file=sys.stderr)
        return 1
    try:
        nfn, nwhile, nbound = check(argv[0])
    except ValueError as e:
        print('cost-charge: %s' % e, file=sys.stderr)
        return 1
    print('cost-charge: %d looping or recursive exec fns return a charged Ghost<nat>, %d whiles charge work, %d callee costs bound and kept' % (nfn, nwhile, nbound))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
