"""Error-path acceptance ratchet (Phase 9r R4). Run via scripts/acceptance.sh.

Scope: the protocol crates. ANALYSERS (ctcore, ctmir, ctasm) are excluded by name (Task 16 ruling, 2026-12-01): rule 5's
acceptance clause is about RFC-required error paths; an analyser's refusal is fail-closed and its guarantee is the
soundness theorems over the inputs it accepts, so an allowed_ clause there would be vacuous. Every other crate under
crates/ is scanned, so a new crate is in scope by default.

Usage: python3 -I tools/acceptance.py [--root DIR] [--baseline FILE] [--old-baseline FILE] [--count]
Lists every exec fn inside a `verus!` block under DIR/crates (crates/crypto/src and the analyser crates ctcore,
ctmir and ctasm excluded) whose
return type mentions `Result`, `Error`, `Err` or an alias of one (`type R<T> = Result<T, E>;`
anywhere in the scanned crates, matched as a whole word), and whether its ensures call an allowed
spec fn: a `spec fn` (any crate, crypto/src included) named `allowed_*err`, `allowed_*err_from` or `*_allowed_err`,
written `NAME(`. Fns without the clause must be listed in the baseline, one
`crate::module::[Type[ as Trait]::]fn` per line (`#` comments allowed). Fails if:
  - an unannotated fn is not in the baseline;
  - a baseline line names a fn that now carries the clause, or no longer exists, or is duplicated;
  - the baseline has more than MAX_BASELINE lines (lower the constant in the commit that deletes
    lines), or (--old-baseline FILE, the baseline at the merge-base with main) a line absent from FILE;
  - an error fn of a non-Result shape carries no clause, or any error fn's clause is not in the error's form;
  - an allowed spec fn body (found as fns() finds it, so a `{` in a decreases clause is not the
    body) is literally `true` (parentheses and braces stripped), a match with
    all arms `true`, or a match with a `_` or `Err(..)` arm that is `true`; or a top-level disjunct that is `true`
    or `X == X`; or has no body;
  - an allowed spec fn has no non-vacuity witness (rule 5): a `proof fn lemma_NAME_rejects` in the predicate's own file
    whose ensures (after `ensures`, comment- and string-stripped) contain `!NAME(`, so at least one instance is proved
    refused; a `NAME_from` predicate is covered by the witness of `NAME` in the same file, the predicate it is the
    recursive step of (quic's `allowed_tp_err_from` under `allowed_tp_err`). This is a name check: Verus proves the
    lemma, and what instance it picks is the reviewer's;
  - a `use .. as ..` renames Result, an Err/Error name or an alias (not resolved: refused);
  - no verus! block, no error-returning fn, a `verus!(..)`/`verus![..]` block, or an fn whose
    signature this parser cannot split (fail closed).
`--count` prints the number of fn items examined (exec, spec and proof); scripts/acceptance.sh
compares it with an independent awk count.

Parser limits (a line-based scan of comment- and string-stripped text, not a Rust parser): the
`verus!` block, `impl`/`trait`/`mod` scopes and fn bodies are found by brace matching; with
requires/ensures present the body brace is the first `{` that starts a line at the fn line's own
indentation, else (raising if that line is not indented deeper than the fn line, which means the fn body
was read as clause text) the first `{` outside brackets whose line (from the clause keyword) has no
match/if/forall/`=>` and no struct-literal name before it, searched only up to the next fn item;
anything else raises. A fn is named by its crate, file module path, enclosing impl/trait/mod names
(`Type as Trait` for a trait impl) and its own name; two fns with one path count as one (annotated
only if all carry the clause). A trait impl's fn carries the clause when its trait declaration (`Trait::fn`, outside
any impl) does: Verus holds the impl to the declaration's ensures. Besides Result-like returns, three non-Result shapes are error paths (audit F6, QT-2;
see "Error shapes" below): a stop `bool` that closes the connection, an `Option<u64>` error code and a `u64` code
mapping; each must carry the clause in the error's form (an allowed call conditioned on the error, its code an
argument), not merely name a predicate. Out of scope: fns outside `verus!`, macro-generated fns, `Option`/`None`
returns that carry no error-code constant (the wire/h3/quic parsers' "not yet"), and `close(..)` calls in
()-returning fns. The clause check is a pattern scan, not a proof that the clause is meaningful (that is the
non-vacuity witnesses' proofs, whose presence this checks by name).
"""
import os, re, subprocess, sys

ANALYSERS = ('ctcore', 'ctmir', 'ctasm')
MAX_BASELINE = 42  # lower this in the commit that deletes baseline lines
ERR_SUBSTR = ['Result', 'Error', 'Err']
ALLOWED_NAME = re.compile(r'^(?:allowed_\w*err(?:_from)?|\w+_allowed_err)$')
CLAUSE = re.compile(r'\b(requires|ensures|recommends|decreases|opens_invariants|no_unwind|returns)\b')
NEXTFN = re.compile(r'(?<![A-Za-z0-9_])fn\s+\w+')
WITNESS = re.compile(r'(?<![A-Za-z0-9_])proof\s+fn\s+(lemma_\w+_rejects)\b')


def strip(s):
    """Blank comments, strings and char literals, keeping every offset and newline."""
    out, i, n = [], 0, len(s)
    while i < n:
        c = s[i]
        if s.startswith('//', i):
            j = s.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j
        elif s.startswith('/*', i):
            d, j = 1, i + 2
            while j < n and d:
                if s.startswith('/*', j): d += 1; j += 2
                elif s.startswith('*/', j): d -= 1; j += 2
                else: j += 1
            out.append(re.sub(r'[^\n]', ' ', s[i:j])); i = j
        elif c == '"' or (c == 'r' and re.match(r'r#*"', s[i:i + 8])):
            if c == 'r':
                h = len(re.match(r'r(#*)"', s[i:]).group(1)); end = '"' + '#' * h; j = s.find(end, i + 2 + h)
                j = n if j < 0 else j + len(end)
            else:
                j = i + 1
                while j < n and s[j] != '"':
                    j += 2 if s[j] == '\\' else 1
                j += 1
            out.append(re.sub(r'[^\n]', ' ', s[i:j])); i = j
        elif c == "'" and re.match(r"'(\\.[^']*|[^\\'])'", s[i:i + 12]):
            j = i + len(re.match(r"'(\\.[^']*|[^\\'])'", s[i:i + 12]).group(0))
            out.append(' ' * (j - i)); i = j
        else:
            out.append(c); i += 1
    return ''.join(out)


def match_brace(s, i):
    """Index just past the `}` matching the `{` at i, or -1."""
    d = 0
    for j in range(i, len(s)):
        if s[j] == '{': d += 1
        elif s[j] == '}':
            d -= 1
            if d == 0: return j + 1
    return -1


def match_paren(s, i):
    d = 0
    for j in range(i, len(s)):
        if s[j] in '([': d += 1
        elif s[j] in ')]':
            d -= 1
            if d == 0: return j + 1
    return -1


def top_semi(s, a, b):
    """Index of the first `;` in s[a:b] outside brackets, or -1."""
    d = 0
    for j in range(a, b):
        if s[j] in '([{': d += 1
        elif s[j] in ')]}': d -= 1
        elif s[j] == ';' and d == 0: return j
    return -1


def scopes(s, lo, hi):
    """(start, end, name) of every impl/trait/mod item in s[lo:hi]."""
    out = []
    for m in re.finditer(r'(?<![A-Za-z0-9_])(impl|trait|mod)\b([^{};]*)\{', s[lo:hi]):
        kind, head = m.group(1), m.group(2)
        a = lo + m.end() - 1
        b = match_brace(s, a)
        if kind == 'impl':
            if head.lstrip().startswith('<'):
                head = re.sub(r'^\s*<[^{}]*?>(?=\s*[A-Za-z(&\[])', '', head, count=1)
            head = head.split(' where ')[0]
            def nm(t): return re.sub(r'<.*', '', t.strip()).strip().split('::')[-1] or 'impl'
            if ' for ' in head:
                tr, ty = head.split(' for ', 1)
                name = f'{nm(ty)} as {nm(tr)}'
            else:
                name = nm(head)
        else:
            name = re.match(r'\s*(\w+)', head).group(1)
        out.append((a, b, name))
    return out


def body_brace(s, c0, limit, indent, fn_ls):
    """(index of the body `{` or of the `;` ending a bodyless declaration, bodyless), searching s[c0:limit]."""
    for lm in re.finditer(r'(?m)^([ \t]*)\{', s[c0:limit]):
        if len(lm.group(1)) == indent:
            return s.find('{', c0 + lm.start()), False
    d = bd = 0
    for j in range(c0, limit):
        ch = s[j]
        if ch in '([': d += 1
        elif ch in ')]': d -= 1
        elif ch == ';' and d == 0 and bd == 0: return j, True
        elif ch == '{':
            if d == 0 and bd == 0:
                ls = s.rfind('\n', 0, j) + 1
                before = s[max(ls, c0):j]
                if (not re.search(r'\b(match|if|else|forall|exists|let)\b|(?<!=)=>', before)
                        and not re.match(r'\s*(\w+\s*:(?!:)|\.\.)', s[j + 1:j + 80])
                        and not (re.match(r'\s*\}', s[j + 1:j + 80]) and re.search(r'[A-Z][A-Za-z0-9_]*\s*$', before))):
                    line = s[ls:s.find('\n', j) if s.find('\n', j) >= 0 else len(s)]
                    if ls != fn_ls and len(line) - len(line.lstrip(' \t')) <= indent:
                        raise ValueError('the body brace is on a line not indented under the fn (the fn body was probably read as clause text)')
                    return j, False
            bd += 1
        elif ch == '}': bd -= 1
    return None, False


def sig_end(s, k, name_end, hi, path, name):
    """(index past the parameter list, start of the first clause keyword or None, index of the body `{` or of
    the `;` ending a bodyless declaration, bodyless) for the fn whose `fn` token is at k; raise on a split failure."""
    ls = s.rfind('\n', 0, k) + 1
    p = s.find('(', name_end, hi)
    if p < 0: raise ValueError(f'{path}: fn {name}: no parameter list')
    q = match_paren(s, p)
    if q < 0: raise ValueError(f'{path}: fn {name}: unbalanced parameter list')
    indent = len(s[ls:]) - len(s[ls:].lstrip(' \t'))
    nxt = NEXTFN.search(s, q, hi)
    limit = nxt.start() if nxt else hi
    c = CLAUSE.search(s, q, limit)
    if c and s.find('{', q, c.start()) < 0 and top_semi(s, q, c.start()) < 0:
        try:
            end, bodyless = body_brace(s, c.start(), limit, indent, ls)
        except ValueError as e:
            raise ValueError(f'{path}: fn {name}: {e}')
        if end is None: raise ValueError(f'{path}: fn {name}: cannot find the end of the signature')
        return q, c.start(), end, bodyless
    else:
        j, d = q, 0
        while j < limit and not (s[j] in '{;' and d == 0):
            if s[j] in '(<[': d += 1
            elif s[j] in ')]': d -= 1
            elif s[j] == '>' and s[j - 1] != '-': d -= 1
            j += 1
        if j >= limit: raise ValueError(f'{path}: fn {name}: cannot find the end of the signature')
        return q, None, j, s[j] == ';'


def fns(s, lo, hi, path):
    """All fn items in s[lo:hi] as (path, ret, clauses, is_exec, offset of `fn`); raise on a split failure."""
    sc = scopes(s, lo, hi)
    pos = lo
    res = []
    while True:
        m = NEXTFN.search(s, pos, hi)
        if not m: break
        name = re.match(r'fn\s+(\w+)', m.group(0)).group(1)
        k = m.start()
        b = max(s.rfind(';', lo, k), s.rfind('}', lo, k), s.rfind('{', lo, k), s.rfind(']', lo, k))
        mods = s[b + 1:k].split()
        pos = m.end()
        q, c, end, bodyless = sig_end(s, k, m.end(), hi, path, name)
        if c is not None:
            sig_head, clauses = s[q:c], s[c:end]
        else:
            sig_head, clauses = s[q:end], ''
        if NEXTFN.search(clauses): raise ValueError(f'{path}: fn {name}: the signature scan overran into another fn')
        rm = re.match(r'\s*->\s*(.*)', sig_head, re.S)
        ret = ' '.join(rm.group(1).split()) if rm else ''
        pos = end + 1  # nested fns in a body are examined too
        names = [n for a, bb, n in sc if a < k < bb]
        res.append(('::'.join([path] + names + [name]), ret, clauses, not ('spec' in mods or 'proof' in mods or any(t.startswith('spec(') for t in mods)), k))
    return res


def all_rs_files(root):
    """(crate, path relative to the crate, full path, under src/) for every .rs file under crates/ (target/ skipped)."""
    for crate in sorted(os.listdir(os.path.join(root, 'crates'))):
        src = os.path.join(root, 'crates', crate)
        for dp, dn, fs in os.walk(src):
            dn[:] = sorted(d for d in dn if d != 'target')
            for f in sorted(fs):
                if f.endswith('.rs'):
                    full = os.path.join(dp, f)
                    rel = os.path.relpath(full, src)
                    yield crate, rel, full, rel.split(os.sep)[0] == 'src'


def rs_files(root):
    """The crates' own sources, crates/<crate>/src/**.rs: tests/, examples/, benches/ and build scripts are not the
    verified code, and a name defined there (an untracked example's or a test's `const A`) must not reach what the gates
    read (RCA 2026-11-13-gate-scan-scope). scan() refuses a verus! block outside src/, so none goes unscanned."""
    for crate, rel, full, in_src in all_rs_files(root):
        if in_src:
            yield crate, rel, full


def scan(root):
    """(exec fns {path: [(ret, ensures)]}, allowed spec fns [(path, name, body)], aliases, blocks, examined, fn sites, allowed sites)."""
    found, allowed, aliases, nblocks, examined = {}, [], {}, 0, 0
    sites, apos = [], []  # every fn in a scanned verus! block (file, offset of `fn`, path, clauses, is_exec); allowed spec fns (file, offset, name)
    texts = []
    for crate, rel, full, in_src in all_rs_files(root):
        if not in_src and re.search(r'(?<![A-Za-z0-9_])verus!', strip(open(full, encoding='utf-8').read())):
            raise ValueError(f'{full}: a verus! block outside src/ is not scanned')
    for crate, rel, full in rs_files(root):
        s = strip(open(full, encoding='utf-8').read())
        texts.append((crate, rel, full, s))
        for m in re.finditer(r'(?<![A-Za-z0-9_])type\s+(\w+)', s):
            j = m.end()
            while s[j:j + 1].isspace(): j += 1
            if s[j:j + 1] == '<':
                dd = 0
                while j < len(s):
                    dd += (s[j] == '<') - (s[j] == '>' and s[j - 1] != '-')
                    j += 1
                    if dd == 0: break
            while s[j:j + 1].isspace(): j += 1
            if s[j:j + 1] != '=': continue  # an associated type declaration
            e = s.find(';', j)
            if e < 0: raise ValueError(f'{full}: type {m.group(1)}: no `;`')
            aliases[m.group(1)] = s[j + 1:e]
        for sm in re.finditer(r'(?<![A-Za-z0-9_])spec(?:\(\w+\))?\s+fn\s+(\w+)', s):
            if not ALLOWED_NAME.match(sm.group(1)): continue
            # the body brace as fns() finds it: a `{` in a decreases clause is not the body
            _, _, e, bodyless = sig_end(s, s.rfind('fn', sm.start(), sm.end()), sm.end(), len(s), full, sm.group(1))
            if bodyless: raise ValueError(f'{full}: spec fn {sm.group(1)} has no body')
            k = match_brace(s, e)
            if k < 0: raise ValueError(f'{full}: spec fn {sm.group(1)}: unbalanced body')
            allowed.append((f'{crate}/{rel}', sm.group(1), s[e + 1:k - 1]))
            apos.append((full, sm.start(), sm.group(1)))
    ere0, _ = error_re(aliases)
    for crate, rel, full, s in texts:
        # a `use .. Result as X;` rename hides an error type: fail closed rather than resolve it
        for u in re.finditer(r'(?<![A-Za-z0-9_])use\b([^;]*);', s):
            for r in re.finditer(r'([A-Za-z0-9_]+)\s+as\s+[A-Za-z0-9_]+', u.group(1)):
                if ere0.search(r.group(1)): raise ValueError(f'{full}: `use {r.group(0)}` renames an error type or alias')
    for crate, rel, full, s in texts:
        if crate == 'crypto' and rel.startswith('src' + os.sep): continue
        if crate in ANALYSERS: continue
        if re.search(r'(?<![A-Za-z0-9_])verus!\s*[(\[]', s): raise ValueError(f'{full}: a verus!(..) or verus![..] block is not scanned')
        parts = rel[:-3].split(os.sep)
        if parts[0] == 'src': parts = parts[1:]
        if parts and parts[-1] in ('lib', 'mod', 'main'): parts = parts[:-1]
        path = '::'.join([crate] + parts)
        for m in re.finditer(r'(?<![A-Za-z0-9_])verus!\s*\{', s):
            a = m.end() - 1
            b = match_brace(s, a)
            if b < 0: raise ValueError(f'{full}: unbalanced verus! block')
            nblocks += 1
            for p, ret, cl, ex, k in fns(s, a + 1, b - 1, path):
                examined += 1
                sites.append((full, k, p, cl, ex))
                if ex:
                    nm = p.split('::')[-1]
                    _, _, e, bodyless = sig_end(s, k, s.find(nm, k) + len(nm), b - 1, full, nm)
                    found.setdefault(p, []).append((ret, cl, '' if bodyless else s[e:match_brace(s, e)]))
    return found, allowed, aliases, nblocks, examined, sites, apos


def witnesses(root):
    """{(crate/file, lemma name): (its ensures text, bodyless)} for every `proof fn lemma_*_rejects` in the crates' sources
    (stripped text, so a commented-out lemma is not one)."""
    out = {}
    for crate, rel, full in rs_files(root):
        s = strip(open(full, encoding='utf-8').read())
        for m in WITNESS.finditer(s):
            _, c, e, bodyless = sig_end(s, s.rfind('fn', m.start(), m.start(1)), m.end(1), len(s), full, m.group(1))
            cl = s[c:e] if c is not None else ''
            en = re.search(r'\bensures\b', cl)
            out[(f'{crate}/{rel}', m.group(1))] = (cl[en.end():] if en else '', bodyless)
    return out


def error_re(aliases):
    names = {n for n, rhs in aliases.items() if any(t in rhs for t in ERR_SUBSTR)}
    while True:  # an alias of an error alias
        more = {n for n, rhs in aliases.items() if n not in names and any(re.search(r'\b%s\b' % re.escape(x), rhs) for x in names)}
        if not more: break
        names |= more
    pat = '|'.join(ERR_SUBSTR + [r'\b%s\b' % re.escape(n) for n in sorted(names)])
    return re.compile(pat), sorted(names)


def split_top(t):
    """Split t at commas outside brackets."""
    out, d, cur = [], 0, ''
    for ch in t:
        if ch in '([{': d += 1
        elif ch in ')]}': d -= 1
        if ch == ',' and d == 0: out.append(cur); cur = ''
        else: cur += ch
    return out + [cur]


def vacuous(body):
    b = ' '.join(body.split())
    while True:  # strip enclosing () and {}
        m = re.match(r'^[({]\s*(.*?)\s*[)}]$', b)
        if not m or match_paren(b.replace('{', '(').replace('}', ')'), 0) != len(b): break
        b = m.group(1)
    if b == 'true': return True
    m = re.match(r'^match [^{]*\{(.*)\}$', b)
    if m:
        arms = [x.strip() for x in split_top(m.group(1)) if x.strip()]
        if arms and all(re.search(r'=>\s*true$', x) for x in arms): return True
        # a catch-all or Err arm that is true covers the whole error side
        return any(re.match(r'^(_|Err\s*\(.*\))\s*=>\s*true$', x) for x in arms)
    return False



# ---- Error shapes and the clause's form (audit F6, QT-2) ----
# An error path is a Result-like return (above) or one of three shapes that do not return a Result:
#   stop: a `bool` (or a tuple's first `bool`) whose ensures state `!r ==> ..` about the connection's phase or close
#         (`phase_spec()`, `close_spec()`, or the view's `v_phase_spec()`, `v_close_spec()`): false means the connection
#         stopped here (quictls's glue);
#   code: an `Option<u64>` (or a tuple's first) whose body returns `Some(K)` for an error-code constant K: Some is the
#         error and K its code (quic's `Streams::check`, h3's `control_header_error`, tls's `pick`);
#   map:  a `u64` whose body returns an error-code constant: a code mapping with an error fallback (`wire_code`).
# An error-code constant is a `const` of a crate's src/codes.rs whose name says it is one (CODE_NAME); frame, stream
# and setting types are not.
# The clause must have the error's form, not merely name a predicate: some ensures conjunct holds an allowed call that
# is not negated, not inside another fn's arguments, not in an implication's antecedent, not in a disjunction with
# anything but other allowed calls, not under `exists`, and not in a block's `let`; and is conditioned on the error:
# its antecedents (implications, an iff's other side, a match arm's pattern) name the error (result: `r matches
# Err(c)`, `r is Err`, an `Err(c) =>` arm; stop: `!r`; code: `r matches Some(c)`, a `Some(c) =>` arm), or there is no
# antecedent at all (the clause holds whatever the result). An antecedent naming the success side (`r is Ok`,
# `r matches Ok(..)`, `r is None`) is the wrong polarity. A bound code `c` must be an argument of the allowed call;
# `r is Err` without a binding pins nothing unless the error type is `()`, the call reads `r->Err_0`, or another
# conjunct pins the value (`r == Err(..)`). A map's call must read its result. Limits: a pattern scan of the stripped
# clause text, not a Rust parser; `if`/`else` branches around a call are not credited.
# A stop is recognised by its own ensures (`!r ==> ..phase_spec()/close_spec()..`): a stop fn that drops that ensures
# together with its clause is not an error fn here; its callers' proofs, which need the stop's phase, are the catch.
CODE_NAME = re.compile(r'ERROR|VIOLATION|EXCEEDED|REFUSED|INVALID_TOKEN|LIMIT_REACHED|NO_VIABLE_PATH|^ALERT_|^QPACK_|^H3_(?!ALPN$)')


def error_codes(root):
    """The error-code constants of every crate's src/codes.rs."""
    out = set()
    for crate in sorted(os.listdir(os.path.join(root, 'crates'))):
        f = os.path.join(root, 'crates', crate, 'src', 'codes.rs')
        if os.path.isfile(f):
            out |= {n for n in re.findall(r'\bconst\s+([A-Z][A-Z0-9_]*)\s*:', strip(open(f, encoding='utf-8').read())) if CODE_NAME.search(n)}
    return out


def mask(t):
    """t with turbofish arguments (`::<..>`) and quantifier or closure binders (`forall|..|`, `(|v| ..`) blanked, keeping
    every offset, so their commas and brackets do not split the clause."""
    t = list(t)
    s = ''.join(t)
    for m in re.finditer(r'::<', s):
        d, j = 0, m.end() - 1
        while j < len(s):
            d += (s[j] == '<') - (s[j] == '>')
            if d == 0: break
            j += 1
        for x in range(m.end(), min(j, len(s))): t[x] = ' '
    s = ''.join(t)
    for m in re.finditer(r'(?:\b(?:forall|exists|choose)\s*|[(,]\s*)\|(?!\|)', s):
        j = s.find('|', m.end())
        if j < 0: break
        for x in range(m.end(), j): t[x] = ' '
    return ''.join(t)


def depth0(seg, pat):
    """Offsets of the matches of pat in seg outside brackets."""
    d, out, ok = 0, [], []
    for ch in seg:
        ok.append(d == 0)
        if ch in '([{': d += 1
        elif ch in ')]}': d -= 1
    return [m for m in re.finditer(pat, seg) if ok[m.start()]]


def conjuncts(ens):
    """The ensures clause's comma-separated conjuncts, as (masked text, offset in ens)."""
    t = mask(ens)
    out, a = [], 0
    for m in depth0(t, r','):
        out.append((t[a:m.start()], a)); a = m.end()
    out.append((t[a:], a))
    return out


IMPL = r'<==>|==>'
ARROW = r'(?<![=<])=>'


def call_ctx(c, p, call):
    """The context of the allowed call at c[p]: (antecedents [(kind, text, scrutinee)], arguments text), or None when
    the call does not count (negated, an argument, in an antecedent, beside a non-allowed disjunct, under exists, ..)."""
    st = []
    for j, ch in enumerate(c[:p]):
        if ch in '([{': st.append(j)
        elif ch in ')]}': st.pop()
    levels = [(0, len(c), None)] + [(o + 1, match_paren(c.replace('{', '(').replace('}', ')'), o) - 1, o) for o in st]
    ante = []
    for idx, (a, b, o) in enumerate(levels):
        seg, q = c[a:b], p - a
        kind = 'top'
        if o is not None:
            prev = c[o - 1] if o > 0 else ' '
            if c[o] == '(' and (prev.isalnum() or prev in '_]' or (prev == '>' and c[o - 2:o] != '=>')): return None
            if c[o] == '[': return None
            if c[:o].rstrip().endswith('!'): return None
            if c[o] == '{':
                outer = levels[idx - 1]
                head = c[outer[0]:o]
                mm = re.search(r'\bmatch\b([^{};]*)$', head)
                if mm: kind = 'match'; scrut = mm.group(1)
                elif re.search(r'\b(if|else)\b[^{};]*$', head): return None
                else: kind = 'block'
        if kind == 'block':
            ps = depth0(seg, r';')
            if ps and q < ps[-1].end(): return None
            if ps: seg, q, a = seg[ps[-1].end():], q - ps[-1].end(), a + ps[-1].end()
        if kind == 'match':
            cuts = [0] + [m.end() for m in depth0(seg, r',')] + [len(seg)]
            k = max(i for i in range(len(cuts) - 1) if cuts[i] <= q)
            arm = seg[cuts[k]:cuts[k + 1]]
            ar = depth0(arm, ARROW)
            if not ar or q - cuts[k] < ar[0].end(): return None
            ante.append(('arm', arm[:ar[0].start()], scrut))
            seg, q = arm[ar[0].end():], q - cuts[k] - ar[0].end()
        lead = re.match(r'\s*(?:(forall|exists)\s*\|[^|]*\|\s*)?(?:#!?\[[^\]]*\]\s*)*', seg)
        if lead.group(1) == 'exists' and q >= lead.end(): return None
        ops = depth0(seg, IMPL)
        iff = [m for m in ops if m.group(0) == '<==>']
        if iff:
            m = iff[0]
            ante.append(('iff', seg[m.end():] if q < m.start() else seg[:m.start()], None))
        elif ops:
            if q < ops[-1].end(): return None
            for i, m in enumerate(ops):
                ante.append(('impl', seg[(ops[i - 1].end() if i else 0):m.start()], None))
            seg, q = seg[ops[-1].end():], q - ops[-1].end()
        dis = depth0(seg, r'\|\|\|?')
        if dis:
            cuts = [0] + [m.end() for m in dis] + [len(seg)]
            for i in range(len(cuts) - 1):
                piece = seg[cuts[i]:cuts[i + 1]].strip().rstrip('|').strip()
                if piece and not call.search(piece): return None
    if re.search(r'!\s*$', c[:p]): return None
    q = c.find('(', p)
    return ante, c[q:match_paren(c, q)]


def clause_ok(ens, kind, rname, ret, call):
    """Whether the ensures text ens carries the clause in the error shape's form (see above)."""
    if not call: return False
    R = re.escape(rname)
    whole = mask(ens)
    for cj, _ in conjuncts(ens):
        for m in call.finditer(cj):
            ctx = call_ctx(cj, m.start(), call)
            if ctx is None: continue
            ante, args = ctx
            if not ante:
                # whatever the result; a map's clause is about the code it returns, so it must read it
                if kind != 'map' or re.search(r'\b%s\b' % R, args): return True
                continue
            texts = [t for _, t, _ in ante]
            if kind == 'result':
                if any(re.search(r'\b%s(?:\.\d+)?\s+(?:is\s+Ok\b|matches\s+Ok\b)' % R, t) for t in texts): continue
                binds = [x.group(1) for t in texts for x in re.finditer(r'\b%s(?:\.\d+)?\s+matches\s+Err\s*\(\s*(\w+)\s*\)' % R, t)]
                binds += [re.match(r'\s*Err\s*\(\s*(\w+)\s*\)\s*$', t).group(1) for k, t, sc in ante
                          if k == 'arm' and re.search(r'\b%s\b' % R, sc or '') and re.match(r'\s*Err\s*\(\s*(\w+)\s*\)\s*$', t)]
                bare = any(re.search(r'\b%s(?:\.\d+)?\s+is\s+Err\b' % R, t) for t in texts)
                if binds:
                    if any(re.search(r'\b%s\b' % re.escape(x), args) for x in binds): return True
                elif bare:
                    unit = re.search(r'Result\s*<.*,\s*\(\s*\)\s*,?\s*>', ret)
                    if unit or re.search(r'\b%s(?:\.\d+)?->Err_0\b' % R, args) or re.search(r'\b%s(?:\.\d+)?\s*==\s*Err\b' % R, whole):
                        return True
            elif kind == 'stop':
                if any(re.search(r'!\s*%s\b(?![.\[(])' % R, t) or re.search(r'\b%s\s*==\s*false\b' % R, t) for t in texts): return True
            elif kind == 'code':
                if any(re.search(r'\b%s\s+is\s+None\b' % R, t) for t in texts): continue
                binds = [x.group(1) for t in texts for x in re.finditer(r'\b%s\s+matches\s+Some\s*\(\s*(\w+)\s*\)' % R, t)]
                binds += [re.match(r'\s*Some\s*\(\s*(\w+)\s*\)\s*$', t).group(1) for k, t, sc in ante
                          if k == 'arm' and re.search(r'\b%s\b' % R, sc or '') and re.match(r'\s*Some\s*\(\s*(\w+)\s*\)\s*$', t)]
                if any(re.search(r'\b%s\b' % re.escape(x), args) for x in binds): return True
            elif kind == 'map':
                if re.search(r'\b%s\b' % R, args): return True
    return False


def shape(ret, cl, body, ere, codes):
    """(kind, result name) of an exec fn's error shape, or None: kind result, stop, code or map (see above)."""
    if ere.search(ret):
        m = re.match(r'\(\s*(\w+)\s*:', ret)
        return ('result', m.group(1) if m else '')
    m = re.fullmatch(r'\(\s*(\w+)\s*:\s*(.*)\)', ret, re.S)
    if not m: return None
    n, ty = m.group(1), m.group(2).strip()
    tup = ty.startswith('(')
    first = split_top(ty[1:-1])[0].strip() if tup else ty
    r = n + '.0' if tup else n
    e = re.search(r'\bensures\b', cl)
    ens = cl[e.end():] if e else ''
    if first == 'bool':
        for cj, _ in conjuncts(ens):
            ops = depth0(cj, IMPL)
            if ops and re.search(r'!\s*%s\b(?![.\[(])' % re.escape(r), cj[:ops[0].start()]) and re.search(r'\b(?:v_)?(?:phase_spec|close_spec)\s*\(\s*\)', cj[ops[0].end():]):
                return ('stop', r)
    if codes and re.fullmatch(r'Option\s*<\s*u64\s*>', first) and re.search(r'\bSome\s*\(\s*(?:%s)\s*\)' % '|'.join(sorted(codes)), body):
        return ('code', r)
    if codes and not tup and ty == 'u64' and re.search(r'(?<![A-Za-z0-9_])(?:%s)(?![A-Za-z0-9_])' % '|'.join(sorted(codes)), body):
        return ('map', n)
    return None


def taut(body):
    """A disjunct (top level) that is `true` or `X == X`: the predicate allows everything."""
    b = mask(' '.join(body.split()))
    while True:
        m = re.match(r'^[({]\s*(.*?)\s*[)}]$', b)
        if not m or match_paren(b.replace('{', '(').replace('}', ')'), 0) != len(b): break
        b = m.group(1)
    cuts = [0] + [m.end() for m in depth0(b, r'\|\|\|?')] + [len(b)]
    for i in range(len(cuts) - 1):
        piece = b[cuts[i]:cuts[i + 1]].strip().rstrip('|').strip()
        while True:
            m = re.match(r'^\(\s*(.*?)\s*\)$', piece)
            if not m or match_paren(piece, 0) != len(piece): break
            piece = m.group(1)
        if piece == 'true': return True
        eq = depth0(piece, r'(?<![=!<>])==(?![=>])')
        if len(eq) == 1 and ' '.join(piece[:eq[0].start()].split()) == ' '.join(piece[eq[0].end():].split()): return True
    return False


def pinned_keys(keys):
    """{internal key: pinned key} for the files that pin fns by name (the acceptance baseline, the rfc-quantity allowlist
    and its digests; owner 2026-12-03): a key without the module path, so a fn moved between modules keeps its key.
    A method (an item under a CamelCase type segment) is `crate::Type::..::fn`, a free fn `crate::fn`; names that
    would collide this way (two such keys from different modules) keep their module path."""
    def short(k):
        segs = k.split('::')
        i = next((j for j in range(1, len(segs)) if segs[j][:1].isupper()), None)
        return '::'.join([segs[0]] + segs[i:]) if i is not None else segs[0] + '::' + segs[-1]
    ks = set(keys)
    sh = {k: short(k) for k in ks}
    n = {}
    for v in sh.values(): n[v] = n.get(v, 0) + 1
    return {k: (v if n[v] == 1 else k) for k, v in sh.items()}


def main(argv):
    root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
    base = old = None
    count = False
    while argv:
        if argv[0] == '--root': root = argv[1]; argv = argv[2:]
        elif argv[0] == '--baseline': base = argv[1]; argv = argv[2:]
        elif argv[0] == '--old-baseline': old = argv[1]; argv = argv[2:]
        elif argv[0] == '--count': count = True; argv = argv[1:]
        else: print(f'acceptance: unknown argument {argv[0]}', file=sys.stderr); return 1
    base = base or os.path.join(root, 'tools', 'acceptance-baseline.txt')
    try:
        found, allowed, aliases, nblocks, examined, _, _ = scan(root)
    except (ValueError, OSError) as e:
        print(f'acceptance: cannot parse: {e}', file=sys.stderr); return 1
    if count: print(examined); return 0
    if nblocks == 0: print('acceptance: no verus! block under crates/', file=sys.stderr); return 1
    ere, anames = error_re(aliases)
    names = {n for _, n, _ in allowed}
    call = re.compile(r'(?<![A-Za-z0-9_.])(?:%s)\s*\(' % '|'.join(map(re.escape, sorted(names)))) if names else None
    codes = error_codes(root)
    shapes = {p: [(shape(r, cl, bd, ere, codes), r, cl) for r, cl, bd in v] for p, v in found.items()}
    err = {p: v for p, v in shapes.items() if any(sh for sh, _, _ in v)}
    if not err: print('acceptance: no error-returning fn found', file=sys.stderr); return 1
    def carries_one(sh, r, cl):
        e = re.search(r'\bensures\b', cl)
        return bool(e) and clause_ok(cl[e.end():], sh[0], sh[1], r, call)
    carries = {p for p, v in err.items() if all(carries_one(sh, r, cl) for sh, r, cl in v if sh)}
    # A trait impl's fn (`T as Tr::f`) is held by Verus to its trait declaration's ensures, so it carries the clause
    # when every declaration `..::Tr::f` (outside an impl) does (CONN-IMPL: Connection's inherent `stream_write` makes
    # a restated impl ensures resolve to the inherent fn).
    def decls(p):
        m = re.search(r' as ([A-Za-z0-9_]+)::([A-Za-z0-9_]+)$', p)
        if not m: return []
        suf = '::%s::%s' % m.groups()
        return [q for q in found if q.endswith(suf) and ' as ' not in q]
    carries |= {p for p in err if p not in carries and decls(p) and all(q in carries for q in decls(p))}
    # compared on path-independent keys (pinned_keys)
    pk = pinned_keys(found)
    found = {pk[p]: v for p, v in found.items()}
    err = {pk[p]: v for p, v in err.items()}
    carries = {pk[p] for p in carries}
    if not os.path.isfile(base): print(f'acceptance: no baseline {base}', file=sys.stderr); return 1
    raw = [l.strip().split(' split-of ') for l in open(base, encoding='utf-8') if l.strip() and not l.lstrip().startswith('#')]
    fail = []
    # `KEY split-of PARENT`: a fn split out of a baselined fn carries the same gap (coordinator, 2026-12-03); it counts
    # with its parent against MAX_BASELINE and against the merge-base baseline (a key may hold spaces: `T as Tr::f`)
    split = {t[0]: t[1] for t in raw if len(t) == 2}
    for t in raw:
        if len(t) > 2: fail.append(f'baseline line with two ` split-of `: {" split-of ".join(t)}')
    bl = [t[0] for t in raw]
    # A parent that is no longer a fn of this tree (deleted, its split kept the gap) may be absent from the baseline:
    # its split then counts in its place against MAX_BASELINE, and the merge-base check below still anchors it to the
    # parent's old line (coordinator, 2026-12-13, QC-6b).
    gone = {k for k, par in split.items() if par not in bl and par not in found}
    for k, par in sorted(split.items()):
        if par not in bl and k not in gone: fail.append(f'split baseline line {k}: its parent {par} is not a baseline line')
    for p in sorted(set(err) - carries - set(bl)): fail.append(f'new error-returning fn without an allowed_ ensures clause (add the clause; the baseline only shrinks): {p}')
    for p in sorted(set(bl)):
        if p not in found: fail.append(f'stale baseline line, no such fn: {p}')
        elif p not in err: fail.append(f'stale baseline line, fn no longer returns an error type: {p}')
        elif p in carries: fail.append(f'stale baseline line, fn now carries the clause (delete the line): {p}')
    if len(bl) != len(set(bl)): fail.append('duplicate baseline lines')
    if len(bl) - len(split) + len(gone) > MAX_BASELINE: fail.append(f'baseline has {len(bl)} lines, more than MAX_BASELINE = {MAX_BASELINE} (the baseline only shrinks)')
    if old is not None:
        # the merge-base's lines read on path-independent keys: an old `crate::module::..` line is the key it shortens to
        # when that key names a fn of this tree
        cur = set(pk.values())
        def norm_old(l):
            k = l.split(' split-of ')[0]
            segs = k.split('::'); i = next((j for j in range(1, len(segs)) if segs[j][:1].isupper()), None)
            sh = '::'.join([segs[0]] + segs[i:]) if i is not None else segs[0] + '::' + segs[-1]
            return sh if sh in cur or sh in gone_par else k
        gone_par = {split[k] for k in gone}
        ob = {norm_old(l.strip()) for l in open(old, encoding='utf-8') if l.strip() and not l.lstrip().startswith('#')}
        def root_of(k):  # a split of a split counts with the first parent (step_held_b -> step_held -> step)
            seen = set()
            while k in split and k not in seen: seen.add(k); k = split[k]
            return k
        for p in sorted(set(bl) - ob - {k for k in split if root_of(k) in ob}): fail.append(f'baseline line not in the merge-base baseline (the baseline only shrinks): {p}')
    for path, name, body in allowed:
        if vacuous(body) or taut(body): fail.append(f'vacuous allowed spec fn (body true, a match with all arms true, or a catch-all/Err arm true): {path}::{name}')
    try:
        wit = witnesses(root)
    except (ValueError, OSError) as e:
        print(f'acceptance: cannot parse: {e}', file=sys.stderr); return 1
    preds = {(path, name) for path, name, _ in allowed}
    for path, name, _ in allowed:
        if name.endswith('_from') and (path, name[:-5]) in preds: continue  # covered by its base predicate's witness
        w = wit.get((path, f'lemma_{name}_rejects'))
        if w is None:
            fail.append(f'allowed spec fn without a non-vacuity witness (rule 5: add `proof fn lemma_{name}_rejects` in its file, ensuring `!{name}(..)` of an instance): {path}::{name}')
        elif w[1] or not re.search(r'!\s*%s\s*\(' % re.escape(name), w[0]):
            fail.append(f'non-vacuity witness without a refused instance (its ensures must contain `!{name}(..)`): {path}::lemma_{name}_rejects')
    for f in fail: print(f'acceptance: {f}', file=sys.stderr)
    if fail: return 1
    print(f'acceptance: {len(carries)}/{len(err)} error-returning fns carry allowed_ clauses')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
