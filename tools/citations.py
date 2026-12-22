# citations.py: the citation gate (C1: an RFC-derived rule or close code with no RFC citation). Run as python3 -I.
#   cite ROOT        every allowed_*err / *_allowed_err spec fn and every exec fn that pins a close code carries, in the
#                    contiguous comment block above it (doc comment and attributes included), a
#                    `//= https://www.rfc-editor.org/rfc/rfcN#section` line, no `type=exception` one, followed by a `//#`
#                    quote that states a rule on failure: a BCP 14 keyword, an error code's name, or a word of RULE below
#                    (aud-s1: any pair used to pass). The quote text is checked against the RFC by scripts/check-quotes.sh;
#                    whether it is the rule this fn implements is review's to judge.
#                    An allowed_* predicate of shell::host alone (start-up, which no RFC covers) may instead carry a comment
#                    line `POSIX.1 CALL: why` or `Linux CALL(N): why`, by rfc_quantity.py's pattern and list of calls. Its own
#                    code must name that call (`Call::X`); one whose code names no call of the list (it reaches them through the
#                    fns it uses) may cite any of the list, since rfc_quantity.py checks that tie on the same roots.
#   closes ROOT TSV  every exec fn that pins a close code is the fn column (crate module fn) of some row of TSV.
# A close-code fn is an exec fn (tools/acceptance.py's scanner) whose ensures contain `close_spec() == Some((app, code, reason))`
# with anything but a bare parameter name in `code` (a literal, a codes.rs constant, a call to a mapping spec fn such as
# report_code, cited too, also path-qualified, a field, a method, a name that is not a parameter); a code that is exactly a parameter, or a name bound by a `matches` pattern
# that no other part of the ensures mentions (it echoes the stored code), pins nothing here (callers do). The spelling
# `close_spec() matches Some((app, c, reason)) && .. c == code` pins like the `==` one (aud-F7); a predicate over `c` is an acceptance
# clause (rule 5), whose predicate `cite` reads.
# An exec fn that pins its own code parameter is a close helper (`conn_step_close(..)`, `close_ensures(..)`, `closed_with(..)` and h3's
# `CloseConnection { code }` count), and so is a trait impl's fn of a helper's name that passes its parameter on. Every other
# exec fn that calls a helper closes with a code of its own, whatever its ensures say, so it is a close-code fn too (aud-F7:
# a close with a literal code in the body and no close_spec clause used to be invisible; cat-C6: a parameter's code is pinned at
# every caller). A `sat_*` witness closes no connection. Two helpers of one name with the code at different positions are an error.
# Fails closed: no allowed predicate, no close-code fn, no codes.rs constant or an unreadable input is an error.
import importlib.util
import itertools
import os
import re
import sys


def die(msg):
    print('citations: ' + msg, file=sys.stderr)
    sys.exit(1)


def load_acc(name='acceptance'):
    sys.dont_write_bytecode = True  # no tools/__pycache__ in the caller's tree
    spec = importlib.util.spec_from_file_location(name, os.path.join(os.path.dirname(os.path.abspath(__file__)), name + '.py'))
    acc = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(acc)
    return acc


def params(acc, f, off):
    s = acc.strip(open(f, encoding='utf-8').read())
    p = s.find('(', off)
    q = acc.match_paren(s, p) if p >= 0 else -1
    if q < 0:
        die('%s: cannot read the parameter list of the fn at offset %d' % (f, off))
    return {x.split(':', 1)[0].replace('mut ', '').strip() for x in acc.split_top(s[p + 1:q - 1]) if ':' in x}


MATCHES = re.compile(r'close_spec\s*\(\s*\)\s*matches\s+Some\s*\(\s*(?=\()')
CLOSE_REL = re.compile(r'(?<![A-Za-z0-9_])(?:conn_step_close|close_ensures|closed_with)\s*\(|CloseConnection\s*(?=\{)')


def bare(x):
    return x.strip().lstrip('*&').strip()


def body(acc, src, off, name):
    s = src(off[0])
    _, _, e, bodyless = acc.sig_end(s, off[1], s.find(name, off[1]) + len(name), len(s), off[0], name)
    return '' if bodyless else s[e:acc.match_brace(s, e)]


def param_list(acc, s, off):
    p = s.find('(', off)
    return [x.split(':', 1)[0].replace('mut ', '').strip() for x in acc.split_top(s[p + 1:acc.match_paren(s, p) - 1])]


def matched_codes(acc, ens):
    """The right-hand sides `X` of `c == X` (either side) for each `close_spec() matches Some((_, c, _))`, and a constant in c's place."""
    out = []
    for m in MATCHES.finditer(ens):
        q = acc.match_paren(ens, m.end())
        pat = acc.split_top(ens[m.end() + 1:q - 1]) if q > 0 else []
        if len(pat) != 3:
            continue  # a whole-tuple binding (`matches Some(c)`) names no code
        c = bare(pat[1])
        if re.fullmatch(r'(?:\w+::)*[A-Z][A-Z0-9_]*|0x\w+|\d\w*', c):
            out.append(c)
        elif c != '_':
            rest = ens[q:].split(';')[0]
            c = re.escape(c)
            out += [bare(x or y) for x, y in re.findall(
                r'(?<![\w.])\*?%s\s*==\s*([^\s,;)&|]+)|([^\s,;(&|]+)\s*==\s*\*?%s(?![\w(.])' % (c, c), rest)]
    return out


def callers(acc, sites, closes):
    """The exec fns that call a close helper with a code that is not their own pinned parameter: (file, offset, path)."""
    cache = {}
    def src(f):
        if f not in cache:
            cache[f] = acc.strip(open(f, encoding='utf-8').read())
        return cache[f]
    helpers = {}  # name -> position of the code argument (self left out)
    ex = []
    for f, off, path, cl, isex in sites:
        if not isex:
            continue
        name = path.split('::')[-1]
        ps = [x for x in param_list(acc, src(f), off) if x and not re.fullmatch(r"&?\s*('\w+ )?\s*self", x)]
        e = re.search(r'\bensures\b', cl)
        ens = cl[e.start():] if e else ''
        codes = set(matched_codes(acc, ens))
        for m in re.finditer(r'close_spec\s*\(\s*\)\s*==\s*Some\s*\(', ens):
            t = acc.split_top(ens[m.end():acc.match_paren(ens, m.end() - 1) - 1].strip().rstrip(',').strip()[1:-1])
            codes |= {bare(t[1])} if len(t) == 3 else set()
        for m in CLOSE_REL.finditer(ens):
            a = ens[m.end() - 1] == '('
            q = acc.match_paren(ens, m.end() - 1) if a else acc.match_brace(ens, m.end())
            codes |= {bare(x) for x in re.split(r'[,{}]', ens[m.end():q - 1])}
        pinned = [i for i, x in enumerate(ps) if x in codes and x not in ('self', 'app', 'now', 'b', 'reason')]
        if pinned:
            if len(pinned) > 1 or helpers.get(name, pinned[0]) != pinned[0]:
                die('%s: fn %s: cannot tell which argument is the close code' % (f, path))
            helpers[name] = pinned[0]
        ex.append((f, off, path, name, ps, bool(pinned), bool(e)))
    if not helpers:
        die('no close helper found under crates/')
    out, known = [], {(f, p) for f, _, p in closes}
    call = re.compile(r'(?:\.|::)\s*(%s)\s*(?=\()' % '|'.join(map(re.escape, sorted(helpers))))
    for f, off, path, name, ps, ish, ens in ex:
        if name.startswith('sat_') or (f, path) in known:
            continue
        b = body(acc, src, (f, off), name)
        for m in call.finditer(b):
            args = acc.split_top(b[m.end() + 1:acc.match_paren(b, m.end()) - 1])
            i = helpers[m.group(1)] + (1 if b[m.start()] == ':' else 0)  # `T::close(self, code, ..)`
            if i >= len(args):
                die('%s: fn %s: %s(..) has no close code argument' % (f, path, m.group(1)))
            if bare(args[i]) in ps and (ish or not ens and name in helpers):
                continue
            out.append((f, off, path))
            break
    return out


def scan(root):
    """(allowed predicates [(file, line, label)], close-code fns [(file, line, fn path)])"""
    acc = load_acc()
    try:
        _, _, _, _, _, sites, apos = acc.scan(root)
        codes = os.path.join(root, 'crates', 'quic', 'src', 'codes.rs')
        consts = set(re.findall(r'(?<![A-Za-z0-9_])const\s+([A-Z][A-Z0-9_]*)\s*:', acc.strip(open(codes, encoding='utf-8').read())))
    except (ValueError, OSError) as e:
        die('cannot scan crates/: %s' % e)
    if not consts:
        die('no constants found in crates/quic/src/codes.rs')
    line = lambda f, off: open(f, encoding='utf-8').read().count('\n', 0, off) + 1
    preds = [(f, line(f, off), name) for f, off, name in apos]
    if not preds:
        die('no allowed_*err spec fn found under crates/')
    closes, maps = [], set()
    for f, off, path, cl, ex in sites:
        e = re.search(r'\bensures\b', cl)
        if not ex or not e:
            continue
        ens = cl[e.start():]
        for m in re.finditer(r'close_spec\s*\(\s*\)\s*==\s*Some\s*\(', ens):
            j = acc.match_paren(ens, m.end() - 1)
            if j < 0:
                die('%s: fn %s: unbalanced Some(..) after close_spec' % (f, path))
            tup = ens[m.end():j - 1].strip().rstrip(',').strip()
            if not tup.startswith('('):
                continue  # a variable, not a (app, code, reason) tuple
            if acc.match_paren(tup, 0) != len(tup):
                die('%s: fn %s: cannot parse the tuple in close_spec() == Some(..)' % (f, path))
            parts = acc.split_top(tup[1:-1])
            if len(parts) != 3:
                die('%s: fn %s: close_spec() == Some(..) is not an (app, code, reason) tuple' % (f, path))
            code = parts[1]
            calls = set(re.findall(r'(?<![A-Za-z0-9_.])([a-z_][A-Za-z0-9_]*)\s*\(', code))
            # only a code that is exactly one of the fn's own parameters is unpinned (its callers pin it); any other
            # expression (constant, call, field, method, a name bound elsewhere) pins a code: fail closed
            # a name bound by a `matches` pattern (close_info: `r matches Some((a, c, v)) ==> close_spec() == Some((*a, *c, v@))`)
            # echoes what is stored, so it pins nothing unless another part of the ensures mentions it (a comparison, a call)
            pats = re.findall(r'\bmatches\s+[A-Za-z:]*\s*(\((?:[^()]|\([^()]*\))*\))', ens)
            rest = ens[:m.start()] + ens[j:]
            for pat in pats:
                rest = rest.replace(pat, ' ')
            rest = re.sub(r'\*?[a-z_][A-Za-z0-9_]*\s*<=\s*VARINT_MAX\b', ' ', rest)  # the varint range every code obeys pins nothing
            bound = {n for pat in pats for n in re.findall(r'[a-z_][A-Za-z0-9_]*', pat)
                     if not re.search(r'(?<![A-Za-z0-9_])%s(?![A-Za-z0-9_])' % n, rest)}
            if code.strip().lstrip('*&').strip() not in params(acc, f, off) | bound:
                closes.append((f, line(f, off), path))
                maps |= calls
                break
        else:
            own = params(acc, f, off)
            if any(c not in own for c in matched_codes(acc, ens)):
                closes.append((f, line(f, off), path))
    if not closes:
        die('no close-code fn found under crates/')
    closes += [(f, line(f, off), path) for f, off, path in callers(acc, sites, closes)]
    # a spec fn that maps a code to the close code (report_code) is a close-code mapping: cited like the fn that uses it
    for n in sorted(maps):
        hit = [(f, line(f, off), n) for f, off, path, cl, ex in sites if not ex and path.split('::')[-1] == n]
        if not hit:
            die('close code computed by %s(..), which is not a spec fn in a scanned verus! block' % n)
        preds += hit
    return preds, closes


CITE = re.compile(r'^\s*//= https://www\.rfc-editor\.org/rfc/rfc\d+#\S+\s*$')
RULE = re.compile(r'\b(?:MUST|REQUIRED|SHALL|SHOULD|RECOMMENDED|MAY|OPTIONAL|[A-Z][A-Z0-9]*(?:_[A-Z0-9]+)+|errors?|alerts?|malformed)\b')


def block(f, ln):
    lines = open(f, encoding='utf-8').read().split('\n')
    blk, i = [], ln - 2  # the line above the fn's own line
    while i >= 0 and re.match(r'\s*(//|#\[)', lines[i]):
        blk.append(lines[i]); i -= 1
    blk.reverse()
    return blk


def sys_cited(rq, f, ln):
    lines = open(f, encoding='utf-8').read().split('\n')
    end = next((i for i in range(ln - 1, len(lines)) if lines[i] == '}'), len(lines))
    code = '\n'.join(l.split('//')[0] for l in lines[ln - 1:end])
    used = set(re.findall(r'\bCall::([A-Za-z]+)', code)) & set().union(*rq.SYS_CALLS.values())
    for l in block(f, ln):
        m = rq.SYS_REASON.match(re.sub(r'^\s*//[/!]?\s*', '', l))
        calls = m and rq.SYS_CALLS.get(('POSIX.1', m.group(1)) if m.group(1) else ('Linux', m.group(2)))
        if calls and (not used or used & calls):
            return True
    return False


def cited(f, ln):
    blk = block(f, ln)
    for n, l in enumerate(blk):
        if CITE.match(l):
            rest = blk[n + 1:]
            notes = list(itertools.takewhile(lambda x: re.match(r'\s*//= \w+=', x), rest))
            quote = itertools.takewhile(lambda x: re.match(r'\s*//#', x), rest[len(notes):])
            if not any('type=exception' in x for x in notes) and RULE.search(' '.join(x.strip()[3:] for x in quote)):
                return True
    return False


def cite(root):
    preds, closes = scan(root)
    rq, host = load_acc('rfc_quantity'), os.path.join('crates', 'shell', 'src', 'host.rs')
    sysok = {(f, ln) for f, ln, n in preds if os.path.relpath(f, root) == host and n.startswith('allowed_') and sys_cited(rq, f, ln)}
    bad = ['%s:%d: %s has no `//= https://www.rfc-editor.org/rfc/..#..` citation with a `//#` quote of a rule on failure in the comment block above it'
           % (os.path.relpath(f, root), ln, n) for f, ln, n in preds + closes if (f, ln) not in sysok and not cited(f, ln)]
    if bad:
        die('\n'.join(bad))
    print('citations: ok (%d allowed predicates/mapping fns and %d close-code fns, each cited)' % (len(preds), len(closes)))


def rows(root, tsv):
    _, closes = scan(root)
    try:
        t = open(tsv, encoding='utf-8').read()
    except OSError as e:
        die('cannot read %s: %s' % (tsv, e))
    have = {'::'.join(f[1:4]) for f in (l.split('\t') for l in t.split('\n') if l.strip() and not l.startswith('#')) if len(f) > 3}
    # matched on path-independent keys (acceptance.pinned_keys' form, owner 2026-12-03): a row's module may lag a move
    def short(k):
        segs = k.split('::')
        i = next((j for j in range(1, len(segs)) if segs[j][:1].isupper()), None)
        return '::'.join([segs[0]] + segs[i:]) if i is not None else segs[0] + '::' + segs[-1]
    n = {}
    for p in {p for _, _, p in closes}:
        n[short(p)] = n.get(short(p), 0) + 1
    have |= {short(h) for h in have if n.get(short(h), 0) < 2}  # one row cannot name two close-code fns of one name
    bad = ['%s:%d: close-code fn %s has no row in tools/mutants.tsv (crate module fn); add a delete-the-close or wrong-code mutant'
           % (os.path.relpath(f, root), ln, p) for f, ln, p in closes if p not in have and (n[short(p)] > 1 or short(p) not in have)]
    if bad:
        die('\n'.join(bad))
    print('citations: %d close-code fns, each named by a mutant row' % len(closes))


def main(a):
    if a[:1] == ['cite'] and len(a) == 2:
        cite(a[1])
    elif a[:1] == ['closes'] and len(a) == 3:
        rows(a[1], a[2])
    else:
        die('usage: see the header of tools/citations.py')


main(sys.argv[1:])
