"""Unused-proof gate (C30, docs/rca/2026-12-08-lemma-stale-premise.md, 2026-12-22-callers-cycles.md).
Usage: python3 -I tools/proof_callers.py ROOT [--print | --unshipped]

A proof fn nothing uses is checked by Verus only against its own body: when a change elsewhere makes its `requires`
unsatisfiable, it still verifies (vacuously) and nothing notices until a caller arrives (H34F6: `lemma_pend_poll`
required the stream table unchanged across `poll_stream_events`, false since CONN-EVCAP). Verus cannot state "this
requires is satisfiable" in general, so the catch is structural, on the call graph of ROOT/crates/*/src/**.rs:
  1. every `proof fn` is called from outside its own body, or is a non-vacuity witness (exempt by its name alone,
     `*_rejects`), or is listed in tools/proof-uncalled.txt as `KEY<TAB>reason`;
  2. every `proof fn` is reached from a root through calls, `via` and `broadcast use`. Lemmas that only call each other
     each have a caller and are reached from nothing. (`reveal` and `hide` name spec fns, so they reach no proof fn.)
The roots of 2:
  - an exec fn that ships: reached from `main` of crates/*/src/main.rs, crates/*/examples/*.rs or tools/ct-front, by the calls
    the text allows (an unsettled call reaches each fn it may mean, a fn passed as a value counts as called), or a
    method of a trait from outside the workspace (Drop, Clone: called without a name). ROOT without a main: every exec fn;
  - a proof fn cited as closing evidence: in backticks in TRUSTED.md, by `proved:` in docs/requirements.md, by `fn:` in a closed
    row of docs/carryovers.tsv. A name two proof fns have cites neither;
  - a trait's obligation: an impl's proof fn is reached with the trait's declaration, or is a root if the trait is from outside;
  - a spec fn's `via` lemma, a `broadcast use` outside every fn, a `*_rejects` witness, a line of tools/proof-uncalled.txt.
tools/rust_names.py settles which definition each call names (docs/rca/2026-12-22-callers-bare-names.md). A call it cannot settle
counts for no proof fn: the message lists it, and writing the path or the receiver's type settles it. A call of a trait's fn on a
generic type calls the declaration and every impl (an impl has no requires of its own); a call of one impl's fn calls
that impl and the declaration, not the other impls. Fails if:
  - an uncalled proof fn is not listed;
  - a proof fn is reached from no root even with every exec fn a root (a closed group, printed whole: no list excuses it);
  - a proof fn only exec fns that do not ship reach is not named in tools/proof-unshipped.txt (`KEY` a line: found when this check
    came, 2026-12-22, carryover cl-proof-unshipped, reported and not failing), or a line there names one that is reached now, or no proof fn;
  - a `proved:` item of docs/requirements.md names an exec fn that does not ship and is not in tools/proved-unshipped.txt (what is
    proved of code nobody runs says nothing of the server: docs/rca/2026-12-23-proved-of-unshipped-code.md), or a line there names one
    that ships now or that no row cites;
  - a listed key has a caller now, or names no proof fn, or names more than one, or is listed twice, or has no reason;
  - tools/proof-uncalled.txt has more than MAX_UNCALLED lines, or tools/proof-unshipped.txt more than MAX_UNSHIPPED, or
    tools/proved-unshipped.txt more than MAX_PROVED (lower
    it in the commit that deletes lines; raise it only with the lines that need it, for review).
KEY is `crate::name`, or `crate::module::path::name` (`..::Type::name`, `..::<Type as Trait>::name` in an impl) when the
crate has more than one proof fn of that name. Limits (carryover sc-proof-uncalled): cfg attributes are not read; an exec fn
an unsettled call may mean counts as shipped; a `*_rejects` lemma that witnesses no allowed_*err predicate is not
noticed; a citation counts whatever its sentence says. The gate is an unproved script over text and carries no guarantee; it
puts each unused lemma in front of review.
--print lists the uncalled keys (not exempt), --unshipped each proof fn of the last kind under the exec fns that hold it,
the largest group first; both exit 0.

An exec witness (`sat_*`, `sanity_*`) listed in tools/proof-witnesses.txt is a root too: it builds by exec
constructors the values its proofs' requires speak of, which no ghost code can. It must be the only way to some proof.
"""
import glob
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rust_names  # noqa: E402

MAX_UNCALLED = 81  # lower this in the commit that deletes lines
MAX_UNSHIPPED = 10  # the same for tools/proof-unshipped.txt
LIST, HELD = 'tools/proof-uncalled.txt', 'tools/proof-unshipped.txt'
WITNESSES = 'tools/proof-witnesses.txt'
WITNESS = re.compile(r'(?:sat|sanity)_')
MAX_PROVED = 0  # the same for tools/proved-unshipped.txt
PROVED = 'tools/proved-unshipped.txt'
GHOST = re.compile(r'\b(?:spec|uninterp|axiom)\b')


def die(msg):
    print('proof-callers: ' + msg, file=sys.stderr)
    sys.exit(1)


class Graph:
    """The call graph of root's proof and exec fns, by path. key: {KEY: path}, short: {short key: paths}."""
    def __init__(self, root):
        self.root = root
        try:
            self.build(rust_names.Tree(root))
        except rust_names.Fail as e:
            die(str(e))

    def build(self, tree):
        self.tree, self.proofs, self.exec = tree, {}, set()
        for d in tree.defs:
            if d.proof:
                self.proofs.setdefault(d.path, []).append(d)
            elif not GHOST.search(rust_names.MODS.search(d.file.s[max(0, d.pos - 200):d.pos]).group()):
                self.exec.add(d.path)
        if not self.proofs:
            die('no proof fn found under %s/crates' % self.root)
        self.impls, self.decl, outside = {}, {}, set()   # declaration -> impls, impl -> declaration; impls of an outside trait
        for d in tree.defs:
            t = tree.decl(d)
            if t and t is not d:
                self.impls.setdefault(t.path, set()).add(d.path)
                self.decl[d.path] = t.path
            elif not t and d.scope.kind == 'impl' and d.scope.trait_text:
                outside.add(d.path)
        self.called, self.unsettled, self.edges, self.roots = set(), {}, {}, outside & set(self.proofs)
        proofs, names = set(self.proofs), {d.name for ds in self.proofs.values() for d in ds}
        execs = {d.name for d in tree.defs if d.path in self.exec}
        want = lambda n, by: n in names or by is not None and by.path in self.exec
        for c in tree.calls(names | execs, True, want):
            hits = {h.path for h in c.hits}
            by = c.inside[0].path if c.inside else None
            if by in self.exec:   # what may run
                self.edges.setdefault(by, set()).update(hits & self.exec)
            hits &= proofs
            if c.value or not hits:
                continue
            own = {f.path for f in c.inside}
            for h in hits:
                if not c.sure:
                    if h not in own:
                        self.unsettled.setdefault(h, []).append('%s (%s)' % (c.where(), c.why))
                    continue
                to = {h, self.decl.get(h, h)} | (self.impls.get(h, set()) if c.generic else set())
                if h not in own:
                    self.called |= {h, self.decl.get(h, h)} | (to - own)
                if by in self.exec or by in self.proofs:
                    self.edges.setdefault(by, set()).update(to)
                else:   # a spec fn's `via`, or outside every fn
                    self.roots |= to
        self.short = {}
        for p, ds in self.proofs.items():
            self.short.setdefault('%s::%s' % (ds[0].crate, ds[0].name), set()).add(p)
        self.key = {(k if len(ps) == 1 else p): p for k, ps in self.short.items() for p in ps}
        self.of = {p: k for k, p in self.key.items()}
        self.roots |= {p for p in self.proofs if p.endswith('_rejects')} | self.cited()
        self.shipped = self.ships(outside & self.exec)

    def reach(self, start):
        seen, todo = set(start), list(start)
        while todo:
            p = todo.pop()
            for h in (self.edges.get(p, set()) | self.impls.get(p, set())) - seen:
                seen.add(h)
                todo.append(h)
        return seen

    def ships(self, outside):
        """The exec fns that ship: reached from a main."""
        tree, start = self.tree, set()
        mains = [p for g in ('crates/*/src/main.rs', 'crates/*/examples/*.rs', 'tools/ct-front/src/main.rs')
                 for p in sorted(glob.glob(os.path.join(self.root, g)))]
        if not mains:
            return set(self.exec)
        own = {f.rel for f in tree.files}
        for p in mains:
            rel = os.path.relpath(p, self.root)
            if rel in own:   # read as part of its crate
                start |= {d.path for d in tree.defs if d.file.rel == rel and d.path in self.exec}
                continue
            try:
                s = rust_names.blank(open(p, encoding='utf-8').read())
            except (OSError, UnicodeDecodeError) as e:
                die('cannot read %s: %s' % (rel, e))
            got = set()
            top = rust_names.Scope('mod', rel, None, None, 0, 0)
            for u in re.finditer(r'\buse\s+([^;]*);', s):
                tree.use_tree(u.group(1), [], '', top, 0)
            named = {a: x for _, x, a in top.uses}
            for m in re.finditer(r'(?<![\w.:])(\w+(?:::\w+)*)\s*\(', s):
                segs = m.group(1).split('::')
                segs = named.get(segs[0], segs[:1]) + segs[1:]
                if segs[0] in tree.crates:
                    got |= {h.path for h in tree.path(segs, tree.crates[segs[0]], 'v') if isinstance(h, rust_names.Fn)}
            if not got:
                die('%s: no call by path of a workspace fn found, so what it ships is unknown' % rel)
            start |= got
        # names inside a macro the resolver does not read (dec_list!(.., dec_adt)) may be called by what it expands to
        ids = {x for f in tree.files for a, b, _ in f.opaque for x in rust_names.ID.findall(f.s[a:b])}
        start |= {d.path for d in tree.defs if d.path in self.exec and d.name in ids}
        return self.reach(start | outside) & self.exec

    def text(self, rel):
        try:
            return open(os.path.join(self.root, rel), encoding='utf-8').read()
        except FileNotFoundError:
            return ''   # a fixture; the other gates fail a tree without them

    def proved_unshipped(self):
        """{name: line numbers} of the `proved:` items of docs/requirements.md that name exec fns, none of which ships."""
        res = {}
        for n, l in enumerate(self.text('docs/requirements.md').split('\n'), 1):
            for x in re.findall(r'\bproved:([\w:,]+)', l) if l.startswith('|') else ():
                for f in x.split(','):
                    hit = [p for p in self.exec if ('::' + p).endswith('::' + f)]
                    # a trait's fn ships with any impl of it: the impl has the declaration's ensures
                    if hit and not self.shipped & (set(hit) | {i for p in hit for i in self.impls.get(p, ())}):
                        res.setdefault(f, []).append(n)
        return res

    def cited(self):
        """The proof fns TRUSTED.md, docs/requirements.md and docs/carryovers.tsv cite as closing evidence."""
        text = self.text
        names = set(re.findall(r'`((?:\w+::)*\w+)(?:\(\))?`', text('TRUSTED.md')))
        for x in re.findall(r'\bproved:([\w:,]+)', text('docs/requirements.md')):
            names |= set(x.split(','))
        for l in text('docs/carryovers.tsv').splitlines():
            c = l.split('\t')
            if len(c) > 3 and c[2] == 'closed':
                names |= set(re.findall(r'\bfn:([\w:]+)', c[3]))
        by = {}
        for p in self.proofs:
            by.setdefault(p.split('::')[-1], set()).add(p)
        got = [{p for p in by.get(n.split('::')[-1], ()) if ('::' + p).endswith('::' + n)} for n in names]
        return {p for ps in got if len(ps) == 1 for p in ps}

    def unreached(self, listed, witnesses=frozenset()):
        """(proof fns no exec fn reaches, those only exec fns that do not ship reach), listed proof fns and witnesses
        taken as roots."""
        start = self.roots | listed
        every = self.reach(start | self.exec)
        return set(self.proofs) - every, (set(self.proofs) & every) - self.reach(start | self.shipped | witnesses)

    def witnesses(self, listed):
        """(the exec fns tools/proof-witnesses.txt lists, what is wrong with its lines); listed: the listed proof fns."""
        if not os.path.exists(os.path.join(self.root, WITNESSES)):
            return set(), []
        got, bad, seen = {}, [], set()
        for n, l in enumerate(self.text(WITNESSES).split('\n'), 1):
            if not l.strip() or l.startswith('#'):
                continue
            k, _, why = l.partition('\t')
            at = '%s:%d: ' % (WITNESSES, n)
            crate, _, rest = k.partition('::')
            hit = [p for p in self.exec if p.startswith(crate + '::') and ('::' + p).endswith('::' + rest)]
            if k in seen:
                bad.append(at + '%s listed twice' % k)
            elif '\t' in why or not why.strip():
                bad.append(at + 'not `crate::name<TAB>reason`')
            elif len(hit) != 1:
                bad.append(at + '%s names %d exec fns (delete the line, or write the path of the one meant)' % (k, len(hit)))
            elif not WITNESS.match(hit[0].split('::')[-1]):
                bad.append(at + '%s is no witness: only an exec fn named `sat_*` or `sanity_*` may be listed' % k)
            elif hit[0] in self.shipped:
                bad.append(at + '%s ships (delete the line)' % k)
            else:
                got[hit[0]] = at + k
            seen.add(k)
        for p, at in sorted(got.items()):   # each line earns its place
            rest = self.roots | listed | self.shipped
            if not (self.reach({p}) & set(self.proofs)) - self.reach(rest | (set(got) - {p})):
                bad.append('%s: every proof it reaches is reached without it (delete the line)' % at)
        return set(got), bad

    def holders(self, un):
        """{exec fns that do not ship and call into un: the part of un they reach}, the largest group first."""
        up, res = {}, {}
        for a in self.edges:
            for h in self.edges[a]:
                up.setdefault(h, set()).add(a)
        for p in un:
            seen, todo, top = {p}, [p], set()
            while todo:
                x = todo.pop()
                for a in up.get(x, set()) | ({self.decl[x]} if x in self.decl else set()):
                    if a in self.exec:
                        top.add(a)
                    elif a not in seen:
                        seen.add(a)
                        todo.append(a)
            res.setdefault(tuple(sorted(top)), []).append(self.of[p])
        return sorted(((k, sorted(v)) for k, v in res.items()), key=lambda x: (-len(x[1]), x[0]))


def read_keys(g, rel):
    """[(line number, key, rest of the line)] of a list file, and what is wrong with its keys."""
    try:
        lines = open(os.path.join(g.root, rel), encoding='utf-8').read().split('\n')
    except OSError as e:
        die('cannot read %s: %s' % (rel, e))
    got, seen, bad = [], set(), []
    for n, l in enumerate(lines, 1):
        if not l.strip() or l.startswith('#'):
            continue
        k, _, rest = l.partition('\t')
        at = '%s:%d: ' % (rel, n)
        if k in seen:
            bad.append(at + '%s listed twice' % k)
            continue
        seen.add(k)
        got.append((n, k, rest))
        if k not in g.key and len(g.short.get(k, ())) > 1:
            bad.append(at + '%s names %d proof fns; write the path of the one meant: %s' % (k, len(g.short[k]), ', '.join(sorted(g.short[k]))))
        elif k not in g.key:
            bad.append(at + '%s names no proof fn (delete the line)' % k)
    return got, bad


def main(argv):
    if not argv or len(argv) > 2 or (len(argv) == 2 and argv[1] not in ('--print', '--unshipped')):
        die('usage: proof_callers.py ROOT [--print | --unshipped]')
    g = Graph(argv[0])
    uncalled = {k for k, p in g.key.items() if p not in g.called and not p.endswith('_rejects')}
    if argv[1:] == ['--print']:
        print('\n'.join(sorted(uncalled)))
        return
    rows, bad = read_keys(g, LIST)
    for n, k, why in rows:
        at = '%s:%d: ' % (LIST, n)
        if '\t' in why or not why.strip():
            bad.append(at + 'not `crate::name<TAB>reason`')
        elif k in g.key and k not in uncalled:
            bad.append(at + '%s has a caller now (delete the line, lower MAX_UNCALLED)' % k)
    listed = {k for _, k, _ in rows}
    roots = {g.key[k] for k in listed | uncalled if k in g.key}   # an uncalled one fails below, for itself alone
    witnesses, more = g.witnesses(roots)
    bad += more
    cycle, dead = g.unreached(roots, witnesses)
    if argv[1:] == ['--unshipped']:
        for top, ks in g.holders(dead):
            print('%d held by %s: %s' % (len(ks), ', '.join(top), ', '.join(ks)))
        return
    for k in sorted(uncalled - listed):
        u, more = g.unsettled.get(g.key[k], []), ''
        if u:
            more = ('; %d calls may mean it but the text does not settle which definition they name (write the path or the '
                    "receiver's type): %s" % (len(u), ', '.join(u[:3])))
        bad.append('%s: a proof fn with no caller (Verus checks its requires only at a call: call it, delete it, or list '
                   'it in tools/proof-uncalled.txt with why it stays)%s' % (k, more))
    if cycle:
        bad.append('%d proof fns that only each other call, so nothing uses them (call one where its statement is needed, '
                   'or delete them): %s' % (len(cycle), ', '.join(sorted(g.of[p] for p in cycle))))
    held, dead = set(), {g.of[p] for p in dead}
    if dead or os.path.exists(os.path.join(g.root, HELD)):
        rows, more = read_keys(g, HELD) if os.path.exists(os.path.join(g.root, HELD)) else ([], [])
        bad += more
        held = {k for _, k, _ in rows}
        for n, k, _ in rows:
            if k in g.key and k not in dead:
                bad.append('%s:%d: %s no longer hangs on unshipped exec fns alone (delete the line, lower MAX_UNSHIPPED)' % (HELD, n, k))
    new = dead - held
    for top, ks in g.holders({g.key[k] for k in new}):
        bad.append('%s: only exec fns that do not ship use %s (%s): call it from what ships, or delete it' % (
            ', '.join(ks), 'it' if len(ks) == 1 else 'them', ', '.join(top[:3])))
    old = {l.strip(): n for n, l in enumerate(g.text(PROVED).split('\n'), 1) if l.strip() and not l.startswith('#')}
    now = g.proved_unshipped()
    for f in sorted(set(now) - set(old)):
        bad.append('docs/requirements.md:%s: proved:%s is an exec fn that does not ship: name the shipped fn whose ensures says it'
                   % (','.join(map(str, now[f][:4])), f))
    for f in sorted(set(old) - set(now)):
        bad.append('%s:%d: no row cites %s as an unshipped fn any more (delete the line, lower MAX_PROVED)' % (PROVED, old[f], f))
    if len(old) > MAX_PROVED:
        bad.append('%s has %d lines, more than MAX_PROVED = %d' % (PROVED, len(old), MAX_PROVED))
    if len(listed) > MAX_UNCALLED:
        bad.append('tools/proof-uncalled.txt has %d lines, more than MAX_UNCALLED = %d' % (len(listed), MAX_UNCALLED))
    if len(held) > MAX_UNSHIPPED:
        bad.append('%s has %d lines, more than MAX_UNSHIPPED = %d' % (HELD, len(held), MAX_UNSHIPPED))
    if bad:
        die('\n'.join(bad))
    print('proof-callers: ok (%d proof fns, %d listed uncalled)' % (len(g.key), len(listed)))
    if held:
        print('proof-callers: not failing, open: %d proof fns only unshipped exec fns use (%s; --unshipped groups them)' % (len(held), HELD))
    if old:
        print('proof-callers: not failing, open: %d names of unshipped exec fns are cited by proved: (%s)' % (len(old), PROVED))


if __name__ == '__main__':
    main(sys.argv[1:])
