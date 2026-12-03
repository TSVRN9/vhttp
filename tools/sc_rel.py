#!/usr/bin/env python3
"""sc_rel.py [--check] CONFIG.json: write step relations from today's ensures (scaffold SC-3, design §9.10).

Not a gate and carries no guarantee: it writes Verus source that Verus then checks. For each entry of CONFIG it reads
one exec fn's `ensures` clauses from the source and writes them as an `open spec fn` relation over `old`/`new` views:
  - `*old(self)`/`old(self)` become `old`, `*final(self)`/`final(self)` become `new`; `old(x)@`/`final(x)@` of an
    output argument become the names the entry gives (`outs`);
  - a clause reading the old `Ghost<nat>` work count (`r@`, `cost@`; the cost is Task 20/21's `x_*` ensures) or an
    output container's own invariants (`.wf()`, `.cap()`) is left out, as is any clause the entry names in `drop`;
  - words in `subst` (types) are replaced in code, never in comments, and `text` pairs are replaced literally;
  - everything else is copied verbatim, comments included.
Each entry: {"src", "fn", "name", "doc", "sig" (the relation's parameter list), "outs": {"out": ["o0", "o1"]},
"drop": [regex], "subst": {"H3Conn": "SpecH3"}, "text": [[a, b]], "extra": [clause]}. CONFIG's "header" is the file's
preamble; "out" its path, relative to the config's repository root (the config's ../..).
"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sc_vrename  # noqa: E402


def code_sub(ln, pat, rep):
    i = ln.find('//')
    return re.sub(pat, rep, ln) if i < 0 else re.sub(pat, rep, ln[:i]) + ln[i:]


def ensures_items(src, fn):
    """The `ensures` clauses of exec fn `fn` (`Type::name` or `name`), each as its lines (comments above it kept)."""
    lines = src.split('\n')
    ty, name = fn.split('::') if '::' in fn else (None, fn)
    start = None
    impl = None
    for i, ln in enumerate(lines):
        m = re.match(r'^impl(<[^>]*>)? (\w+)', ln)
        if m:
            impl = m.group(2)
        if re.match(r'^\s*(pub(\([a-z]+\))? )?fn %s\s*[(<]' % name, ln) and (ty is None or impl == ty):
            start = i
            break
    if start is None:
        sys.exit('sc_rel: no fn %s' % fn)
    i = start
    while lines[i].strip() != 'ensures':
        i += 1
        if lines[i].strip() == '{':
            sys.exit('sc_rel: %s has no ensures' % fn)
    i += 1
    ind = len(lines[i]) - len(lines[i].lstrip())
    items, cur, depth = [], [], 0
    while True:
        ln = lines[i]
        if depth == 0 and (len(ln) - len(ln.lstrip()) < ind) and ln.strip():
            break
        code = ln.split('//')[0]
        cur.append(ln)
        depth += code.count('(') + code.count('[') + code.count('{') - code.count(')') - code.count(']') - code.count('}')
        # turbofish generics verusfmt breaks over lines (`Seq::<` ... `>::empty()`)
        depth += code.rstrip().endswith('::<') - bool(re.match(r'>(::|\s*[,)]|\s*$)', code.strip()))
        if depth == 0 and code.rstrip().endswith(','):
            items.append(cur)
            cur = []
        i += 1
    if [l for l in cur if l.strip() and not l.strip().startswith('//')]:
        items.append(cur)
    return [[l[ind:] if l.startswith(' ' * ind) else l.strip() for l in it] for it in items]


def copy_def(e, src):
    """A spec fn's definition (doc comments included), copied with `subst` (code only) and `text`, and `drop`'s
    regexes removing whole `&&&` lines."""
    lines = src.split('\n')
    i = next((k for k, l in enumerate(lines) if re.match(r'^(pub(\([a-z]+\))? )?(open |closed )?spec fn %s\b' % e['copy'], l)), None)
    if i is None:
        sys.exit('sc_rel: no spec fn %s' % e['copy'])
    a = i
    while a > 0 and lines[a - 1].strip().startswith(('///', '#[', '//')):
        a -= 1
    j, d, st = i, 0, False
    while True:
        d += lines[j].count('{') - lines[j].count('}')
        st = st or '{' in lines[j]
        if st and d <= 0:
            break
        j += 1
    out = []
    drops = [re.compile(x) for x in e.get('drop', [])]
    for ln in lines[a:j + 1]:
        if any(x.search(ln) for x in drops):
            continue
        for x, y in e.get('subst', {}).items():
            ln = code_sub(ln, r'\b%s\b' % re.escape(x), y)
        for x, y in e.get('text', []):
            ln = ln.replace(x, y)
        out.append(ln)
    return '\n'.join(out) + '\n'  # main() joins entries with a blank line


COST = re.compile(r'\b(r|cost)@|\bres\.0@')


def relation(e, src):
    items = ensures_items(src, e['fn'])
    drops = [re.compile(x) for x in e.get('drop', [])]
    outs = e.get('outs', {})
    body = []
    for it in items:
        code = ' '.join(l.split('//')[0].strip() for l in it)
        if COST.search(code) or re.search(r'final\(\w+\)\.(wf|cap)\(\)', code) or any(d.search(code) for d in drops):
            continue
        # verusfmt splits `old(self)` and `final(out)` across lines: join those first
        it = re.sub(r'\b(old|final)\(\s*(\w+)\s*,?\s*\)', r'\1(\2)', '\n'.join(it))
        it = [l for l in it.split('\n')]
        out = []
        for ln in it:
            for x, (a, b) in outs.items():
                ln = ln.replace('old(%s)@' % x, a).replace('final(%s)@' % x, b)
            ln = ln.replace('*old(self)', 'old').replace('*final(self)', 'new')
            ln = ln.replace('old(self)', 'old').replace('final(self)', 'new')
            for a, b in e.get('subst', {}).items():
                ln = code_sub(ln, r'\b%s\b' % re.escape(a), b)
            for a, b in e.get('text', []):
                ln = ln.replace(a, b)
            out.append(ln)
        if out[-1].rstrip().endswith(','):
            out[-1] = out[-1].rstrip()[:-1]
        k = next(j for j, l in enumerate(out) if not l.strip().startswith('//'))
        out[k] = '&&& ' + out[k]
        out = out[:k + 1] + ['    ' + l for l in out[k + 1:]]
        body.extend('    ' + l for l in out)
    for x in e.get('extra', []):
        body.append('    &&& ' + x)
    doc = '\n'.join('/// ' + l for l in e['doc'].split('\n'))
    return '%s\npub open spec fn %s(%s) -> bool {\n%s\n}\n' % (doc, e['name'], e['sig'], '\n'.join(body))


def main():
    check = '--check' in sys.argv
    cfgp = [x for x in sys.argv[1:] if x != '--check'][0]
    cfg = json.load(open(cfgp))
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(cfgp))))
    srcs = {}
    o = [cfg['header'].rstrip('\n'), '']
    for e in cfg['rels']:
        p = os.path.join(root, e['src'])
        if p not in srcs:
            srcs[p] = open(p).read()
        o.append(copy_def(e, srcs[p]) if 'copy' in e else relation(e, srcs[p]))
    o.append(cfg.get('footer', '} // verus!'))
    text = '\n'.join(o) + '\n'
    # the view vocabularies' names (tools/sc_vrename.py): `v_` + today's, so no name is shared with a spec fn the
    # rfc-quantity gate resolves
    ms, fs = sc_vrename.all_names()
    text = sc_vrename.vrename(text, ms, fs, sc_vrename.ALL_RECVS)
    out = os.path.join(root, cfg['out'])
    if check:
        if open(out).read() != text:
            sys.exit('sc_rel: %s differs from %s (rerun without --check)' % (cfg['out'], cfgp))
        print('sc_rel: ok %s' % cfg['out'])
        return
    open(out, 'w').write(text)
    print('sc_rel: wrote %s (%d relations)' % (cfg['out'], len(cfg['rels'])))


if __name__ == '__main__':
    main()
