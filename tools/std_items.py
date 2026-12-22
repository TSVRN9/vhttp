"""std_items.py DUMPS LIST: what the shipped server takes from outside the workspace (run by scripts/ct-check.sh).
DUMPS holds the shipped build's MIR dumps (mir-<crate>.json). The walk starts at os::main and follows every fn a body names (called,
or turned into a pointer) and rustc's record of what each compiled instance uses (e9.mono: drops and vtables too). A fn constant of ours the
dump does not resolve, or a static, stops it. A fn that is not ours, or is ours without a body (an `extern` declaration), is an item. LIST (tools/std-items.txt) has one line per item, sorted:
ITEM<TAB>CRATES<TAB>what is trusted about it. A trait's fn is listed per implementing type and, for indexing, per index type; an
element type or an array's length is `_`. The items and their crates must equal the dumps', so a new use of std, or one that is gone, edits the list.
Drop glue and the call shims of our closures are followed and are no items. An unverified script: it reports what is trusted, and proves nothing about it."""
import collections, json, os, re, sys

BINS = {'os-bin': 'os'}


def die(m):
    sys.exit('std-items: ' + m)


def named(o, out):
    """The types of the zero-sized constants under `o`."""
    if isinstance(o, dict):
        if o.get('kind') == 'ZeroSized':
            out.add(o['ty'])
        for v in o.values():
            named(v, out)
    elif isinstance(o, list):
        for v in o:
            named(v, out)


def head(t):
    """The type `t` with the arguments of its outermost generic blanked."""
    i = t.find('<')
    return t if i <= 0 else t[:i] + '<_>'


def item(key):
    """The list's name of the fn `key`: `<Vec<u8> as Index<usize>>::index` is `<Vec<_> as Index<usize>>::index`."""
    key = key.replace('verus_builtin::', 'vstd::prelude::')  # vstd re-exports Ghost and Tracked: rustc prints either path
    key = re.sub(r'\[([\w:]+); \d+\]', '[_; _]', key)
    if key[0] != '<':
        return key
    d, cut, end = 0, None, None
    for i, c in enumerate(key):
        d += (c == '<') - (c == '>' and key[i - 1] != '-')
        if d == 1 and cut is None and key.startswith(' as ', i):
            cut = i
        if d == 0:
            end = i
            break
    if cut is None:
        return '<' + head(key[1:end]) + key[end:]
    trait = key[cut + 4:end]
    if not re.fullmatch(r'std::ops::Index(Mut)?<.*>', trait):
        trait = head(trait)
    return '<%s as %s%s' % (head(key[1:cut]), trait, key[end:])


def items(dumps):
    files = sorted(f[4:-5] for f in os.listdir(dumps) if f.startswith('mir-') and f.endswith('.json'))
    ours = {BINS.get(f, f) for f in files}
    edges, krate, has_body = collections.defaultdict(set), {}, set()
    for f in files:
        d = json.load(open('%s/mir-%s.json' % (dumps, f), encoding='utf-8'))
        inst = {i['id']: i for i in d['insts']}
        fns = {t['id']: None for t in d['tys'] if 'FnDef' in str(t['kind'])[:40]}
        fns.update({r['fn_ty']: r['inst'] for r in d['e9']['reifies']})
        fns.update({r['fn_ty']: r['resolved'] for r in d['calls']})
        for i in d['insts']:
            krate[i['key']] = i['krate']
            if i.get('body'):
                has_body.add(i['key'])
                consts = set()
                named(i['body'], consts)
                for t in consts & set(fns):
                    if fns[t] is None and i['krate'] not in ours:
                        continue  # std handing itself a fn: it can only call one of ours that ours gave it
                    if fns[t] is None:
                        die('%s: %s names a fn the dump does not resolve' % (f, i['key']))
                    edges[i['key']].add(inst[fns[t]]['key'])
        if d['e9']['statics']:
            die('%s has statics, which this walk does not read' % f)
        for m in d['e9']['mono']:
            if m['statics']:
                die('%s uses statics, which this walk does not read' % inst[m['inst']]['key'])
            edges[inst[m['inst']]['key']] |= {inst[u]['key'] for u in m['uses'] + m['raw']}
    if 'os::main' not in krate:
        die('no os::main in %s' % dumps)
    seen, todo, use = {'os::main'}, ['os::main'], collections.defaultdict(set)
    while todo:
        k = todo.pop()
        for r in edges[k]:
            if krate[k] in ours and r != 'std::ptr::drop_glue' and not r.startswith('<{closure@') and not (krate[r] in ours and r in has_body):
                use[item(r)].add(krate[k])
            if r not in seen:
                seen.add(r)
                todo.append(r)
    return {n: ' '.join(sorted(cs)) for n, cs in use.items()}


def main():
    dumps, lst = sys.argv[1:]
    got, want, bad = items(dumps), {}, []
    lines = [l for l in open(lst, encoding='utf-8').read().split('\n') if l and l[0] != '#']
    if lines != sorted(lines):
        die('%s is not sorted' % lst)
    for l in lines:
        f = l.split('\t')
        if len(f) != 3 or not all(f) or f[0] in want:
            die('%s: cannot read the line %r (or its item is there twice)' % (lst, l))
        want[f[0]] = f[1]
    for n in sorted(set(got) | set(want)):
        if n not in want:
            bad.append('new: %s (%s): say what is trusted about it, or write it ourselves (byteq::vecs)' % (n, got[n]))
        elif n not in got:
            bad.append('gone: %s: drop its line' % n)
        elif got[n] != want[n]:
            bad.append('%s: used by %s, listed for %s' % (n, got[n], want[n]))
    if bad:
        die('%s differs from the shipped MIR\n' % lst + '\n'.join(bad))
    os_only = sum(1 for c in got.values() if c == 'os')
    print('std-items: %d items outside our crates, %d of them used by the adapter alone' % (len(got), os_only))


main()
