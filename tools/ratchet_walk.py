"""First-parent history walk for the shrink-only ratchet files (Phase 9r2 R5).
Usage: python3 -I tools/ratchet_walk.py ROOT FILE MODE [BASE]   (MODE: lines | open | ceilings | floors | ids | merged | reqs)
Walks the first-parent history of HEAD in ROOT from the commit that introduced FILE. The floor is the keys present in
every copy, each at its lowest value (lines: the stripped non-comment lines; open: ROOT<TAB>FN<TAB>READ keyed, COUNT;
ceilings: CRATE FN VALUE, FN keyed, VALUE). HEAD's copy and the working tree must lie within the floor: growth that was
shrunk back passes, growth that persists (or a shrink then a re-grow) fails. floors (test counts that only grow): CRATE COUNT; the floor is each key's highest value over the history, a key once present may
not disappear, and HEAD's copy and the working tree must be at or above it. ids (docs/carryovers.tsv): the key is a line's
first tab-separated field, and a key present in any copy may not disappear (a row is closed, never deleted). merged
(docs/roadmap.md): the keys are the ids of the table rows whose status cell is `merged`; a phase once merged stays merged. reqs
(docs/requirements.md): the key is an RFC section's number and a row's § cell, the value its rows; neither falls (cat-C4).
For ids with BASE every commit of BASE..HEAD counts, on any parent: a row the branch adds and deletes is seen.
With BASE (floors, ids, merged and reqs only), the floor is BASE's copy (and, for ids, the branch's own copies): no value lower, no key removed (the branch check). A commit that deletes the file is not a
reset. Commit messages are ignored (there is no reset). Any git error, and a shallow clone, fail (fail closed)."""
import os, re, subprocess, sys


class Fail(Exception):
    pass


def git(root, *a):
    p = subprocess.run(['git', '-C', root] + list(a), capture_output=True)
    if p.returncode:
        raise Fail('git %s failed: %s' % (' '.join(a), p.stderr.decode(errors='replace').strip()))
    return p.stdout.decode('utf-8')


MARKER = re.compile(r'(<{7}|={7}|>{7})( |$)')


def short(k):
    """A fn key without its module path (tools/acceptance.py pinned_keys, owner 2026-12-03): `crate::Type::..::fn` or
    `crate::fn`, so a copy from before the path-independent keys walks with today's. Two fns that shorten alike are
    one key here (a walk can only be stricter for it)."""
    segs = k.split('::')
    i = next((j for j in range(1, len(segs)) if segs[j][:1].isupper()), None)
    return '::'.join([segs[0]] + segs[i:]) if i is not None else segs[0] + '::' + segs[-1]


def parse(text, mode):
    d, splits, rfc = {}, {}, None
    for l in text.splitlines():
        if mode == 'reqs':
            c = [x.strip() for x in l.strip().strip('|').split('|')]
            if l.startswith('## '):
                rfc = ' '.join(l.split()[1:3]) if l.startswith('## RFC ') else None
            elif rfc and l.startswith('|') and c[0] != '§' and set(''.join(c)) - set('-: '):
                d['%s §%s' % (rfc, c[0])] = d.get('%s §%s' % (rfc, c[0]), 0) + 1
            continue
        if not l.strip() or l.lstrip().startswith('#'):
            continue
        if mode == 'ids' and (l.startswith(('<<<<<<< ', '||||||| ', '>>>>>>> ')) or l.rstrip('\r') == '======='):
            continue  # a conflict marker in a commit that cannot be taken back is no row (a tree that has one fails textgate.sh)
        if mode == 'lines':  # the acceptance baseline: KEY, or KEY split-of PARENT (the same gap, keyed as its parent)
            d[short(l.strip().split(' split-of ')[-1])] = 0
            if ' split-of ' in l: splits[short(l.strip().split(' split-of ')[0])] = short(l.strip().split(' split-of ')[-1])
        elif mode == 'ids':
            if not MARKER.match(l):  # a merge once committed with its conflict: the marker is no row
                d[l.split('\t')[0]] = 0
        elif mode == 'merged':
            c = [x.strip() for x in l.strip().strip('|').split('|')]
            if l.startswith('|') and len(c) >= 3 and c[2] == 'merged':
                d[c[0]] = 0
        elif mode == 'open':
            f = l.split('\t')
            d[(short(f[0]), short(f[1]), f[2]) if len(f) >= 4 and f[3].isdigit() else l] = int(f[3]) if len(f) >= 4 and f[3].isdigit() else 0
        elif mode == 'floors':
            f = l.split()
            if len(f) != 2 or not f[1].isdigit():
                raise Fail('unreadable floors line: %r' % l)
            if f[0] in d:
                raise Fail('duplicate floors line for %s' % f[0])
            d[f[0]] = int(f[1])
        else:
            f = l.split()
            if len(f) != 3 or not f[2].isdigit():
                raise Fail('unreadable ceilings line: %r' % l)
            if f[1] in d:
                raise Fail('duplicate ceilings line for %s' % f[1])
            d[f[1]] = int(f[2])
    if mode == 'lines':  # a split of a split counts with the first parent
        for k in list(d):
            r, seen = k, set()
            while r in splits and r not in seen: seen.add(r); r = splits[r]
            if r != k: d.pop(k, None); d[r] = 0
    return d


def floor_of(versions):
    """keys present in every version, each at its minimum value"""
    fl = dict(versions[0])
    for v in versions[1:]:
        fl = {k: min(n, v[k]) for k, n in fl.items() if k in v}
    return fl


def below(cur, fl, mode=None):
    for k, v in sorted(fl.items()):
        if k not in cur:
            if mode == 'merged':
                return 'phase %s is no longer merged (a phase once merged stays merged)' % k
            return '%s was removed (a floor line once present stays)' % k
        if cur[k] < v:
            return '%s at %d, below its highest earlier value %d' % (k, cur[k], v)
    return None


def outside(cur, fl):
    for k, v in sorted(cur.items(), key=str):
        if k not in fl:
            return 'new line %s (not in every earlier copy)' % (k,)
        if v > fl[k]:
            return '%s at %d, above its lowest earlier value %d' % (k, v, fl[k])
    return None


def touching(root, path, revs):
    """Every commit of revs, on any parent, that leaves path changed and present, oldest first."""
    cs = git(root, 'rev-list', '--full-history', '--reverse', revs, '--', path).split()
    return [c for c in cs if git(root, 'ls-tree', '--name-only', c, '--', path).strip()]


def main(root, path, mode, base=None):
    grows = mode in ('floors', 'ids', 'merged', 'reqs')  # a key once present stays; values only grow
    if mode not in ('lines', 'open', 'ceilings', 'floors', 'ids', 'merged', 'reqs') or (base and not grows):
        raise Fail('unknown mode %s' % mode)
    if git(root, 'rev-parse', '--is-shallow-repository').strip() != 'false':
        raise Fail('the clone is shallow (history missing): %s cannot be walked; fetch the full history' % path)
    if base:
        old = parse(git(root, 'show', '%s:%s' % (base, path)), mode)
        if mode == 'ids':
            for c in touching(root, path, base + '..HEAD'):
                for k in parse(git(root, 'show', '%s:%s' % (c, path)), mode):
                    old.setdefault(k, 0)
        try:
            cur = parse(open(os.path.join(root, path), encoding='utf-8').read(), mode)
        except OSError as e:
            raise Fail('cannot read %s: %s' % (path, e))
        bad = below(cur, old, mode)
        if bad:
            raise Fail('%s: %s against the merge-base %s (the floor only grows)' % (path, bad, base[:12]))
        print('ratchet-walk: %s ok against %s' % (path, base[:12]))
        return
    commits = git(root, 'rev-list', '--first-parent', '--reverse', 'HEAD', '--', path).split()
    versions = []
    for c in commits:
        if not git(root, 'ls-tree', '--name-only', c, '--', path).strip():
            continue  # absent at c: not a reset, the next copy meets the floor of the earlier ones
        try:
            versions.append(parse(git(root, 'show', '%s:%s' % (c, path)), mode))
        except Fail as e:
            raise Fail('%s at %s: %s' % (path, c[:12], e))
    checks = []
    if versions:
        checks.append(('HEAD', versions[-1]))
    try:
        checks.append(('the working tree', parse(open(os.path.join(root, path), encoding='utf-8').read(), mode)))
    except FileNotFoundError:
        pass  # the tool's own check fails a missing file
    except OSError as e:
        raise Fail('cannot read %s: %s' % (path, e))
    if versions:
        if grows:
            fl = {}
            for v in versions:
                for k, n in v.items():
                    fl[k] = max(n, fl.get(k, 0))
        else:
            fl = floor_of(versions)
        for what, cur in checks:
            bad = below(cur, fl, mode) if grows else outside(cur, fl)
            if bad:
                raise Fail('%s: %s is outside the floor of its first-parent history: %s%s' % (
                    path, what, bad, '' if grows else ' (the file only shrinks)'))
    print('ratchet-walk: %s ok (%d commits touch it)' % (path, len(commits)))


if __name__ == '__main__':
    if len(sys.argv) not in (4, 5):
        print('usage: ratchet_walk.py ROOT FILE MODE [BASE]', file=sys.stderr); sys.exit(1)
    try:
        main(*sys.argv[1:])
    except Fail as e:
        print('ratchet-walk: %s' % e, file=sys.stderr); sys.exit(1)
