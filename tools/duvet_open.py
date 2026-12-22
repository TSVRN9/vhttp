"""duvet_open.py check|list ROOT JSON OPEN [OLD]: no MUST of a duvet specification goes unannotated (scripts/duvet.sh).
JSON is `duvet report --json`'s output. A MUST (duvet's level MUST: MUST, SHALL, REQUIRED and their negations) is annotated
when `//=` citations or exceptions quote every character of its sentence; a sentence quoted in part is unannotated.
OPEN (tools/duvet-open.txt) is the shrinking list of the MUSTs nobody has annotated yet, one line per section:
  rfcN#SECTION<TAB>K[,K..]   the K-th MUST of that section, counted from 1 in the text's order
check fails if a MUST is unannotated and not listed (printed with its text), a listed one is annotated or does not exist (delete
it), the list holds more than MAX_OPEN MUSTs or one OLD (an earlier copy) lacks, a specification of .duvet/config.toml is
missing from the report or has no MUST, or an annotation in a crates/ .rs file is not one of the two styles of
docs/conventions.md: a plain citation, or `type=exception` with a `reason=` next (`// vacuous:`, outside the counts OLD_STYLE
pins, and every other `type=` fail).
list prints every open MUST with its text. Limit: an annotation is a claim; that the cited code or theorem carries the MUST is
what docs/requirements.md's Status and review check, not this gate."""
import json, os, re, sys

MAX_OPEN = 276
# `// vacuous:` lines in text a tools/rfc-quantity-allow.txt root digest covers: converting them needs that root re-reviewed.
OLD_STYLE = {'crates/tls/src/ext.rs': 1, 'crates/tls/src/server.rs': 6}


def die(m):
    print('duvet-open: ' + m, file=sys.stderr)
    sys.exit(1)


def musts(root, path):
    """{key: (annotated, sentence)}, key = (`rfcN#section`, k)."""
    with open(path, encoding='utf-8') as f:
        rep = json.load(f)
    with open(os.path.join(root, '.duvet/config.toml'), encoding='utf-8') as f:
        want = re.findall(r'(?m)^source = "(https://[^"]+)"', f.read())
    if not want:
        die('.duvet/config.toml names no specification')
    found = {}
    for i, a in enumerate(rep['annotations']):
        if a.get('type') == 'SPEC' and a.get('level') == 'MUST':
            st = rep['statuses'][str(i)]
            found.setdefault((a['target_path'], a['target_section']), []).append(
                (a['line'], not st.get('incomplete', 0), ' '.join(a['comment'].split())))
    for w in want:
        if not any(t == w for t, _ in found):
            die('no MUST of %s in the report' % w)
    out = {}
    for (t, sec), l in found.items():
        for k, (_, ok, text) in enumerate(sorted(l), 1):
            out['%s#%s' % (t.rsplit('/', 1)[1], sec), k] = (ok, text)
    return out


def read_open(path):
    out = set()
    with open(path, encoding='utf-8') as f:
        for n, l in enumerate(f.read().split('\n'), 1):
            if not l or l.startswith('#'):
                continue
            m = re.fullmatch(r'(rfc\d+#\S+)\t(\d+(?:,\d+)*)', l)
            if not m:
                die('%s:%d: not `rfcN#SECTION<TAB>K[,K..]`: %r' % (path, n, l))
            for k in m.group(2).split(','):
                if (m.group(1), int(k)) in out:
                    die('%s:%d: %s %s is listed twice' % (path, n, m.group(1), k))
                out.add((m.group(1), int(k)))
    return out


def styles(root):
    bad, n, old = [], 0, {}
    for d, dirs, files in os.walk(os.path.join(root, 'crates')):
        dirs[:] = sorted(x for x in dirs if x != 'target')
        for name in sorted(files):
            if not name.endswith('.rs'):
                continue
            p = os.path.join(d, name)
            with open(p, encoding='utf-8') as f:
                lines = [l.strip() for l in f.read().split('\n')]
            for i, l in enumerate(lines):
                where = '%s:%d' % (os.path.relpath(p, root), i + 1)
                if re.match(r'//+ *vacuous:', l):
                    rel = os.path.relpath(p, root)
                    old[rel] = old.get(rel, 0) + 1
                    if old[rel] > OLD_STYLE.get(rel, 0):
                        bad.append(where + ': `// vacuous:` (write `//= type=exception` and `//= reason=` above the quote)')
                if not l.startswith('//= type='):
                    continue
                n += 1
                if l != '//= type=exception':
                    bad.append('%s: %s (only type=exception; list an unproved MUST in tools/duvet-open.txt)' % (where, l))
                elif not re.match(r'//= https?://', lines[i - 1]) or not re.match(r'//= reason=\s*\S', lines[i + 1]):
                    bad.append(where + ': an exception is its URL line, `//= type=exception`, `//= reason=WHY`, then the quote')
    bad += ['%s: %d `// vacuous:` lines, OLD_STYLE says %d (lower it)' % (f, old.get(f, 0), c)
            for f, c in sorted(OLD_STYLE.items()) if old.get(f, 0) < c]
    if not n:
        bad.append('no exception under crates/ (nothing scanned?)')
    return bad


def main(argv):
    if len(argv) not in (4, 5) or argv[0] not in ('check', 'list'):
        die('usage: duvet_open.py check|list ROOT JSON OPEN [OLD]')
    root = argv[1]
    try:
        ms, listed = musts(root, argv[2]), read_open(argv[3])
        old = read_open(argv[4]) if len(argv) == 5 else None
    except (OSError, ValueError, KeyError) as e:
        die('unreadable input: %r' % e)
    if argv[0] == 'list':
        for k in sorted(listed & set(ms)):
            print('%s %d: %s' % (k[0], k[1], ms[k][1]))
        return
    bad = styles(root)
    for k, (ok, text) in sorted(ms.items()):
        if not ok and k not in listed:
            bad.append('unannotated MUST %s %d: %s' % (k[0], k[1], text))
        if ok and k in listed:
            bad.append('stale: %s %d is annotated (delete it from the list): %s' % (k[0], k[1], text))
    bad += ['stale: %s %d is no MUST of the report' % k for k in sorted(listed - set(ms))]
    if old is not None:
        bad += ['the list only shrinks: %s %d is new' % k for k in sorted(listed - old)]
    if len(listed) > MAX_OPEN:
        bad.append('%d open MUSTs, the cap is %d (MAX_OPEN)' % (len(listed), MAX_OPEN))
    for b in bad:
        print('duvet-open: ' + b, file=sys.stderr)
    if bad:
        sys.exit(1)
    print('duvet-open: ok (%d MUSTs, %d annotated, %d open in tools/duvet-open.txt)' % (len(ms), len(ms) - len(listed), len(listed)))


if __name__ == '__main__':
    main(sys.argv[1:])
