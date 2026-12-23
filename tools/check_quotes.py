"""Check every Duvet `//#` quote in the given .rs files against the RFC text.

Usage: python3 -I check_quotes.py [--spec-dir DIR] [--scopes FILE] FILE.rs...
Each `//= <url>#<section>` line starts a citation; the `//#` lines that follow, up to the first
other line, are its quote. The quote, with whitespace runs collapsed to one space, must occur in
the named section of DIR/<host>/<path>.txt (default: the repo's .duvet/specifications), whose page
headers and footers are dropped. So that a quote says something (`//# MUST` is a substring of most sections; aud-s1), some
occurrence must start and end at a word's edge; one with a BCP 14 keyword must end where its clause ends (punctuation, a
list item, `and` or `or`); and it has 5 words, or, with no keyword in it, is whole lines of the section (a line of a table,
of code or of presentation language). A quote with a keyword also carries its scope (C20, docs/rca/2026-11-23-rfc-quote-out-of-scope.md):
where the RFC's text gives it one the quote leaves out (`scopes`: an earlier `For <group>,` of its paragraph, the head of its own
sentence, the condition that leads its list in, or an opening `In that case,`), a line `// scope: <those words>: <why they hold here>` follows it. Where the text is
pinned (a digest of tools/rfc-quantity-allow.txt covers it), FILE (tools/quote-scopes.tsv: path, section, those words, reason) says it
instead; a line there that no quote needs fails. Prints each bad citation, then `N citations, B bad`; exit 1 if B > 0 (a `//#` line outside any citation counts as bad),
if there are no files or no citations, or if DIR is missing (fail closed).
"""
import os, re, sys

HEAD = re.compile(r'^(?:Appendix )?([A-Z]|\d+)((?:\.\d+)*)\.\s{2}\S')
PAGE = re.compile(r'^(RFC \d+ .* \d{4}|.*\[Page \d+\])$')

KEYWORD = re.compile(r'\b(MUST|REQUIRED|SHALL|SHOULD|RECOMMENDED|MAY|OPTIONAL)\b')
MIN_WORDS = 5
# An earlier sentence that limits its paragraph, but for `For example,` and its like.
FOR = re.compile(r'(?:^|[.:;] )(For (?!example|instance|more|maximum)[^,.;]{2,60}),')
BACK = re.compile(r'(In (?:that|this) case|For (?:these|those|this|such) [a-z ]{2,40}),')
ITEM = re.compile(r'(?:-|\*|\d+\.|o) ')
# The condition in the sentence that leads a list in, up to its comma.
LEAD = re.compile(r'\b((?:If|When|For (?!this to))[^,]+), [^,]*:$', re.I)
MARK = re.compile(r'^\s*// scope: (.*)$')

def norm(s):
    return ' '.join(s.split())

def section(lines):
    """A section's text, whitespace collapsed, and the offsets in it at which a source line starts and ends."""
    text, starts, ends = '', set(), set()
    for line in filter(None, map(norm, lines)):
        text += ' ' if text else ''
        starts.add(len(text))
        text += line
        ends.add(len(text))
    return text, starts, ends, [norm(' '.join(p.split('\n'))) for p in re.split(r'\n\s*\n', '\n'.join(lines)) if p.strip()]

def sections(path):
    out, cur, buf = {}, None, []
    for line in open(path, encoding='utf-8').read().replace('\f', '\n').split('\n'):
        if PAGE.match(line):
            continue
        m = HEAD.match(line)
        if m:
            if cur:
                out[cur] = section(buf)
            kind = 'section' if m.group(1).isdigit() else 'appendix'
            cur, buf = f'{kind}-{m.group(1)}{m.group(2)}', [line]
        elif cur:
            buf.append(line)
    if cur:
        out[cur] = section(buf)
    return out

def refuse(q, sec):
    """Why the normalized quote q does not stand for a requirement of the section, or None. One occurrence that passes is enough."""
    text, starts, ends, _ = sec
    why, a = 'quote not in section', text.find(q)
    while a >= 0:
        b = a + len(q)
        rest = text[b:].lstrip()
        if (text[a - 1:a] + q[0]).isalnum() and a > 0 or (q[-1] + text[b:b + 1]).isalnum() and b < len(text):
            why = 'quote starts or ends inside a word'
        elif len(q.split()) < MIN_WORDS and (KEYWORD.search(q) or a not in starts or b not in ends):
            why = f'quote of under {MIN_WORDS} words that is not whole lines of the section, or holds a keyword'
        elif KEYWORD.search(q) and q[-1] not in '.;:,)?' and rest and not re.match(r'[.;:,()*]|(?:and|or)\b', rest):
            why = "quote with a keyword stops before its clause ends (quote the whole sentence)"
        else:
            return None
        a = text.find(q, a + 1)
    return why

def scopes(q, pars):
    """The scope words the RFC gives the keyword quote q outside of it: the paragraph that says it where fewest are left out."""
    if not KEYWORD.search(q):
        return []
    best = None
    for k, p in enumerate(pars):
        j = k
        while j > 0 and ITEM.match(pars[j]):
            j -= 1
        lead = LEAD.search(pars[j].split('. ')[-1]) if j < k else None
        a = p.find(q)
        while a >= 0:
            head = p[p.rfind('. ', 0, a) + 2 if '. ' in p[:a] else 0:a].strip()
            out = [x for x in FOR.findall(p[:a]) if x not in q]
            if KEYWORD.search(head) or re.match(r'(?:If|When|For|In|Unless|Except)\b', head):
                out.append(head)
            if lead and lead.group(1) not in q:
                out.append(lead.group(1))
            if BACK.match(q):
                out.append(BACK.match(q).group(1))
            best = out if best is None or len(out) < len(best) else best
            a = p.find(q, a + 1)
    return best or []

def told(f, host_path, sec, words, table, used):
    """Whether the table gives the reason for these scope words of this file's quotes of the section."""
    for t in table:
        if ('/' + f).endswith('/' + t[0]) and t[1:] == (host_path.rsplit('/', 1)[-1] + '#' + sec, words):
            used.add(t)
            return True
    return False

def main(argv):
    spec_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '.duvet', 'specifications')
    if argv[:1] == ['--spec-dir']:
        spec_dir, argv = argv[1], argv[2:]
    table, used = {}, set()
    if argv[:1] == ['--scopes']:
        for l in open(argv[1], encoding='utf-8').read().split('\n'):
            if l and not l.startswith('#'):
                t = l.split('\t')
                if len(t) != 4 or len(t[3]) < 10 or tuple(t[:3]) in table:
                    print(f'check_quotes: bad or repeated line in {argv[1]}: {l}', file=sys.stderr)
                    return 1
                table[tuple(t[:3])] = t[3]
        argv = argv[2:]
    if not argv:
        print('check_quotes: no input files', file=sys.stderr)
        return 1
    if not os.path.isdir(spec_dir):
        print(f'check_quotes: no spec dir {spec_dir}', file=sys.stderr)
        return 1
    cache, n, bad = {}, 0, 0
    for f in argv:
        lines = open(f, encoding='utf-8').read().split('\n')
        i = 0
        while i < len(lines):
            m = re.match(r'^\s*//= (https?://([^#\s]+))#(\S+)\s*$', lines[i])
            if not m:
                if re.match(r'^\s*//#', lines[i]):
                    n += 1
                    bad += 1
                    print(f'{f}:{i + 1}: //# line not preceded by a recognised //= <url>#<section> citation: {lines[i].strip()[:100]}')
                i += 1
                continue
            start, host_path, sec = i + 1, m.group(2), m.group(3)
            i += 1
            meta = []
            while i < len(lines) and re.match(r'^\s*//= \w+=', lines[i]):
                meta.append(lines[i])
                i += 1
            quote = []
            while i < len(lines) and re.match(r'^\s*//#', lines[i]):
                quote.append(re.sub(r'^\s*//# ?', '', lines[i]))
                i += 1
            n += 1
            txt = os.path.join(spec_dir, host_path + '.txt')
            if txt not in cache:
                cache[txt] = sections(txt) if os.path.exists(txt) else None
            secs, q = cache[txt], norm(' '.join(quote))
            why = None
            if secs is None:
                why = f'no spec file {txt}'
            elif sec not in secs:
                why = f'no {sec} in {host_path}'
            elif not q:
                why = 'empty quote'
            else:
                why = refuse(q, secs[sec])
                marks = []
                while i < len(lines) and MARK.match(lines[i]):
                    marks.append(norm(MARK.match(lines[i]).group(1)))
                    i += 1
                if not why and not any('exception' in x for x in meta):
                    left = [x for x in scopes(q, secs[sec][3]) if not told(f, host_path, sec, x, table, used) and not any(k.startswith(x + ': ') and len(k) > len(x) + 10 for k in marks)]
                    if left:
                        why = f'scope left out of the quote: quote it, or add `// scope: {left[0]}: <why it holds here>`'
            if why:
                bad += 1
                print(f'{f}:{start}: {host_path}#{sec}: {why}: {q[:100]}')
    for t in sorted(set(table) - used):
        bad += 1
        print(f'quote-scopes: no quote needs the line {t[0]} {t[1]} {t[2]!r} (delete it)')
    print(f'{n} citations, {bad} bad')
    return 1 if bad or n == 0 else 0

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
