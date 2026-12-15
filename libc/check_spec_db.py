#!/usr/bin/env python3
"""Check libc/spec_db.json against the headers and tests in this repository.

  python3 libc/check_spec_db.py [--texts DIR]

Checks that
  - every extern in libc/pal_*.h (per PAL_LIBC_BYTES variant) has one DB entry,
    and every DB entry names an extern;
  - every annotation preceding an extern is listed under some clause of its
    entry (each contract line has a cited source), and every listed
    annotation is in the header verbatim (whitespace-normalised);
  - every clause either has witnesses or is `not-modeled` with a note and no
    annotations;
  - every witness `test/<dir>/<file>.c:<fn>` names a function defined in that
    file whose body calls the libc function.
With --texts DIR, each quote must also occur (ignoring white space) in the
plain text of its source: DIR/c11.txt for C11 (N1570), DIR/p_*.txt and
DIR/b_*.txt for POSIX.1-2017, DIR/p24_*.txt for POSIX.1-2024.
"""
import argparse
import glob
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
ANNOTATIONS = ('_requires', '_ensures', '_preserves', '_ghost_arg', '_preserves_value')
BASES = {'standard', 'caller-restriction', 'footprint', 'weaker', 'platform', 'not-modeled'}


def strip_comments(src):
    return re.sub(r'/\*.*?\*/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), src, flags=re.S)


def header_contracts(path):
    """(name, variant) -> annotations preceding each extern, whitespace-normalised."""
    src = strip_comments(open(path).read())
    variant_at = []
    stack = []
    for line in src.split('\n'):
        d = line.strip()
        if d.startswith('#ifndef PAL_LIBC_BYTES'):
            stack.append('default')
        elif d.startswith('#ifdef PAL_LIBC_BYTES'):
            stack.append('PAL_LIBC_BYTES')
        elif d.startswith('#if'):
            stack.append(None)
        elif d.startswith('#else') and stack and stack[-1]:
            stack[-1] = 'default' if stack[-1] == 'PAL_LIBC_BYTES' else 'PAL_LIBC_BYTES'
        elif d.startswith('#endif') and stack:
            stack.pop()
        variant_at.append(next((v for v in reversed(stack) if v), 'default'))
    out = {}
    for m in re.finditer(r'\bextern\s[^;]*?\b(\w+)\s*\(', src):
        name = m.group(1)
        variant = variant_at[src.count('\n', 0, m.start())]
        pre, anns = src[:m.start()], []
        while True:
            pre = pre.rstrip()
            if not pre.endswith(')'):
                break
            depth, j = 0, len(pre) - 1
            while j >= 0:
                depth += {')': 1, '(': -1}.get(pre[j], 0)
                if depth == 0:
                    break
                j -= 1
            kw = re.search(r'(\w+)\s*$', pre[:j])
            if not kw or kw.group(1) not in ANNOTATIONS:
                break
            anns.insert(0, re.sub(r'\s+', ' ', pre[kw.start():]))
            pre = pre[:kw.start()]
        key = (name, variant)
        if key in out:
            raise SystemExit(f'{path}: two externs for {name} ({variant})')
        out[key] = (os.path.basename(path), anns)
    return out


def function_bodies(path):
    src = strip_comments(open(path).read())
    bodies = {}
    for m in re.finditer(r'^[A-Za-z_][\w \t\*]*?\b(\w+)\s*\(([^;{]*?)\)\s*'
                         r'((?:_\w+\s*\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\)\s*)*)\{', src, flags=re.M | re.S):
        i, depth = m.end(), 1
        while depth:
            depth += {'{': 1, '}': -1}.get(src[i], 0)
            i += 1
        bodies[m.group(1)] = src[m.end():i]
    return bodies


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--texts', help='directory with the plain-text standards, to check quotes')
    args = ap.parse_args()
    db = json.load(open(os.path.join(HERE, 'spec_db.json')))
    errors = []

    contracts = {}
    for h in sorted(glob.glob(os.path.join(HERE, 'pal_*.h'))):
        contracts.update(header_contracts(h))

    texts = None
    if args.texts:
        ws = lambda s: re.sub(r'\s+', '', s)
        read = lambda pats: ws(' '.join(open(f, errors='replace').read()
                                        for p in pats for f in glob.glob(os.path.join(args.texts, p))))
        texts = {'C11': read(['c11.txt']), 'POSIX.1-2017': read(['p_*.txt', 'b_*.txt']),
                 'POSIX.1-2024': read(['p24_*.txt'])}
        for k, v in texts.items():
            if not v:
                errors.append(f'--texts: no text for {k}')

    bodies_cache = {}
    seen = set()
    for f in db['functions']:
        key = (f['name'], f['variant'])
        where = f'{f["name"]} ({f["variant"]})'
        if key in seen:
            errors.append(f'{where}: duplicate entry')
        seen.add(key)
        if key not in contracts:
            errors.append(f'{where}: no such extern in libc/pal_*.h')
            continue
        header, anns = contracts[key]
        if header != f['header']:
            errors.append(f'{where}: declared in {header}, DB says {f["header"]}')
        listed = set()
        for c in f['clauses']:
            ref = f'{where} {c["source"]} {c["ref"]}'
            if c['basis'] not in BASES:
                errors.append(f'{ref}: unknown basis {c["basis"]!r}')
            if c['source'] not in db['sources']:
                errors.append(f'{ref}: unknown source')
            for a in c['annotations']:
                if a not in anns:
                    errors.append(f'{ref}: annotation not in {header}: {a}')
                listed.add(a)
            if c['basis'] == 'not-modeled':
                if c['annotations'] or c['witnesses'] or not c.get('note'):
                    errors.append(f'{ref}: not-modeled clauses need a note and no annotations or witnesses')
            elif not c['witnesses']:
                errors.append(f'{ref}: no witness')
            for wt in c['witnesses']:
                path, _, fn = wt.rpartition(':')
                full = os.path.join(REPO, path)
                if not os.path.isfile(full):
                    errors.append(f'{ref}: witness file {path} missing')
                    continue
                bodies = bodies_cache.setdefault(full, function_bodies(full))
                if fn not in bodies:
                    errors.append(f'{ref}: witness {wt} not defined')
                elif not re.search(r'\b' + re.escape(f['name']) + r'\s*\(', bodies[fn]):
                    errors.append(f'{ref}: witness {wt} does not call {f["name"]}')
            if texts is not None and 'quote' in c and c['source'] in texts:
                if re.sub(r'\s+', '', c['quote']) not in texts[c['source']]:
                    errors.append(f'{ref}: quote not found in {c["source"]}')
        for a in anns:
            if a not in listed:
                errors.append(f'{where}: annotation without a cited clause: {a}')
    for key in contracts:
        if key not in seen:
            errors.append(f'{key[0]} ({key[1]}): extern has no DB entry')

    if errors:
        print('\n'.join(errors))
        return 1
    n = sum(len(f['clauses']) for f in db['functions'])
    nm = sum(c['basis'] == 'not-modeled' for f in db['functions'] for c in f['clauses'])
    print(f'spec_db.json: {len(db["functions"])} contracts, {n} clauses ({nm} not modeled), all annotations cited'
          + (', quotes checked' if texts is not None else ''))
    return 0


if __name__ == '__main__':
    sys.exit(main())
