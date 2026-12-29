#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Check complete possessive Items and their Portuguese realizations."""
import argparse
import csv
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--grammar', type=Path, default=here.parent.parent / 'grammar')
parser.add_argument('--data', type=Path, default=here / 'kbc-complex.tsv')
parser.add_argument('--report', type=Path)
parser.add_argument('--verbose', action='store_true')
args = parser.parse_args()
gf = shutil.which(os.getenv('GF', 'gf'))
if not gf:
    parser.error('Set GF to the gf executable')
gf = str(Path(gf).resolve())
with args.data.open(encoding='utf-8-sig', newline='') as f:
    cases = list(csv.DictReader(f, delimiter='\t'))
if not cases or (args.report and args.report.resolve() == args.data.resolve()):
    parser.error('Check data and report paths')


def run(command):
    return subprocess.check_output([gf, '-run', 'Lex.pgf'], cwd=build, input=command+'\n',
                                   encoding='utf-8').strip().splitlines()


def parse(text):
    if not text or any(c in text for c in '"|\\\r\n'):
        parser.error(repr(text))
    lines = run(f'p -cat=Item -lang=GraKbc "{text}"')
    if lines and lines[0].startswith(('The parser failed at token', 'The sentence is not complete')):
        return [], lines
    if not lines or any(not t.startswith(('Poss ', 'mkItem')) for t in lines):
        raise SystemExit(f'Unexpected GF response for {text!r} {lines}')
    return lines, lines


def head(tree):
    match = re.search(r'\(mkKind (\w+)\)\)+$', tree)
    return match.group(1) if match else None


results = []
with tempfile.TemporaryDirectory() as build:
    for src in args.grammar.glob('*.gf'):
        shutil.copy(src, build)
    subprocess.run([gf, '-make', 'GraKbc.gf', 'GraPor.gf'], cwd=build, check=True)
    for row in cases:
        phrase, mode = row['phrase'], row['expected']
        if mode not in ('accept','reject','observe') or (mode=='accept' and not row['tree']):
            parser.error(str(row))
        trees, lines = parse(phrase)
        rejected = not trees
        originals = []
        for text in row.get('original_inputs','').split(' | '):
            if text:
                original = trees if text == phrase else parse(text)[0]
                originals.append('accept' if original else 'reject')
        target = row['tree']
        translations = []
        if target and target in trees:
            translations = run('l -lang=GraPor '+target)
        ok = rejected if mode == 'reject' else (
            target in trees and '?' not in ' '.join(trees) and
            (not row['por'] or row['por'] in translations))
        status = 'OBS' if mode == 'observe' else ('PASS' if ok else 'FAIL')
        actual = 'reject' if rejected else 'accept'
        alternatives = {head(t) for t in trees if head(target) and head(t) and head(t) != head(target)}
        results.append(dict(row, actual=actual, status=status, tree_count=len(trees), original_results=" | ".join(originals),
                            other_heads=" | ".join(sorted(alternatives)),
                            response=' | '.join(lines),
                            translation=' | '.join(translations)))
        if args.verbose or status != 'PASS':
            print(status, actual, phrase)
if args.report:
    with args.report.open('w', encoding='utf-8', newline='') as f:
        writer = csv.DictWriter(f, list(results[0]), delimiter='\t', lineterminator='\n')
        writer.writeheader()
        writer.writerows(results)
for status in ('PASS','FAIL','OBS'):
    print(status, sum(r['status']==status for r in results))
raise SystemExit(int(any(r['status']=='FAIL' for r in results)))
