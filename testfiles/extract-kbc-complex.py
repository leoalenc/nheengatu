#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Extract contiguous possessive subtrees, preserving the source tokens."""
import argparse
import csv
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('conllu', type=Path)
parser.add_argument('--output', type=Path, default=Path('kbc-complex-sources.tsv'))
args = parser.parse_args()

def extract(block):
    lines = block.splitlines()
    sid = next(l.split(' = ',1)[1] for l in lines if l.startswith('# sent_id = '))
    words = {}
    for line in lines:
        if line.startswith('#'):
            continue
        fields = line.split('\t')
        if len(fields) != 10:
            raise ValueError((sid,line))
        if fields[0].isdigit():
            words[fields[0]] = fields
    for i,x in words.items():
        h = x[6]
        if x[7]!='nmod:poss' or words[h][3]!='NOUN':
            continue
        if x[3]!='PROPN' and not any(y[6]==h and y[7]=='det' for y in words.values()):
            continue
        ids = {h}
        while True:
            more = {j for j,y in words.items() if y[6] in ids and y[7]!='punct'} - ids
            if not more:
                break
            ids.update(more)
        seq = sorted(ids,key=int)
        if int(seq[-1])-int(seq[0])+1 != len(seq):
            continue
        forms = [words[j][1] for j in seq]
        standard = [next((v.split('=',1)[1] for v in words[j][9].split('|')
                          if v.startswith('StandardForm=')), '_') for j in seq]
        norm = [a if b=='_' else b for a,b in zip(forms,standard)]
        def prepare(tokens):
            s = ' '.join(tokens)
            if words[seq[0]][3]=='DET' and s[0] in 'NAI':
                s = s[0].lower()+s[1:]
            return s
        yield [sid,h,i,','.join(seq),words[h][2],x[2],' '.join(forms),' '.join(standard),
               ' '.join(norm),prepare(forms),prepare(norm)]

rows = [row for b in args.conllu.read_text(encoding='utf-8-sig').strip().split('\n\n')
        if b.strip() for row in extract(b.strip())]
with args.output.open('w',encoding='utf-8',newline='') as f:
    w = csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow('sent_id head possessor ids head_lemma possessor_lemma surface standard_forms normalized original_input phrase'.split())
    w.writerows(rows)
print(len(rows),'links,',len(set(r[-1] for r in rows)),'normalized phrases')
