#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Check Kadiwéu possessive NPs and bound roots."""
import argparse
import csv
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--grammar", type=Path, default=here.parent.parent / "grammar")
parser.add_argument("--data", type=Path, default=here / "kbc-np-possessives.tsv")
parser.add_argument("--report", type=Path, help="Save every result and GF response as TSV")
parser.add_argument("--verbose", action="store_true")
args = parser.parse_args()
gf = shutil.which(os.environ.get("GF", "gf"))
if not gf:
    parser.error("Install GF or set GF to its executable path")
gf = str(Path(gf).resolve())
with args.data.open(encoding="utf-8-sig", newline="") as source:
    cases = list(csv.DictReader(source, delimiter="\t"))
if not cases or not (args.grammar / "GraKbc.gf").is_file():
    parser.error("Need test rows and a grammar directory containing GraKbc.gf")
if args.report and args.report.resolve() == args.data.resolve():
    parser.error("Choose a report path different from the input")
rows = []
passed = failed = 0
with tempfile.TemporaryDirectory() as build:
    for module in args.grammar.glob("*.gf"):
        shutil.copy(module, build)
    subprocess.run([gf, "-make", "GraKbc.gf"], cwd=build, check=True)
    for case in cases:
        expected = case["expected"]
        phrase = " ".join(w for w in (case["det"], case["noun"]) if w != "-")
        if expected not in ("accept", "reject", "observe") or not phrase or any(
                c in phrase for c in '"\\\r\n|'):
            parser.error(f"Invalid case {case}")
        output = subprocess.check_output(
            [gf, "-run", "Lex.pgf"], cwd=build, text=True, encoding="utf-8",
            input=f'p -cat=Item -lang=GraKbc "{phrase}"\n').strip()
        if output.startswith("mkItem"):
            actual = "accept"
        elif output.startswith(("The parser failed at token", "The sentence is not complete")):
            actual = "reject"
        else:
            raise SystemExit(f"Unexpected GF response for {phrase!r}: {output!r}")
        if expected == "observe":
            status = "OBS"
        elif expected == actual and case.get("required_tree", "") in output:
            passed += 1
            status = "PASS"
        else:
            failed += 1
            status = "FAIL"
        rows.append(dict(case, phrase=phrase, actual=actual, status=status,
                         response=" | ".join(output.splitlines())))
        if args.verbose or status != "PASS":
            print(f"{status:4} {actual:6} {phrase:25} {case['comment']} (expected {expected})")
if args.report:
    with args.report.open("w", encoding="utf-8", newline="") as dest:
        writer = csv.DictWriter(dest, fieldnames=list(rows[0]), delimiter="\t")
        writer.writeheader()
        writer.writerows(rows)
print(f"{passed} passed, {failed} failed, {len(rows)-passed-failed} observations")
raise SystemExit(int(bool(failed)))
