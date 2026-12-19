#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Check reverse Item parsing and default Kadiwéu translations with GF 3.12."""
import os
from pathlib import Path
import subprocess
import tempfile
import shutil

source = Path(__file__).resolve().parents[1] / "grammar"
gf = shutil.which(os.environ.get("GF", "gf"))
if not gf:
    raise SystemExit("Set GF to the path of the gf executable.")
gf = str(Path(gf).resolve())
roots = "Standing Sitting Coming Lying GoingAway Absent".split()


def check(command, expected):
    result = subprocess.check_output([gf, "-run", "Lex.pgf"], cwd=build,
                                     input=command+"\n", text=True)
    actual = result.strip().splitlines()
    if sorted(actual) != sorted(expected):
        raise SystemExit(f"{command}\nExpected {expected}\nReceived {actual}")


cases = [
    ("Por", "Egg", "SG", "o ovo", ["este ovo"], "nigetegi", "ida ini ina idi ijo ica"),
    ("Por", "Egg", "PL", "os ovos", ["estes ovos"], "nigetedi", "idoa iniwa inoa idiwa ijoa icoa"),
    ("Yrl", "Canoe", "SG", "igara", ["kwá igara"], "niwatece", "ada ani ana adi ajo aca"),
    ("Yrl", "Canoe", "PL", "igara-itá", ["kwá-itá igara", "kwá igara-itá"],
     "niwateceli", "idoa iniwa inoa idiwa ijoa icoa"),
]
count = 0
with tempfile.TemporaryDirectory() as build:
    for module in source.glob("*.gf"):
        shutil.copy(module, build)
    subprocess.run([gf, "-make", "GraKbc.gf", "GraPor.gf", "GraYrl.gf"],
                   cwd=build, check=True)
    for lang, noun, number, plain, demonstratives, head, forms in cases:
        for phrase in [plain] + demonstratives:
            prox = phrase != plain
            fun = ("Prox" if prox else "") + "Classifier" + number
            generic = ("This" if number == "SG" else "These") if prox else "The" + number
            constructors = [fun+" "+root for root in roots] + [generic]
            trees = [f"mkItemNonDeitic ({c} (mkKind {noun}))" for c in constructors]
            command = f'p -lang=Gra{lang} -cat=Item "{phrase}"'
            check(command, trees)
            translations = [(("n"+f[0]+"G") if prox else "")+f+" "+head for f in forms.split()]
            if not prox:
                translations.append(head)
            check(command+" | l -lang=GraKbc", translations)
            count += 1
print(f"Passed {count} reverse parses and {count} translation sets.")
