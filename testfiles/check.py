#!/usr/bin/env python3
# -*- coding: utf-8 -*-

"""Run with Python 3 and GF 3.12 on PATH."""
import os
import subprocess
from pathlib import Path
import kadiweu_morphology as morphology

os.chdir(Path(__file__).resolve().parents[1] / "grammar")
gf = os.environ.get("GF", "gf")
subprocess.run([gf, "-make", "GraKbc.gf", "GraPor.gf", "GraYrl.gf"], check=True)

def run(command):
    return subprocess.check_output([gf, "-run", "Lex.pgf"], input=command+"\n",
                                   text=True).strip().splitlines()

def parse(np):
    return run(f'p -cat=Item -lang=GraKbc "{np}"')

roots = dict(da="Standing", ni="Sitting", na="Coming", di="Lying", jo="GoingAway", ca="Absent")
count = 0
for prefix, forms in [("", morphology.build_bare_deictic_form_map()),
                      ("Prox", morphology.build_ng_deictic_form_map())]:
    for root, name in roots.items():
        for noun, gender, sg, pl in [("Canoe","Fem","niwatece","niwateceli"),
                                     ("River","Masc","akiidi","akiititedi")]:
            for number, head in [("Sing",sg),("Plur",pl)]:
                suffix = "SG" if number == "Sing" else "PL"
                tree = f"mkItemNonDeitic ({prefix}Classifier{suffix} {name} (mkKind {noun}))"
                expected = {form+" "+head for form, info in forms.items()
                            if info["deictic_root"] == root and info["number"] == number
                            and (number == "Plur" or info["gender"] == gender)
                            and ("Deixis=Prox" in info["feats"]) == bool(prefix)}
                actual = set(run("l -all -lang=GraKbc "+tree))
                assert expected and actual == expected, (tree, expected, actual)
                for np in expected:
                    assert tree in parse(np), np
                    count += 1
                for lang in ["Por","Yrl"]:
                    result = run("l -lang=Gra"+lang+" "+tree)
                    assert result and "TODO" not in result[0] and ("canoa" if noun=="Canoe" else "rio") in result[0] if lang=="Por" else result and ("igara" if noun=="Canoe" else "paran") in result[0], (tree,result)
for np, fun in [("liGeladi","TheSG"),("niwatece","TheSG"),("niwateceli","ThePL")]:
    assert any(fun in line for line in parse(np)), np
for det in ["naGanoa","nGanoa","ijowa","icawa","idowa","inawa"]:
    assert not any("mkItem" in line for line in parse(det+" niwateceli")), det
print(count, "classifier NP round trips passed, plus bare and negative cases")
