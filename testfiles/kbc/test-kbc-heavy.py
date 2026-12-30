"""Exercise property predication through the compiled multilingual grammar."""
from pathlib import Path
import shutil
import subprocess
import tempfile


def query(command):
    result = subprocess.run(
        ["gf", "-run", "Lex.pgf"], cwd=work, input=command + "\n",
        text=True, capture_output=True, check=True, timeout=60,
    )
    return set(result.stdout.strip().splitlines())


def parse(language, text):
    return query(f'p -cat=Comment -lang=Gra{language} "{text}"')


def predicate(item, level="Stage", quality="Heavy"):
    return f"Pred Yes ({item}) ({level}LevelState (mkPropQual {quality}))"


with tempfile.TemporaryDirectory() as work:
    for source in (Path(__file__).resolve().parents[2] / "grammar").glob("*.gf"):
        shutil.copy(source, work)
    subprocess.run(
        ["gf", "-make", "GraKbc.gf", "GraPor.gf", "GraYrl.gf"],
        cwd=work, stdout=subprocess.DEVNULL, check=True, timeout=120,
    )
    canoe = "mkItemNonDeitic (TheSG (mkKind Canoe))"
    for language, text in [("Por", "a canoa está pesada"), ("Yrl", "igara i pusé uikú")]:
        assert predicate(canoe) in parse(language, text), text

    for item, subject, forms in [
        (canoe, "niwatece", ("iwaaGadi", "iwaGadi")),
        ("mkItemNonDeitic (ClassifierPL Lying (mkKind Stone))",
         "idiwa wetiadi", ("iwaaGadi", "iwaGadi")),
        ("mkItemDeitic I", "ee", ("idiwaaGadi", "idiwaGadi")),
        # Aspect-neutral projection of ped-gramm-1. No perfective in Pred.
        ("mkItemNonDeitic (ClassifierSG GoingAway (mkKind_ (Poss_ His Canoe)))",
         "ajo liwatece", ("iwaaGadi", "iwaGadi")),
    ]:
        for level in ("Stage", "Ind"):
            tree = predicate(item, level)
            expected = {f"{subject} {form}" for form in forms}
            assert query("l -all -lang=GraKbc " + tree) == expected, tree
            for sentence in expected:
                assert tree in parse("Kbc", sentence), sentence

    for expr in [predicate("mkItemNonDeitic (TheSG (Mod Heavy (mkKind Canoe)))"),
                 predicate("mkItemDeitic YouSG"),
                 predicate("mkItemDeitic I", quality="Happy"),
                 predicate(canoe, quality="(Very Heavy)")]:
        lines = query("l -all -lang=GraKbc " + expr)
        assert lines and all("TODO_" in line for line in lines), expr
    print("Heavy predication and agreement controls passed")
