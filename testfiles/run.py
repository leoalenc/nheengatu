"""GrammKYP regression and coverage runner. Python 3.8+ and GF 3.12."""

import argparse, csv, hashlib, json, os, re, shutil, subprocess as sp, tempfile
from collections import defaultdict, Counter
from pathlib import Path as P

home = P(__file__).resolve().parent
root = home.parent
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument(
    "--coverage", action="store_true", help="measure all distinct positive trees"
)
parser.add_argument(
    "--direct", action="store_true", help="disable the revision-specific cache strategy"
)
parser.add_argument(
    "--full-back", action="store_true", help="also reparse nested possessor outputs"
)
parser.add_argument(
    "--regressions", action="store_true", help="also run Kadiwéu regression scripts"
)
parser.add_argument("--timeout", type=int, default=120, help="seconds per GF batch")
args = parser.parse_args()
gf = os.environ.get("GF", "gf")
out = home / "results"
out.mkdir(exist_ok=True)
(out / "run-status.txt").write_text("incomplete\n")


def dump(f, data):
    (out / f).write_text(
        json.dumps(data, ensure_ascii=False, indent=1), encoding="utf8"
    )


def rows(p):
    return list(
        csv.DictReader(p.read_text(encoding="utf8").splitlines(), delimiter="\t")
    )


def run(*cmd, **kw):
    return sp.check_output(cmd, encoding="utf8", **kw)


def digest(x):
    return hashlib.sha256(x).hexdigest()


def git(*a):
    try:
        return run("git", *a, stderr=sp.DEVNULL).strip()
    except (OSError, sp.CalledProcessError):
        return None


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


files = sorted((root / "grammar").glob("*.gf"))
fingerprint = digest(b"".join(p.name.encode() + p.read_bytes() for p in files))
tmp = tempfile.TemporaryDirectory()
b = P(tmp.name)
for f in files:
    shutil.copy(f, b)
run(gf, "-make", "GraPor.gf", "GraYrl.gf", "GraKbc.gf", cwd=b, timeout=args.timeout)


def batch(cmds):
    if len(cmds) > 300:
        return [r for i in range(0, len(cmds), 300) for r in batch(cmds[i : i + 300])]
    data = "".join('ps "___row___"\n' + c + "\n" for c in cmds)
    try:
        res = run(
            gf, "-run", str(b / "Lex.pgf"), input=data, timeout=args.timeout
        ).split("___row___\n")
    except sp.TimeoutExpired:
        dump("timeout.json", cmds)
        raise SystemExit(
            "Batch timeout. See results/timeout.json. No score for this run."
        )
    require(len(res) == len(cmds) + 1 and not res[0], "GF framing error")
    return [list(dict.fromkeys(x.strip().splitlines())) for x in res[1:]]


def commands(lang, ss):
    return [
        "p -cat=Comment -lang=Gra" + lang + " " + json.dumps(s, ensure_ascii=False)
        for s in ss
    ]


def parse(lang, ss):
    ans = batch(commands(lang, ss))
    for ls in ans:
        for x in ls:
            require(
                x.startswith(
                    ("Pred ", "The parser failed", "The sentence is not complete")
                )
                and not (x.startswith("Pred ") and "?" in x),
                "Unexpected GF response: " + x,
            )
    return ans


idx = rows(home / "cases.tsv")
byid = {}
D = {}
sets = {}
errors = []
review = {r["id"]: r["status"] for r in rows(home / "negative-review.tsv")}
files.append(home / "negative-review.tsv")

for lang in ("Por", "Yrl"):
    vocab = set(
        run(
            gf, "-run", str(b / "Lex.pgf"), input="pg -words -lang=Gra" + lang + "\n"
        ).split()
    )
    for sign in ("Pos", "Neg"):
        name = f"Gra{lang}-{sign}"
        p = home / (name + ".txt")
        files.append(p)
        ss = p.read_text(encoding="utf8").splitlines()
        require(
            len(ss) == len(set(ss)) and all(s and s == s.strip() for s in ss),
            name + " duplicate or whitespace",
        )
        entries = [r for r in idx if r["file"] == p.name]
        require(len(ss) == len(entries), name + " index length")
        (out / (name + ".gfs")).write_text(
            "i Gra" + lang + ".gf\n" + "\n".join(commands(lang, ss)) + "\n",
            encoding="utf8",
        )
        D[name] = []
        for i, (r, s, ls) in enumerate(zip(entries, ss, parse(lang, ss)), 1):
            k = r["id"]
            require(
                k not in byid
                and int(r["line"]) == i
                and r["sha256"] == digest(s.encode()),
                "Check cases.tsv at " + k,
            )
            ts = [t for t in ls if t.startswith("Pred ")]
            missing = sorted(set(s.split()) - vocab)
            if sign == "Neg":
                ctrl = byid.get(r["control"])
                require(
                    ctrl
                    and ctrl["file"] == f"Gra{lang}-Pos.txt"
                    and ctrl["trees"]
                    and r["violation"],
                    "Invalid control " + k,
                )
                expected = review[k] if lang == "Yrl" else "test"
                actual = "lexical" if missing else "attachment" if ts else "test"
                if actual != expected or (missing and ts):
                    print(k, "expected", expected, "observed", actual, missing)
                    errors.append(k)
                r["expectation"] = expected
            elif not ts:
                print(k, "unparsed positive", s)
                errors.append(k)
            byid[k] = dict(
                r,
                text=s,
                trees=ts,
                unknown=missing,
                diagnostics=[x for x in ls if x not in ts],
            )
            D[name].append(byid[k])
        print(
            name,
            len(ss),
            "parsed",
            sum(bool(d["trees"]) for d in D[name]),
            "unknown tokens",
            sum(bool(d["unknown"]) for d in D[name]),
            flush=True,
        )
        if sign == "Pos":
            sets[lang] = {t for d in D[name] for t in d["trees"]}
require(len(byid) == len(idx), "Orphan index row")


def check_their():
    # Their indexes the possessor. Neither gender nor number of the head
    # changes the spelling of the postnominal prepositional phrase.
    for noun, forms in (("Path", ("o caminho", "os caminhos")),
                        ("House", ("a casa", "as casas"))):
        for number, head in zip(("SG", "PL"), forms):
            tree = f"mkItemNonDeitic (The{number} (mkKind_ (Poss_ Their {noun})))"
            variants = batch(["l -all -lang=GraPor " + tree])[0]
            # Item includes oblique case forms as well as the citation form.
            for pronoun in ("deles", "delas"):
                text = head + " " + pronoun
                require(text in variants, "Missing realization: " + text)
                parses = batch([f'p -cat=Item -lang=GraPor "{text}"'])[0]
                require(tree in parses, "Missing analysis: " + text)
                det, stem = head.split()
                bad = f"{det} {pronoun} {stem}"
                rejected = batch([f'p -cat=Item -lang=GraPor "{bad}"'])[0]
                failures = ("The parser failed", "The sentence is not complete")
                require(
                    rejected and all(line.startswith(failures) for line in rejected),
                    "Accepted " + bad,
                )
            require(all(v.endswith((" deles", " delas")) for v in variants),
                    f"Unexpected Their forms: {variants}")

    for noun, first in (("Language", 41), ("Word", 87)):
        for offset in (0, 3):
            for control in (False, True):
                key = f"por-p{first + offset + int(control):03}"
                kind = f"mkKind {noun}" if control else f"mkKind_ (Poss_ Their {noun})"
                tree = (
                    "Pred Yes (Poss (mkPsorNP (TheSG (mkKind_ (Poss_ YourSG Brother_Of_Woman)))) "
                    f"(TheSG ({kind}))) (IndLevelState (mkPropQual Beautiful))"
                )
                require(tree in byid[key]["trees"], "Missing possessive analysis: " + key)
    # Picture currently lexicalizes retrato, not quadro. The tree keeps both
    # referents but leaves authorship and ownership to the context (#15).
    phrase = "o retrato dele do teu irmão"
    target = (
        "Poss (mkPsorNP (TheSG (mkKind_ (Poss_ YourSG Brother_Of_Woman)))) "
        "(TheSG (mkKind_ (Poss_ His Picture)))"
    )
    analyses, forms = batch([
        f'p -cat=Item -lang=GraPor "{phrase}"',
        "l -all -lang=GraPor " + target,
    ])
    require(target in analyses and phrase in forms, "Double modifier: " + phrase)
    print("GraPor: 8 Their round trips, 8 negative NPs, 8 clauses and Picture passed")


def check_brothers():
    # Cruz (2011), Appendix III, p. 594. The brother is the possessor
    # of Language/Word. YourSG identifies the addressee in both readings.
    for number, yrl, por in (
        ("SG", "yrl-p073", ((42, 45), (88, 91))),
        ("PL", "yrl-p134", ((221, 222), (223, 224))),
    ):
        other = "yrl-p073" if number == "PL" else "yrl-p134"
        for noun, pair in zip(("Language", "Word"), por):
            tree = (
                f"Pred Yes (Poss (mkPsor_ {number} (Poss_ YourSG Brother_Of_Woman)) "
                f"(TheSG (mkKind {noun}))) (IndLevelState (mkPropQual Beautiful))"
            )
            require(tree not in byid[other]["trees"], "Number mismatch: " + tree)
            for lang, keys in (("Yrl", [yrl]), ("Por", [f"por-p{i:03}" for i in pair])):
                forms = batch([f"l -all -lang=Gra{lang} " + tree])[0]
                for key in keys:
                    require(tree in byid[key]["trees"], "Missing analysis: " + key)
                    require(byid[key]["text"] in forms, "Missing realization: " + key)
    print("Cruz: singular and plural possessor trees passed in both languages")


def group_readings(trees, head, location):
    """Collapse silent determiners and equivalent possessor wrappers only."""
    groups = Counter()
    for t in trees:
        t = re.sub(r"ClassifierSG (Absent|Coming|GoingAway|Lying|Sitting|Standing)\b", "TheSG", t)
        t = t.replace("(mkPsorNP (TheSG (mkKind Woman)))", "(mkPsor SG Woman)")
        t = re.sub(
            r"\(mkPsorNP \(TheSG \(mkKind_ (\(Poss_ \w+ \w+\))\)\)\)",
            r"(mkPsor_ SG \1)", t,
        )
        groups[t] += 1

    # Compare complete normalized trees. No bare single-possessor analysis
    # should surface on a string containing the additional possessive index.
    expected = {}
    place = f"(TheSG (mkKind {location}))"
    for pro in ("Her", "His", "Its"):
        inner = f"(Poss_ {pro} {head})"
        for prep in ("In", "On"):
            pairs = {
                "possessed-subject": (
                    f"(Poss (mkPsor SG Woman) (TheSG (mkKind_ {inner})))",
                    f"(mkItemNonDeitic {place})",
                ),
                "woman-subject": (
                    "(mkItemNonDeitic (TheSG (mkKind Woman)))",
                    f"(Poss (mkPsor_ SG {inner}) {place})",
                ),
            }
            for label, (subject, obj) in pairs.items():
                tree = f"Pred Yes {subject} (IndLevelState (mkPropLoc ({prep} {obj})))"
                expected[tree] = label
    return {
        "families": {label: sum(groups[t] for t, kind in expected.items() if kind == label)
                     for label in sorted(set(expected.values()))},
        "normalized": dict(groups),
        "unexpected": sorted(groups.keys() - expected.keys()),
        "missing": sorted(expected.keys() - groups.keys()),
    }


def check_yrl_negatives():
    report = {}
    for key, head, location, bare in (
        ("yrl-n006", "Canoe", "River", "kunhã igara paranã upé"),
        ("yrl-n007", "House", "City", "kunhã ruka tawa upé"),
    ):
        record = byid[key]
        result = group_readings(record["trees"], head, location)
        report[key] = result
        single = (
            f"Pred Yes (Poss (mkPsor SG Woman) (TheSG (mkKind {head}))) "
            f"(IndLevelState (mkPropLoc (In (mkItemNonDeitic (TheSG (mkKind {location}))))))"
        )
        result["control"] = bare
        result["control_ok"] = single in parse("Yrl", [bare])[0]
        if (result["missing"] or result["unexpected"] or not result["control_ok"]
                or single in record["trees"]):
            errors.append(key)
        print(key, result["families"], len(result["normalized"]), "normalized trees")

    # Diagnostic probes outside the canonical negative denominator.
    # The grammar distinguishes possessive expressions, not coreference.
    for key, control, state in (
        ("maria-food-ind", "yrl-p065", "IndLevelState"),
        ("maria-food-stage", "yrl-p066", "StageLevelState"),
    ):
        phrase = byid[control]["text"].replace("rimbiú", "ximbiú")
        trees = [t for t in parse("Yrl", [phrase])[0] if t.startswith("Pred ")]
        readings = Counter()
        for tree in trees:
            match = re.search(r"\(Poss_ (Her|His|Its) Food\)", tree)
            if match:
                readings[match[1]] += 1
        expected = {
            f"Pred No (Poss (mkPsor SG Maria) (TheSG (mkKind_ (Poss_ {pro} Food)))) "
            f"({state} (mkPropQual Delicious))"
            for pro in ("Her", "His", "Its")
        }
        ok = expected.issubset(trees) and sum(readings.values()) == len(trees)
        report[key] = dict(probe=phrase, control=control, parses=len(trees),
                           readings=readings, passed=ok)
        print(key, len(trees), "parses", dict(readings))
        if not ok:
            errors.append(key)

    require(byid["yrl-n166"]["text"] == "se ximbiú sé", "Check yrl-n166")
    dump("negative-diagnostics.json", report)


check_their()
check_brothers()
check_yrl_negatives()
print("GraYrl-Neg expectations:", dict(Counter(
    d["expectation"] for d in D["GraYrl-Neg"]
)))
dump("inputs.json", byid)
dump(
    "source-summary.json",
    {
        k: dict(
            rows=len(ds),
            expectations=Counter(d.get("expectation", "positive") for d in ds),
            parsed=sum(bool(d["trees"]) for d in ds),
            unknown=sum(bool(d["unknown"]) for d in ds),
            known_vocabulary_rejections=sum(
                not d["trees"] and not d["unknown"] for d in ds
            ),
        )
        for k, ds in D.items()
    },
)
dump(
    "revision.json",
    dict(
        commit=git("rev-parse", "HEAD"),
        status=git("status", "--short", "--branch"),
        gf=run(gf, "--version"),
        arguments=vars(args),
        sha256={
            str(p.relative_to(root)): digest(p.read_bytes())
            for p in files + [home / "cases.tsv", home / "run.py"]
        },
    ),
)
if args.regressions:
    for p in sorted((home / "kbc").glob("test-kbc-*")):
        if p.name == "test-kbc-possessive-paradigms.sh":
            continue
        with (out / (p.name + ".log")).open("w") as f:
            cmd = ["bash" if p.suffix == ".sh" else os.sys.executable, str(p)]
            try:
                status = sp.run(
                    cmd, stdout=f, stderr=sp.STDOUT, timeout=args.timeout
                ).returncode
            except sp.TimeoutExpired:
                status = "timeout"
            print(p.name, status, flush=True)
            if status:
                errors.append(p.name)


def finish():
    if errors:
        raise SystemExit("Regression failures: " + ", ".join(errors))

    (out / "run-status.txt").write_text(
        "completed with coverage\n" if args.coverage else "completed source checks\n"
    )


if not args.coverage:
    finish()
    raise SystemExit()
sets["Union"] = sets["Por"] | sets["Yrl"]
T = sorted(sets["Union"])


# Poss reads only psor.s and psor.n. Cache the string and use a same-number slot.
def factor(t):
    if "mkPsorNP" not in t:
        return t, None, None
    i = t.index("mkPsorNP")
    n = 1
    for j in range(i, len(t)):
        n += (t[j] == "(") - (t[j] == ")")
        if not n:
            break
    p = t[i:j]
    pl = p.split()[1].endswith("PL") or p.split()[1] in ("(These", "(Those")
    return (
        t[:i] + ("mkPsor PL Canoe" if pl else "mkPsor SG Maria") + t[j:],
        p,
        "niwateceli" if pl else "Maria",
    )


def lin(keys):
    keys = sorted(set(keys))
    return dict(zip(keys, batch(["l -all -lang=GraKbc " + t for t in keys])))


def splitargs(s):
    n = 0
    i = 0
    a = []
    for j, c in enumerate(s + " "):
        n += (c == "(") - (c == ")")
        if c == " " and n == 0:
            x = s[i:j]
            a.append(x[1:-1] if x.startswith("(") else x)
            i = j + 1
    return a


def unpack(t):
    _, pol, item, state = splitargs(t)
    prop = splitargs(state)[1]
    if "mkPropLoc" in prop:
        loc = splitargs(splitargs(prop)[1])
        if len(loc) == 2:
            return item, pol, loc[1], "TODO_" + loc[0].upper()
    return item, pol, state, ""


if (
    args.direct
    or fingerprint != "4b4d90952a939774146e1c8da88a4ffb830850b2b104fd213d7e828dfd673a94"
):
    V = lin(T)
else:
    # Standalone states lose subject agreement. Ask GF directly for
    # personal subjects and predicates with person or number contrasts.
    direct = {t for t in T if re.search(r"\b(Heavy|Happy|Red)\b", t) or splitargs(t)[2].startswith("mkItemDeitic")}
    pieces = {t: unpack(t) for t in T if t not in direct}
    whole = T
    T = sorted({a for item, pol, state, _ in pieces.values() for a in (item, state)})
    print("pieces", len(T))
    parts = {t: factor(t) for t in T}
    q = lin(p for _, p, _ in parts.values() if p)
    print("psors", len(q), flush=True)
    w = lin(x for x, p, _ in parts.values() if not p or q[p])
    V = {}
    for t, (x, p, m) in parts.items():
        if not p:
            V[t] = w[x]
            continue
        a = w.get(x, [])
        if q[p] and any(v.split().count(m) != 1 for v in a):
            V[t] = lin([t])[t]
            continue
        V[t] = sorted({v.replace(m, s) for v in a for s in q[p]})
    V = {
        t: sorted(
            {
                " ".join(" ".join([i, "aG" if pol == "No" else "", s, m]).split())
                for i in V[item]
                for s in V[state]
            }
        )
        for t, (item, pol, state, m) in pieces.items()
    }
    V.update(lin(sorted(direct)))
    T = whole
dump("variants.json", V)
print(
    "meta",
    sum("?" in t for t in T),
    Counter(
        x for a in V.values() for x in a if "error" in x or "expression" in x
    ).most_common(3),
)


def clean(x):
    return x and not re.search(r"TODO|\?|\[|\]|nonExist", x)


U = {t: [x for x in a if clean(x)] for t, a in V.items()}
S = sorted(set(sum(U.values(), [])))
for vs in V.values():
    for v in vs:
        require(
            not re.search(
                r"Couldn't|error|unknown function|expression:|not in scope", v, re.I
            ),
            "GF linearization error " + v,
        )
targets = (
    S if args.full_back else sorted({x for t in T if "mkPsorNP" not in t for x in U[t]})
)
R = dict(zip(targets, parse("Kbc", targets)))
dump("back.json", R)


def recovery(t):
    if not U[t]:
        return "no-output"
    if any(t in R.get(x, []) for x in U[t]):
        return "recovered"
    return "pending" if any(x not in R for x in U[t]) else "divergent"


B = {t: recovery(t) for t in T}
dump("trees.json", {t: dict(variants=V[t], usable=U[t], recovery=B[t]) for t in T})
matrix = [
    "suite\tfunction\ttrees\tblank\tincomplete\tusable\trecovered\tpending\tdivergent"
]
summary = {}
for lang, A in sets.items():
    ds = (
        D["Gra" + lang + "-Pos"]
        if lang != "Union"
        else D["GraPor-Pos"] + D["GraYrl-Pos"]
    )
    summary[lang] = dict(
        rows=len(ds),
        parsed=sum(bool(d["trees"]) for d in ds),
        any_complete=sum(any(U[t] for t in d["trees"]) for d in ds),
        all_complete=sum(
            bool(d["trees"]) and all(U[t] for t in d["trees"]) for d in ds
        ),
        trees=len(A),
        complete=sum(bool(U[t]) for t in A),
        blank=sum(not V[t] for t in A),
        recovery=Counter(B[t] for t in A),
    )
    print(lang, summary[lang])
    F = defaultdict(list)
    for t in A:
        for w in set(re.findall(r"\w+", t)):
            F[w].append(t)
    for w, a in sorted(F.items()):
        n = sum(not V[t] for t in a)
        u = sum(bool(U[t]) for t in a)
        matrix.append(
            "\t".join(
                map(
                    str,
                    [lang, w, len(a), n, len(a) - n - u, u]
                    + [
                        sum(B[t] == status for t in a)
                        for status in ("recovered", "pending", "divergent")
                    ],
                )
            )
        )
(out / "matrix.tsv").write_text("\n".join(matrix) + "\n", encoding="utf8")
summary["shared"] = len(sets["Por"] & sets["Yrl"])
dump("coverage.json", summary)
finish()
