"""Verify the migration at d004624. Optionally join private reports from kadiweu #170."""

import argparse, csv, re, hashlib
from collections import Counter
from pathlib import Path

base = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument(
    "--reports", type=Path, help="Local grammyep-kadiweu-comparison directory"
)
args = parser.parse_args()


def read(path):
    with path.open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def require(cond, msg):
    if not cond:
        raise SystemExit(msg)


def script(name):
    return re.findall(
        '^p .*?"(.*?)"', (base / "attic" / name).read_text(encoding="utf8"), re.M
    )


def lines(p):
    return p.read_text(encoding="utf8").splitlines()


rules = {r["previous"]: r["current"] for r in read(base / "revisions.tsv")}


def norm(t):
    return " ".join(rules.get(w, w) for w in t.split())


cases = {
    r["id"]: lines(base / r["file"])[int(r["line"]) - 1]
    for r in read(base / "cases.tsv")
}
old = script("GraYrl-Pos.gfs")
bank = lines(base.parent / "treebank/GraYrl-Pos.txt")
origins = {
    "yrl-gfs": old,
    "por-gfs": script("GraPor-Pos-GraYrl.gfs"),
    "v1.0.0": bank,
    "8c99279": [norm(t) for t in old],
}
for name in ["GraYrl-Pos-GraPor.gfs", "GraYrl-Pos-GraEng.gfs"]:
    require(script(name) == old, name + " differs")
maps = read(base / "mapping.tsv")
# Preserve the historical IDs but never link retired rows to new stimuli.
retired = {"yrl-p072": norm(old[96]), "yrl-p074": norm(old[26])}
require(not retired.keys() & cases.keys(), "Reused historical ID")
require(not set(retired.values()) & set(cases.values()), "Retired text still active")
for name, ss in origins.items():
    rr = [r for r in maps if r["inventory"] == name]
    require(len(rr) == len(ss), name + " length")
    for i, (r, s) in enumerate(zip(rr, ss), 1):
        if r["disposition"] == "retired-31":
            require(int(r["ordinal"]) == i and retired[r["canonical"]] == norm(s),
                    f"Historical mismatch {name} {i}")
            continue
        require(
            int(r["ordinal"]) == i
            and (
                cases[r["canonical"]] == norm(s)
                if r["canonical"] != "-"
                else norm(s) not in cases.values()
            ),
            f"{name} {i}",
        )
neg = script("GraYrl-Neg.gfs")
audit = read(base / "negative-review.tsv")
require(len(neg) == len(audit) == 171, "negative inventory length")
for i, (r, s) in enumerate(zip(audit, neg), 1):
    require(r["id"] == f"yrl-n{i:03}", "Historical negative ID mismatch")
    if r["status"] == "retired":
        require(r["id"] not in cases and norm(s) not in cases.values(), r["id"])
        require(r["control"] in cases, "Missing control for " + r["id"])
        continue
    k = r["status"].split(":")[1] if r["status"].startswith("alias:") else r["id"]
    require(norm(s) == cases[k], k)
print(
    "Mapped historical positives",
    Counter(r["disposition"] for r in maps if r["inventory"] == "v1.0.0"),
)
print("Negative review", Counter(r["status"].split(":")[0] for r in audit))
if not args.reports:
    raise SystemExit()
report = args.reports
stim = read(report / "stimulus_coverage.tsv")
require(len(stim) == len(bank), "Wrong release")
yrl = {
    r["ordinal"]: r["canonical"] if r["disposition"] == "mapped" else "-"
    for r in maps if r["inventory"] == "v1.0.0"
}
por = {s: k for k, s in cases.items() if k.startswith("por-p")}
pairs = {}
for i, r in enumerate(stim, 1):
    key = r["sent_id"]
    require(
        key == str(i) and bank[i - 1].strip() == r["nheengatu"].strip(),
        "Stimulus mismatch " + key,
    )
    pairs[key] = sorted(
        {
            por[s.strip()]
            for s in r["portuguese_equivalents"].split("||")
            if s.strip() in por
        }
    )
out = base / "results"
out.mkdir(exist_ok=True)
matched = read(report / "kadiweu_matches.tsv")
dest = out / "tbp-links.tsv"
with dest.open("w", encoding="utf8", newline="") as f:
    w = csv.writer(f, delimiter="\t", lineterminator="\n")
    w.writerow(
        "source source_index uid match_type field_role stimulus_id yrl_id por_ids".split()
    )
    for r in matched:
        for number in r["grammyep_sent_ids"].split(","):
            n = number.strip()
            w.writerow(
                [
                    r["source"],
                    r["source_index"],
                    r["uid"],
                    r["match_type"],
                    r["portuguese_field_role"],
                    n,
                    yrl[n] if n else "-",
                    ",".join(pairs[n]) if n else "",
                ]
            )
print(
    "Records", len(matched), "by match type", Counter(r["match_type"] for r in matched)
)
print("Private candidate links:", dest)
