#!/usr/bin/env bash
set -euo pipefail

# Compile a clean copy of the source and verify generation/parsing with GF.
TEST_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
PROJECT_ROOT=$(cd "$TEST_DIR/.." && pwd)
# Support both the standalone archive (GF sources beside testfiles/) and the
# GrammYEP checkout (GF sources under grammar/).
if [[ -f "$PROJECT_ROOT/grammar/GraKbc.gf" ]]; then
  GRAMMAR_DIR="$PROJECT_ROOT/grammar"
else
  GRAMMAR_DIR="$PROJECT_ROOT"
fi
GF=${GF:-gf}
if ! command -v "$GF" >/dev/null 2>&1; then
  echo "GF executable not found: $GF (set GF=/path/to/gf if needed)" >&2
  exit 127
fi

TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
if [[ ! -f "$GRAMMAR_DIR/GraKbc.gf" || ! -f "$GRAMMAR_DIR/OperKbc.gf" ]]; then
  echo "Could not find GraKbc.gf and OperKbc.gf in $GRAMMAR_DIR" >&2
  echo "Put this script in the repository's testfiles/ directory, or beside the bundled GF sources." >&2
  exit 2
fi
cp "$GRAMMAR_DIR"/*.gf "$TMP"/
cd "$TMP"

"$GF" -make GraKbc.gf >compile.log 2>&1 || {
  cat compile.log >&2
  exit 1
}

cat >regression.gfs <<'GFEOF'
i -retain GraKbc.gf
cc -table kbcNounC KbcOptional "Geladi" "Gelatedi" KbcMasc
cc -table kbcNounIInitial KbcBound "iGeladi" "iGelatedi" KbcMasc
cc -table kbcNounV KbcBound "acilo" "acilodi" KbcMasc
cc -table kbcNounIInitial KbcBound "iwigo" "iwicidi" KbcMasc
cc -table kbcNounC KbcBound "nioxoa" "nioxoadipi" KbcMasc
cc -table kbcNounC KbcBound "naigi" "naicoli" KbcMasc
cc -table kbcNounPluralOnlyV KbcBound "otiidi"
p -cat=Item -lang=GraKbc "iGeladi"
p -cat=Item -lang=GraKbc "iwigo"
p -cat=Item -lang=GraKbc "liGeladi"
p -cat=Item -lang=GraKbc "João liGeladi"
p -cat=Item -lang=GraKbc "liGeladi João"
p -cat=Item -lang=GraKbc "nioxoa"
p -cat=Item -lang=GraKbc "weiigi"
l -lang=GraKbc (mkItemNonDeitic (ThePL (mkKind_ (Poss_ His Milk))))
p -cat=Item -lang=GraKbc "lotiidi"
q
GFEOF
"$GF" < regression.gfs >regression.out 2>&1

expect() {
  if ! grep -Fq -- "$1" regression.out; then
    echo "FAIL: expected GF output to contain: $1" >&2
    cat regression.out >&2
    exit 1
  fi
}

# The source has no nested duplicate form lists in the lexical entries.
if grep -Eq 'kbcNounSmart|kbcNoun(C|V|IInitial) [^;]*\(kbcPossessive' GraKbc.gf; then
  echo "FAIL: redundant nested possessive paradigm in GraKbc.gf" >&2
  exit 1
fi
# C-initial paradigm: generic consonant-initial stem (not the House root).
# Person-number analyses remain distinct despite syncretism.
expect 'KbcP1Sg => iGeladi'
expect 'KbcP2Sg => GaGeladi'
expect 'KbcP2Pl => GaGeladi'
expect 'KbcP3Sg => liGeladi'
expect 'KbcP3Pl => liGeladi'
expect 'KbcP1Pl => GoGeladi'
expect 'Oper.Pl => OperKbc.KbcP1Sg => iGelatedi'
expect 'Oper.Pl => OperKbc.KbcP2Pl => GaGelatedi'
expect 'Oper.Pl => OperKbc.KbcP3Pl => liGelatedi'
# N-initial C stems: XFST deletes l before n, with no epenthetic i.
expect 'KbcP2Sg => Ganioxoa'
expect 'KbcP3Sg => nioxoa'
expect 'KbcP3Pl => nioxoa'
expect 'Oper.Pl => OperKbc.KbcP3Sg => nioxoadipi'
expect 'Oper.Pl => OperKbc.KbcP3Pl => nioxoadipi'
expect 'KbcP3Sg => naigi'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ Her Brother_Of_Woman)))'
# V-initial paradigm: head.
expect 'KbcP1Sg => yacilo'
expect 'KbcP2Sg => Gadacilo'
expect 'KbcP3Sg => lacilo'
expect 'KbcP1Pl => Godacilo'
# I-initial paradigm: picture/spirit; 1SG i- coalesces with root-initial i.
expect 'KbcP1Sg => iwigo'
expect 'KbcP2Sg => Gadiwigo'
expect 'KbcP3Sg => liwigo'
expect 'KbcP1Pl => Godiwigo'
# Parsing remains connected to the intended interlingua, with both NP orders.
expect 'KbcP1Sg => iGeladi'
expect 'KbcP2Sg => GadiGeladi'
expect 'KbcP2Pl => GadiGeladi'
expect 'KbcP3Sg => liGeladi'
expect 'KbcP3Pl => liGeladi'
expect 'KbcP1Pl => GodiGeladi'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ My House)))'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ My Picture)))'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ Her House)))'
expect 'Poss (mkPsor SG John) (TheSG (mkKind House))'
expect 'mkItemNonDeitic (TheSG (mkKind River))'
# Milk is plural-only; all its forms follow the shared V-initial rule.
expect 'KbcP1Sg => yotiidi'
expect 'KbcP2Sg => Gadotiidi'
expect 'KbcP2Pl => Gadotiidi'
expect 'KbcP3Sg => lotiidi'
expect 'KbcP3Pl => lotiidi'
expect 'KbcP1Pl => Godotiidi'
expect 'lotiidi'
expect 'mkItemNonDeitic (ThePL (mkKind_ (Poss_ Her Milk)))'
expect 'mkItemNonDeitic (ThePL (mkKind_ (Poss_ His Milk)))'
if grep -Eq 'mkItemNonDeitic \(TheSG \(mkKind (House|Picture)\)\)' regression.out; then
  echo "FAIL: bound nouns received an unpossessed parse" >&2
  cat regression.out >&2
  exit 1
fi
if grep -Fq 'TheSG (mkKind Milk)' regression.out; then
  echo "FAIL: pluralia tantum Milk received a singular parse" >&2
  cat regression.out >&2
  exit 1
fi

echo "PASS: GF compiled; C-, V-, I-, and n-initial possessive paradigms checked; bound forms reject bare analyses; possessive NPs parse in both orders; River is bare-licensed; Milk is plural-only."
