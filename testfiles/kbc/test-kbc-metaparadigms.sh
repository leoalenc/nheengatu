#!/usr/bin/env bash
set -euo pipefail

TEST_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
PROJECT_ROOT=$(cd "$TEST_DIR/../.." && pwd)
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
for f in GraKbc.gf OperKbc.gf; do
  if [[ ! -f "$GRAMMAR_DIR/$f" ]]; then
    echo "Missing $f in $GRAMMAR_DIR" >&2
    exit 2
  fi
done

TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
cp "$GRAMMAR_DIR"/*.gf "$TMP"/
cd "$TMP"
"$GF" -make GraKbc.gf >compile.log 2>&1 || {
  cat compile.log >&2
  exit 1
}

cat >regression.gfs <<'GFEOF'
i -retain GraKbc.gf
cc -table kbcBoundMasc "Geladi" "Gelatedi"
cc -table kbcBoundMasc "acilo" "acilodi"
cc -table kbcBoundMasc "efoo" "efodi"
cc -table kbcBoundMasc "ufoo" "ufodi"
cc -table kbcNounAuto KbcBound "Geladi" "acilodi" KbcMasc
cc -table kbcBoundMasc "iwigo" "iwicidi"
cc -table kbcBoundFem "watece" "wateceli"
cc -table kbcBoundMasc "nioxoa" "nioxoadipi"
cc -table kbcFreeMasc "naigi" "naicoli"
cc -table kbcBoundFem "odawa" "odawadi"
cc -table kbcFreeMasc "weiigi" "weiicitedi"
cc -table kbcFreeFem "afoo" "efoo"
cc -table River
cc -table kbcNounPluralOnly KbcBound "otiidi"
p -cat=Item -lang=GraKbc "iGeladi"
p -cat=Item -lang=GraKbc "iwigo"
p -cat=Item -lang=GraKbc "niwigo"
p -cat=Item -lang=GraKbc "niwicidi"
p -cat=Item -lang=GraKbc "niwatece"
p -cat=Item -lang=GraKbc "niwateceli"
p -cat=Item -lang=GraKbc "liGeladi"
p -cat=Item -lang=GraKbc "João liGeladi"
p -cat=Item -lang=GraKbc "liGeladi João"
p -cat=Item -lang=GraKbc "nioxoa"
p -cat=Item -lang=GraKbc "weiigi"
p -cat=Item -lang=GraKbc "akiidi"
p -cat=Item -lang=GraKbc "nakiidi"
p -cat=Item -lang=GraKbc "iniweiigi"
p -cat=Item -lang=GraKbc "Ganiweiigi"
p -cat=Item -lang=GraKbc "niweiigi"
p -cat=Item -lang=GraKbc "Goniweiigi"
p -cat=Item -lang=GraKbc "lotiidi"
p -cat=Item -lang=GraKbc "notiidi"
p -cat=Item -lang=GraKbc "waaca lotiidi"
l -lang=GraKbc (mkItemNonDeitic (ThePL (mkKind_ (Poss_ Her Milk))))
l -lang=GraKbc (mkItemNonDeitic (ThePL (mkKind_ (Poss_ His Milk))))
q
GFEOF
"$GF" -s < regression.gfs >regression.out 2>&1

expect() {
  if ! grep -Fq -- "$1" regression.out; then
    echo "FAIL: expected GF output to contain: $1" >&2
    cat regression.out >&2
    exit 1
  fi
}
# Ensure lexical entries use the metaparadigms rather than the removed
# onset-specific constructors or duplicated nested possessive forms.
if grep -Eq 'kbcNounSmart|kbcNoun(C|V|IInitial)|kbcPossessive(C|V|IInitial)' GraKbc.gf; then
  echo "FAIL: GraKbc.gf still uses a removed or redundant onset-specific constructor" >&2
  exit 1
fi
# Automatic onset choice for each ASCII vowel plus C and n-initial stems.
expect 'KbcP1Sg => iGeladi'
expect 'KbcP2Sg => GaGeladi'
expect 'KbcP3Sg => liGeladi'
expect 'KbcP1Pl => GoGeladi'
expect 'KbcP2Pl => GaGeladi'
expect 'KbcP3Pl => liGeladi'
expect 'KbcP1Sg => yacilo'
expect 'KbcP1Sg => yefoo'
expect 'KbcP1Sg => yufoo'
# The lemma and explicit plural base are classified independently.
expect 'KbcP1Sg => iGeladi'
expect 'KbcP1Sg => yacilodi'
expect 'KbcP2Sg => Gadacilo'
expect 'KbcP3Sg => lacilo'
expect 'KbcP1Pl => Godacilo'
expect 'KbcP2Pl => Gadacilo'
expect 'KbcP3Pl => lacilo'
expect 'KbcP1Sg => iwigo'
expect 'KbcP2Sg => Gadiwigo'
expect 'KbcP3Sg => liwigo'
expect 'KbcP1Pl => Godiwigo'
expect 'KbcP2Pl => Gadiwigo'
expect 'KbcP3Pl => liwigo'
expect 'KbcP2Sg => Ganioxoa'
expect 'KbcP3Sg => nioxoa'
expect 'KbcP3Pl => nioxoadipi'
expect 'KbcP3Sg => naigi'
expect 'KbcP3Pl => naicoli'
# Distinct possessor-number analyses retain syncretic forms.
expect 'KbcP2Pl => Gadacilo'
expect 'KbcP3Pl => lacilo'
# The convenience wrappers encode gender and boundness without exposing onset.
expect 'g . OperKbc.KbcMasc'
expect 'g . OperKbc.KbcFem'
# Bound roots expose n-prefixed free forms; their unprefixed roots stay hidden.
expect 's . Oper.Sg => niGeladi'
expect 's . Oper.Pl => niGelatedi'
expect 's . Oper.Sg => niwigo'
expect 's . Oper.Pl => niwicidi'
expect 's . Oper.Sg => niwatece'
expect 's . Oper.Pl => niwateceli'
# The general constructor keeps optional possession independent of gender,
# and selects the free-noun Table 2 prefix set automatically.
expect 's . Oper.Sg => weiigi'
# Free-noun vowel-initial prefixes (Table 2) are selected automatically.
expect 'KbcP1Sg => inafoo'
expect 'KbcP2Sg => Ganafoo'
expect 'KbcP3Sg => nafoo'
expect 'KbcP1Pl => Gonafoo'
expect 'KbcP2Pl => Ganafoo'
expect 'KbcP3Pl => nafoo'
expect 'KbcP1Sg => inefoo'
expect 'KbcP2Sg => Ganefoo'
expect 'KbcP3Sg => nefoo'
expect 'KbcP1Pl => Gonefoo'
expect 'KbcP2Pl => Ganefoo'
expect 'KbcP3Pl => nefoo'
expect 'poss . Oper.Sg => OperKbc.KbcP1Sg => iniweiigi'
expect 'poss . Oper.Sg => OperKbc.KbcP2Sg => Ganiweiigi'
expect 'poss . Oper.Sg => OperKbc.KbcP3Sg => niweiigi'
expect 'poss . Oper.Sg => OperKbc.KbcP1Pl => Goniweiigi'
expect 'poss . Oper.Sg => OperKbc.KbcP2Pl => Ganiweiigi'
expect 'poss . Oper.Sg => OperKbc.KbcP3Pl => niweiigi'
expect 'poss . Oper.Pl => OperKbc.KbcP1Sg => iniweiicitedi'
expect 'poss . Oper.Pl => OperKbc.KbcP2Sg => Ganiweiicitedi'
expect 'poss . Oper.Pl => OperKbc.KbcP3Sg => niweiicitedi'
expect 'poss . Oper.Pl => OperKbc.KbcP1Pl => Goniweiicitedi'
expect 'poss . Oper.Pl => OperKbc.KbcP2Pl => Ganiweiicitedi'
expect 'poss . Oper.Pl => OperKbc.KbcP3Pl => niweiicitedi'
expect 'mkItemNonDeitic (TheSG (mkKind River))'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ My Lake)))'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ YourSG Lake)))'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ YourPL Lake)))'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ Her Lake)))'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ His Lake)))'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ Its Lake)))'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ Their Lake)))'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ Our Lake)))' 
# Plural-only Milk remains singular-defective and gets an n-prefixed
# free-noun form from its plural root.
expect 's . Oper.Sg => Predef.nonExist'
expect 's . Oper.Pl => notiidi'
expect 'KbcP1Sg => yotiidi'
expect 'KbcP2Sg => Gadotiidi'
expect 'KbcP3Sg => lotiidi'
expect 'lotiidi'
expect 'KbcP1Pl => Godotiidi'
expect 'g . OperKbc.KbcGenderUnknown'
expect 'mkItemNonDeitic (ThePL (mkKind_ (Poss_ Her Milk)))'
expect 'mkItemNonDeitic (ThePL (mkKind_ (Poss_ His Milk)))'
expect 'Poss (mkPsor SG Cow) (ThePL (mkKind Milk))'
# Parsing checks root/possessor analyses and both possessor orders.
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ My House)))'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ My Picture)))'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ Her Brother_Of_Woman)))'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ Her House)))'
expect 'Poss (mkPsor SG John) (TheSG (mkKind House))'
expect 'Poss (mkPsor SG Cow) (ThePL (mkKind Milk))'
expect 'mkItemNonDeitic (TheSG (mkKind River))'
expect 'mkItemNonDeitic (TheSG (mkKind Canoe))'
expect 'mkItemNonDeitic (ThePL (mkKind Canoe))'
expect 'mkItemNonDeitic (TheSG (mkKind Picture))'
expect 'mkItemNonDeitic (ThePL (mkKind Picture))'
if grep -Eq 'TheSG .*Milk' regression.out; then
  echo "FAIL: pluralia tantum Milk received a singular parse" >&2
  cat regression.out >&2
  exit 1
fi

echo "PASS: GF compiled; n-prefixed free forms for bound roots (singular and plural), personal possessive paradigms, automatic onset selection, bound/free noun wrappers, n-initial deletion, optional bare forms, plurale tantum, and possessive parse regressions checked."
