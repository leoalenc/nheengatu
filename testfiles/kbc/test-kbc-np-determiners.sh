#!/usr/bin/env bash
set -euo pipefail

TEST_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
PROJECT_ROOT=$(cd "$TEST_DIR/../.." && pwd)
GRAMMAR_DIR="$PROJECT_ROOT/grammar"
GF=${GF:-gf}
if ! command -v "$GF" >/dev/null 2>&1; then
  echo "GF executable not found: $GF (set GF=/path/to/gf if needed)" >&2
  exit 127
fi
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
cp "$GRAMMAR_DIR"/*.gf "$TMP"/
cd "$TMP"
"$GF" -make GraPor.gf GraYrl.gf GraKbc.gf >compile.log 2>&1 || { cat compile.log >&2; exit 1; }
"$GF" -s < "$TEST_DIR/kbc-np-determiners.gfs" >regression.out 2>&1
expect() {
  if ! grep -Fq -- "$1" regression.out; then
    echo "FAIL: expected GF output to contain: $1" >&2
    cat regression.out >&2
    exit 1
  fi
}
expect 'ijo weiigi'
expect 'mkItemNonDeitic (ClassifierSG GoingAway (mkKind Canoe))'
expect 'ijoa nigetedi'
expect 'ijoa wetiadi'
expect 'niwatece'
expect 'liGeladi'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ Her House)))'
expect 'mkItemNonDeitic (ThePL (mkKind Egg))'
expect 'mkItemNonDeitic (TheSG (mkKind Canoe))'
expect 'mkItemNonDeitic (TheSG (mkKind_ (Poss_ His House)))'
expect 'TheSG (mkKind Lake)'
expect 'TheSG (mkKind Canoe)'
expect 'ThePL (mkKind Egg)'
expect 'ThePL (mkKind Stone)'
expect 'a casa dela'
expect 'a casa dele'
expect 'a canoa'
echo "PASS: overt and silent determiners parse; GoingAway agrees with noun gender, plural is neutralized, and silent Kadiwéu NPs translate to Portuguese."
