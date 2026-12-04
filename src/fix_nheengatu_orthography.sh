#!/usr/bin/env bash
# Fix Nheengatu orthography variants in one or more files.
# Creates a .bak backup of each file before editing.

# Usage: ./fix_nheengatu_orthography.sh file1.txt [file2.txt ...]

if [ $# -eq 0 ]; then
  echo "Usage: $0 file1 [file2 ...]"
  exit 1
fi

for file in "$@"; do
  if [ ! -f "$file" ]; then
    echo "File not found: $file"
    continue
  fi

  echo "Processing $file (backup: ${file}.bak)..."

  sed -i.bak \
    -e 's/aku/akú/g' \
    -e 's/ iku/ ikú/g' \
    -e 's/iandé/yandé/g' \
    -e 's/uaki/uakí/g' \
    -e 's/uri/urí/g' \
    -e 's/aua/awa/g' \
    -e 's/kambi/kambí/g' \
    -e 's/kuá/kwá/g' \
    -e 's/kuara/kwara/g' \
    -e 's/kiuíra/kiwira/g' \
    -e 's/irũmu/irumu/g' \
    -e 's/meiú/meyú/g' \
    -e 's/\bsepiasu\b/sepiasú/g' \
    "$file"
done

echo "✅ All done! Backups saved as *.bak"
