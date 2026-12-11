#!/usr/bin/env bash
set -euo pipefail

# Backward-compatible filename for the earlier possessive regression suite.
# The suite now uses the automatic-onset metaparadigms.
SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec "$SCRIPT_DIR/test-kbc-metaparadigms.sh" "$@"
