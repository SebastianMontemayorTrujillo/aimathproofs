#!/usr/bin/env bash
set -eu -o pipefail
cd "$(dirname "$0")/.."

# Lake supplies the pinned mathlib and Lean environment to all certificates.
lake env bash -euo pipefail -c '
  lean --version
  while IFS= read -r -d "" proof; do
    printf "\n%s\n" "$proof"
    lean -j 1 --error=warning "$proof"
  done < <(find oeis -type f -name "*.lean" -print0 | LC_ALL=C sort -z)
'
