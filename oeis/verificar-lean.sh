#!/usr/bin/env bash
set -eu -o pipefail
cd "$(dirname "$0")/.."

# Lake supplies the pinned mathlib and Lean environment to all certificates.
lake env bash -euo pipefail -c '
  lean --version
  # Keep discovery in the pipeline so pipefail sees find and sort errors.
  find oeis -type f -name "*.lean" -print0 | LC_ALL=C sort -z | {
    checked=0
    while IFS= read -r -d "" proof; do
      printf "\n%s\n" "$proof"
      lean -j 1 --error=warning "$proof" </dev/null
      ((++checked))
    done
    if (( checked == 0 )); then
      echo "No se encontraron certificados .lean en oeis/" >&2
      exit 1
    fi
  }
'
