#!/usr/bin/env bash
# Rebuild the project and check statement fidelity and axiom dependencies.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
if [[ -n ${LEAN_BIN_DIR:-} ]]; then export PATH="$LEAN_BIN_DIR:$PATH"; fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
mkdir -p .build
rm -f .build/kernel-check.log .build/verification.json
started=$(date -u '+%Y-%m-%dT%H:%M:%SZ')

run() {
  printf '\n$'
  printf ' %q' "$@"
  printf '\n'
  "$@"
}

verify() (
  set -euo pipefail
  run date -u '+%Y-%m-%dT%H:%M:%SZ'
  run lean --version
  run lake --version
  run python3 scripts/audit.py pins
  run sha256sum --check --quiet SOURCE_SHA256SUMS
  run python3 scripts/audit.py sources
  run lake clean astra963
  run lake build Astra963 FormalConjecturesVendored Verification Challenge Solution
  run lake env lean --trust=0 scripts/ExactStatements.lean
  if [[ ${1:-} == --replay ]]; then
    run env LEAN_NUM_THREADS=1 lake env leanchecker -v Astra963
    run env LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Astra963.Three
    printf '\nKERNEL_REPLAY=PASS\nFRESH_REPLAY=PASS\n'
  fi
  printf '\n$ lake env lean --trust=0 scripts/PrintAxioms.lean\n'
  lake env lean --trust=0 scripts/PrintAxioms.lean | tee .build/kernel-check.log
  run python3 scripts/audit.py axioms .build/kernel-check.log
  printf '\nFULL_REBUILD=PASS\n'
)

set +e
verify "$@" 2>&1 | tee .build/verification.log
codes=("${PIPESTATUS[@]}")
code=${codes[0]}
if (( codes[1] != 0 )); then code=${codes[1]}; fi
finished=$(date -u '+%Y-%m-%dT%H:%M:%SZ')
python3 scripts/audit.py record "$code" "$started" "$finished" || code=1
printf '\nVERIFY_EXIT_CODE=%s\n' "$code" | tee -a .build/verification.log || exit 1
exit "$code"
