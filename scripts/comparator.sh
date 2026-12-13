#!/usr/bin/env bash
# Judge Solution.lean against Challenge.lean with the pinned toolchain's `lake comparator`.
# It checks that each theorem named in comparator.json has the same statement in both
# modules, depends only on the permitted axioms, and is accepted by Lean's kernel and by the
# toolchain's bundled independent kernels NanoDa and con-ron.
# Requires bubblewrap (`bwrap`) with unprivileged user namespaces, and a built project.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
if [[ -n ${LEAN_BIN_DIR:-} ]]; then export PATH="$LEAN_BIN_DIR:$PATH"; fi
for program in bwrap lake lean python3; do
  command -v "$program" >/dev/null || { printf 'Missing prerequisite: %s\n' "$program" >&2; exit 2; }
done
prefix=$(lean --print-prefix)
for tool in leanexport nanoda_bin con-ron; do
  [[ -x "$prefix/bin/$tool" ]] || { printf 'The Lean toolchain does not bundle %s\n' "$tool" >&2; exit 2; }
done
mkdir -p .build
# comparator.json stays in the form a registry accepts. The copy used here names the two
# bundled kernels explicitly.
python3 - "$prefix" <<'PY'
import json
import sys
from pathlib import Path

config = json.loads(Path("comparator.json").read_text())
if "external_kernels" in config:
    raise SystemExit("comparator.json must not set external_kernels")
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [f"{sys.argv[1]}/bin/nanoda_bin"],
    "con-ron": [f"{sys.argv[1]}/bin/con-ron"],
}
Path(".build/comparator.json").write_text(json.dumps(config, indent=2) + "\n")
PY
lake comparator --config .build/comparator.json 2>&1 | tee .build/comparator.log
printf '\nCOMPARATOR=PASS\n' | tee -a .build/comparator.log
