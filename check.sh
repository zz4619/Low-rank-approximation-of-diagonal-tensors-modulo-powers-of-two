#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "${1:-}" in ""|--examples) ;; *) echo "Usage: ./check.sh [--examples]" >&2; exit 2;; esac
lean --version
lake build
log=$(mktemp "${TMPDIR:-/tmp}/dyadic-audit.XXXXXXXX")
trap 'rm -f "$log"' EXIT
lake env lean -DwarningAsError=true Audit.lean > "$log" || { cat "$log"; exit 1; }
cat "$log"
python3 - "$log" <<'PYTHON'
from pathlib import Path
import sys
expected = [line.split()[-1] for line in Path("Audit.lean").read_text().splitlines()
            if line.startswith("#print axioms ")]
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = Path(sys.argv[1]).read_text().splitlines()
if len(lines) != len(expected) or not expected:
    raise SystemExit("Incomplete audit output")
for name, line in zip(expected, lines):
    if line == f"'{name}' does not depend on any axioms":
        continue
    prefix = f"'{name}' depends on axioms: ["
    if not line.startswith(prefix) or not line.endswith("]"):
        raise SystemExit(f"Unexpected audit line for {name}")
    if set(line[len(prefix):-1].split(", ")) - allowed:
        raise SystemExit(f"Unexpected axiom for {name}")
print(f"Checked axiom reports for {len(expected)} declarations.")
PYTHON
for module in Lift Residue Budget Center Data Certificate; do
  echo "Replaying TraceProofs.$module"
  lake env leanchecker "TraceProofs.$module"
done
python3 -B examples/render_data.py
python3 -B examples/check_boundary.py
if [ "${1:-}" = "--examples" ]; then python3 -B examples/construct.py; fi
echo "All requested checks passed."
