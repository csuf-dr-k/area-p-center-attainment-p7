#!/usr/bin/env bash

set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"

export LC_ALL=C

WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

echo "=== TOOLCHAIN ==="

cat lean-toolchain
lean --version
lake --version
python3 --version

echo "=== SOURCE INTEGRITY ==="

sha256sum -c SHA256SUMS.txt

echo "=== INSTALL PINNED DEPENDENCIES ==="

lake exe cache get

echo "=== CHECK DEPENDENCY REVISIONS ==="

python3 -I - <<'PY'
import json
import subprocess
from pathlib import Path

manifest = json.loads(
    Path("lake-manifest.json").read_text()
)

for package in manifest["packages"]:
    directory = Path(".lake/packages") / package["name"]

    actual = subprocess.check_output(
        ["git", "-C", str(directory), "rev-parse", "HEAD"],
        text=True
    ).strip()

    if actual != package["rev"]:
        raise RuntimeError(
            f'{package["name"]}: revision mismatch'
        )

    print(f'PASS: {package["name"]} {actual}')

print("DEPENDENCY VERIFICATION: PASS")
PY

echo "=== BUILD FORMAL PROOF ==="

/usr/bin/time -v lake build

echo "=== AXIOM AUDIT ==="

/usr/bin/time -v lake env lean AxiomAudit.lean \
    2>&1 | tee "$WORK/axiom-audit.txt"

python3 -I scripts/check_axioms.py \
    "$WORK/axiom-audit.txt"

echo "=== INDEPENDENT EXACT PYTHON VERIFICATION ==="

for name in \
    verify_exact_attainment \
    verify_dyadic_python \
    verify_min_cardinality_simple \
    verify_min_cardinality_strong
do
    echo
    echo "--- $name ---"

    python3 -I "certificates/${name}.py" \
        | tee "$WORK/${name}.txt"

    python3 -I scripts/compare_output.py \
        "verification/expected/${name}.txt" \
        "$WORK/${name}.txt"

    echo "PASS: $name"
done

echo "PYTHON VERIFICATION: PASS (4/4)"

echo "=== VERIFY ALL ARTIFACTS UNCHANGED ==="

sha256sum -c SHA256SUMS.txt

echo
echo "============================================"
echo "P7 COMPUTATIONAL CERTIFICATES: PASS"
echo "LEAN KERNEL AND AXIOM AUDIT: PASS"
echo "INDEPENDENT EXACT PYTHON CHECKS: PASS (4/4)"
echo "============================================"
echo
echo "See proof/exact_attainment.tex for the"
echo "conventional continuous covering proof."
