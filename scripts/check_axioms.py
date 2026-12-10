"""Validate the complete p=7 theorem axiom audit."""

import re
import sys
from pathlib import Path

expected = {
    "checkBox_sound",
    "certificate",
    "two_layouts_cover",
    "every_fifteen_points",
    "covered_iff_distance",
    "rational_bound_strict",
    "seven_facilities",
}

allowed = {
    "propext",
    "Classical.choice",
    "Quot.sound",
}

text = Path(sys.argv[1]).read_text()

pattern = (
    r"'P7\.(\w+)'\s+"
    r"(?:depends on axioms:\s*\[([^\]]*)\]"
    r"|does not depend on any axioms)"
)

verified = set()

for theorem, raw_axioms in re.findall(
    pattern, text, flags=re.DOTALL
):
    axioms = {
        x.strip()
        for x in raw_axioms.split(",")
        if x.strip()
    }

    if theorem not in expected:
        raise RuntimeError(f"Unexpected theorem: {theorem}")

    if theorem in verified:
        raise RuntimeError(f"Duplicate theorem: {theorem}")

    if not axioms <= allowed:
        raise RuntimeError(
            f"{theorem}: unexpected axioms {axioms - allowed}"
        )

    verified.add(theorem)

    print(
        f"PASS: {theorem}: "
        f"{', '.join(sorted(axioms)) or 'none'}"
    )

if verified != expected:
    raise RuntimeError(
        f"Missing theorems: {expected - verified}"
    )

print(f"AXIOM AUDIT: PASS ({len(verified)}/{len(expected)})")
