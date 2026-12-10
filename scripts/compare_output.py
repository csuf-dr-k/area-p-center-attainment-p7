"""Compare verification outputs, ignoring only elapsed time."""

import difflib
import re
import sys
from pathlib import Path

def normalize(path):
    return [
        line
        for line in Path(path).read_text().splitlines()
        if not re.fullmatch(
            r"Time = [0-9]+(?:\.[0-9]+)? seconds",
            line
        )
    ]

expected = normalize(sys.argv[1])
actual = normalize(sys.argv[2])

if expected != actual:
    print("\n".join(
        difflib.unified_diff(
            expected,
            actual,
            fromfile=sys.argv[1],
            tofile=sys.argv[2],
            lineterm=""
        )
    ))

    raise SystemExit("OUTPUT VERIFICATION: FAIL")

print(f"OUTPUT VERIFICATION: PASS ({sys.argv[2]})")
