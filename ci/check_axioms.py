"""Check the complete output of the three #print axioms commands."""

import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
expected = {
    "R42.main",
    "R42.every_composite",
    "R42.triangle_nontrivial",
}

for line in sys.stdin:
    print(line, end="")
    match = re.fullmatch(
        r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
        line.strip(),
    )
    if not match or match[1] not in expected:
        sys.exit(f"Unexpected or duplicate axiom report: {line.strip()}")
    expected.remove(match[1])
    axioms = match[2].split(", ") if match[2] else []
    if len(axioms) != len(set(axioms)) or not set(axioms) <= ALLOWED:
        sys.exit(f"Unexpected axioms for {match[1]}: {axioms}")

if expected:
    sys.exit(f"Missing axiom reports: {sorted(expected)}")
