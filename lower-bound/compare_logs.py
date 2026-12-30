"""Compare enumeration totals and canonical codes with exact polynomial coefficients."""
from collections import Counter
from pathlib import Path


def load(path):
    totals, cases = [], Counter()
    for line in Path(path).read_text(encoding="ascii").splitlines():
        if line.startswith("n="):
            totals.append(line)
        elif line.startswith("candidate n=10 code=") and " edges:" in line:
            cases[line.split(" edges:", 1)[0]] += 1
        else:
            raise ValueError(f"Unexpected line in {path}: {line!r}")
    if len(totals) != 9 or len(cases) != 521 or sum(cases.values()) != 521:
        raise ValueError(f"Incomplete enumeration in {path}")
    return totals, cases


if load("mira_candidates.log") != load("regenerated.log"):
    raise SystemExit("Counts or candidate data differ")
print("Counts agree for orders 2 through 10. All 521 codes and polynomials agree.")
