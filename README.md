# Label-averaged matching determinants: Conjecture 6.6 and Remark 6.7 of Mira-Albanés

For a finite simple graph `G` on `n` vertices, let `A(G; x)` be the average of `det(xI + iB)` over all `n!` vertex
labellings, where `B` is the skew-adjacency matrix of the orientation given by the labelling.
J. J. Mira-Albanés ([arXiv:2612.29742](https://arxiv.org/abs/2612.29742)) conjectures that all roots of `A(G; x)` are real
(Conjecture 6.6) and asks (Remark 6.7) whether `A(G; x)` is itself
`det(xI + iX)` for a real skew-symmetric `X` supported on the edges of `G` and canonically attached to `G`.

**Status: work in progress.** Conjecture 6.6 is verified in Lean 4. The arguments for Remark 6.7 are on paper: they are
not yet verified in Lean and have not been refereed.

## Remark 6.7

| Reading of the question | Answer | Origin |
| --- | --- | --- |
| Entries on edges may be zero, any choice of `X` | yes | already in [Caleshu/math-conjectures](https://github.com/Caleshu/math-conjectures/blob/main/ResearchNotes/AverageMatchingRealRooted.md) |
| All edges nonzero, distinct positive roots | yes | same source, from [arXiv:1602.03590](https://arxiv.org/abs/1602.03590) |
| `X` natural on the vertices, even up to signs | no (`C4`) | this project |
| **All edges nonzero, every graph** | **no: a unicyclic graph on 491,592 vertices** | this project |
| One diagonal variable per vertex | exactly when every block is a clique or an odd cycle | this project |
| One fixed number field for the entries, every graph | no | this project |

## Conjecture 6.6

**Answer: yes, all roots are real.** This was proved first by others, on 21 December 2026:
[trureturing PR 46298](https://github.com/the-omega-institute/trureturing/pull/46298) (Lean, not merged when last checked) and
Caleshu/math-conjectures. [notes/conjecture-6-6.md](notes/conjecture-6-6.md) gives a short proof found independently, and
[lean/MiraAlbanes/Conjecture66.lean](lean/MiraAlbanes/Conjecture66.lean) formalizes it (`LabelAverage.conjecture_6_6`).
The underlying averaging principle is a special case of known results on strongly
Rayleigh sampling ([arXiv:1609.04195](https://arxiv.org/abs/1609.04195), Theorem 2.12).

## Contents

- `paper/` – the current draft (PDF). It predates the comparison with Caleshu/math-conjectures.
- `notes/` – short proofs in plain text.
- `checks/` – independent numerical and exact checks (Python: numpy, scipy, sympy, networkx). They are not proofs.
  Run `python checks/review_67.py A` and `python checks/review_67.py B`.
- `results/` – recorded output of the checks.
- `lean/` – the Lean 4 formalization (Lean and Mathlib v4.35.0). So far it covers Conjecture 6.6. To check it, run
  `lake exe cache get` and `lake build` in `lean/`. `MiraAlbanes/Audit.lean` tests the definitions on one edge and makes the
  build fail if the theorem uses a nonstandard axiom.

The mathematics and code were developed with AI assistance.
