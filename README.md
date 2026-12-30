# Label-averaged matching determinants: Conjecture 6.6 and Remark 6.7 of Mira-Albanés

For a finite simple graph `G` on `n` vertices, let `A(G; x)` be the average of `det(xI + iB)` over all `n!` vertex
labellings, where `B` is the skew-adjacency matrix of the orientation given by the labelling.
J. J. Mira-Albanés ([arXiv:2612.29742](https://arxiv.org/abs/2612.29742)) conjectures that all roots of `A(G; x)` are real
(Conjecture 6.6) and asks (Remark 6.7) whether `A(G; x)` is itself
`det(xI + iX)` for a real skew-symmetric `X` supported on the edges of `G` and canonically attached to `G`.

**Status.** The main result, a counterexample to Remark 6.7 when `X` must be nonzero on every edge, is verified in Lean 4, and
so is Conjecture 6.6. The other answers in the table below are on paper only. Nothing here has been refereed.

**Main result.** There is a connected unicyclic graph with 96 vertices such that `A(G; x) = det(xI + iX)` holds for no real
skew-symmetric `X` that is nonzero exactly on the edges of `G`. It is a 6-cycle `0, …, 5` with three centres attached at each of
the adjacent vertices `0` and `1`, three arms `u - p - q` at every cycle vertex and four at every centre.
Proof: [paper/exact-support-96.pdf](paper/exact-support-96.pdf) (5 pages; Markdown version in
[notes/exact-support-96.md](notes/exact-support-96.md)). Lean:
[lean/MiraAlbanes/ExactSupport96.lean](lean/MiraAlbanes/ExactSupport96.lean) (`LabelAverage.exact_support_counterexample96`).

**Minimum order.** The smallest counterexample is unknown. A [computer-assisted argument](lower-bound/README.md)
excludes all graphs on at most ten vertices, giving a range of **11 to 96**. The lower bound has not been formalized in Lean.
[Browse the enumeration and certificates](lower-bound/) or [download the repository ZIP](https://github.com/mihai14feb/mira-albanes-remark-6-7/archive/refs/heads/main.zip) and open `lower-bound/`.

**Earlier counterexample.** A 6-cycle with four rounds of pendant vertices, on 1646 vertices.
Proof: [paper/exact-support-counterexample.pdf](paper/exact-support-counterexample.pdf) (5 pages). Lean:
[lean/MiraAlbanes/ExactSupport.lean](lean/MiraAlbanes/ExactSupport.lean) (`LabelAverage.exact_support_counterexample`).

## Remark 6.7

| Reading of the question | Answer | Origin |
| --- | --- | --- |
| Entries on edges may be zero, any choice of `X` | yes | already in [Caleshu/math-conjectures](https://github.com/Caleshu/math-conjectures/blob/main/ResearchNotes/AverageMatchingRealRooted.md) |
| All edges nonzero, distinct positive roots | yes | same source, from [arXiv:1602.03590](https://arxiv.org/abs/1602.03590) |
| `X` natural on the vertices, even up to signs | no (`C4`) | this project |
| **All edges nonzero, every graph** | **no: a unicyclic graph on 96 vertices (verified in Lean)** | this project |
| One diagonal variable per vertex | exactly when every block is a clique or an odd cycle | this project |
| One fixed number field for the entries, every graph | no | this project |

The wording of the remark, "supported on the edges", allows both readings, with or without zero entries on edges.
Earlier counterexamples have 1646 vertices (verified in Lean) and 491,592 vertices (on paper, in the older draft). We do not
claim that 96 is minimal. A search of the web and GitHub on 24 December 2026 found no earlier answer for exact support, but one
may exist.

## Conjecture 6.6

**Answer: yes, all roots are real.** This was proved first by others, on 21 December 2026:
[trureturing PR 46298](https://github.com/the-omega-institute/trureturing/pull/46298) (Lean, not merged when last checked) and
Caleshu/math-conjectures. [notes/conjecture-6-6.md](notes/conjecture-6-6.md) gives a short proof found independently, and
[lean/MiraAlbanes/Conjecture66.lean](lean/MiraAlbanes/Conjecture66.lean) formalizes it (`LabelAverage.conjecture_6_6`).
The underlying averaging principle is a special case of known results on strongly
Rayleigh sampling ([arXiv:1609.04195](https://arxiv.org/abs/1609.04195), Theorem 2.12).

## Contents

- `paper/exact-support-96.pdf` – the 96-vertex counterexample and its proof (Typst source in `paper/src/`).
- `notes/exact-support-96.md` – the same proof in Markdown, with a map to the Lean modules.
- `paper/exact-support-counterexample.pdf` – the 1646-vertex counterexample and its proof (Typst source in `paper/src/`).
- `paper/draft-2026-12-24.pdf` – an older draft with the 491,592-vertex counterexample and the other results of the table. It
  predates the comparison with Caleshu/math-conjectures.
- `notes/` – short proofs in plain text.
- `checks/` – independent numerical and exact checks (Python: numpy, scipy, sympy, networkx). They are not proofs.
  `check_corona_67.py` checks the 1646-vertex graph. `review_67.py A` and `review_67.py B` check the older draft.
- `results/` – recorded output of the checks.
- `lean/` – the Lean 4 formalization (Lean and Mathlib v4.35.0). To check it, run `lake exe cache get` and `lake build` in
  `lean/`. `MiraAlbanes/Audit.lean` and `MiraAlbanes/Audit96.lean` restate the theorems with all project definitions written out,
  prove that the 96-vertex graph is connected, and make the build fail if a theorem uses a nonstandard axiom. The 96-vertex
  proof is in `MiraAlbanes/Mira96/` and `MiraAlbanes/ExactSupport96.lean`.

The mathematics and code were developed with AI assistance. The 96-vertex construction and its proof are due to GPT-6.3 Astra.
The Lean formalization of the 96-vertex result was written with Claude Opus 5.5.
