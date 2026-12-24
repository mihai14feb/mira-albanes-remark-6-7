# Conjecture 6.6: an independent proof

**Credit.** Conjecture 6.6 was proved before this note, on 21 December 2026, in
[trureturing PR 46298](https://github.com/the-omega-institute/trureturing/pull/46298) and in
[Caleshu/math-conjectures](https://github.com/Caleshu/math-conjectures/blob/main/ResearchNotes/AverageMatchingRealRooted.md).
The proof below was found independently and uses the same sampling idea. No priority is claimed.
It is verified in Lean 4: see `lean/MiraAlbanes/Conjecture66.lean`.

**Statement.** For every finite simple graph `G` on `n` vertices, `A(G; x) = (1/n!) * sum over labellings L of det(xI + i B_L)`
has only real roots, where `(B_L)_uv = a_uv sgn(L(v) - L(u))`.

**Setup.** Let `H` be the open upper half-plane and `N >= 1`. For `t : V -> {1..N}` let `(M_t)_uv = i a_uv sgn(t_v - t_u)`,
a Hermitian matrix. If `t` is injective, `M_t = i B_L` for the order `L` induced by `t`.

1. **Large determinant.** Let `K` be the Hermitian matrix on `V x {1..N}` with entries `i a_uv sgn(k - j)`. If every `y_l` lies in
   `H ∪ {0}`, then `det(I + K diag(y)) != 0`. Indeed, if `(I + K diag(y)) w = 0` and `z = diag(y) w`, then `w = -Kz`, so
   `z* w = -z* K z` is real. Hence `sum Im(y_l) |w_l|^2 = 0`, which gives `z = 0` and `w = 0`.
2. **Affine part.** If a polynomial `p` has no zero in `H ∪ {0}`, neither has `p(0) + p'(0) z`. A zero `z` in `H` would give
   `1/z = sum 1/r` over the roots `r` of `p`. But `Im(1/z) < 0`, while `Im(1/r) >= 0` because `Im r <= 0`.
3. **One vertex at a time.** Give all `N` copies of a vertex the same variable `z` and call the determinant `p(z)`. It is affine
   in each variable, so the sum over `s` of the determinants in which only copy `s` keeps the value `z` (the others are 0) is
   `N p(0) + z p'(0)`. This is nonzero on `H ∪ {0}` by step 2, for every choice of the other variables there. Repeating for all
   vertices and putting `y = 1/x` gives `S_N(x) = sum over t of det(xI + M_t) != 0` for `Im x < 0`, and by conjugation for `Im x > 0`.
4. **Limit.** `S_N` has degree `n`, leading coefficient `N^n` and only real roots, so `|S_N(x)| >= N^n |Im x|^n`. Suppose
   `A(G; x) = 0` for a nonreal `x`. The injective `t` contribute `binom(N, n) n! A(G; x) = 0`. At most `binom(n, 2) N^(n-1)` maps are
   not injective, and each determinant is bounded by a constant depending only on `x` and `n`. So `N |Im x|^n <= C` for all `N`,
   which is false for large `N`. ∎
