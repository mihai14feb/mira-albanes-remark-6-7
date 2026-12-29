#set document(title: "A 96-vertex graph whose label-averaged determinant has no exact-support skew-symmetric realization", author: "Constantin Mihai-Valentin")
#set page(paper: "a4", margin: (x: 2.4cm, y: 2.1cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#show heading: set block(above: 1.4em, below: 0.8em)
#show heading: set text(size: 12pt)
#show link: set text(fill: rgb("#1f4e8c"))
#set math.equation(numbering: none)
#let eq(tag, body) = grid(columns: (1fr, auto, 1fr), align: (left, center + horizon, right + horizon), [], $ #body $, [(#tag)])
#let stmt(name, body) = block(above: 1.1em, below: 1.1em)[*#name.* #emph(body)]
#let proof(body) = block(above: 0.8em, below: 1.1em)[_Proof._ #body #h(1fr) $square$]
#let ii = $upright(i)$
#let diag = $op("diag")$

#align(center)[
  #text(size: 15.5pt, weight: "bold")[A 96-vertex graph whose label-averaged determinant \ has no exact-support skew-symmetric realization]
  #v(0.3em)
  On Remark 6.7 of Mira-Albanés, arXiv:2612.29742
  #v(0.3em)
  #text(size: 11.5pt)[Constantin Mihai-Valentin]
  #v(0.2em)
  #text(size: 9.5pt)[Draft of 29 December 2026 #sym.dot.c not refereed #sym.dot.c #link("https://github.com/mihai14feb/mira-albanes-remark-6-7")[github.com/mihai14feb/mira-albanes-remark-6-7]]
]
#v(0.6em)
#block(inset: (x: 1.1cm))[
  #set text(size: 9.8pt)
  *Abstract.* For a finite simple graph $G$ on $n$ vertices, let $A_G (x)$ be the average of $det(x I + ii B_lambda)$ over all $n!$ vertex labellings $lambda$, where $B_lambda$ is the skew-adjacency matrix of the orientation induced by $lambda$. Mira-Albanés asked whether $A_G (x) = det(x I + ii X)$ for a real skew-symmetric matrix $X$ supported on the edges of $G$. We give a connected graph with 96 vertices and exactly one cycle for which no such $X$ is nonzero on every edge. This improves an earlier example with 1646 vertices. The theorem is verified in Lean 4.
]

= The question and the result

Let $G$ be a finite simple graph with vertex set $V$, $|V| = n$, and adjacency matrix $a$. For a labelling, that is, a bijection $lambda : V -> {1, ..., n}$, put
$ (B_lambda)_(u v) = a_(u v) op("sgn")(lambda(v) - lambda(u)), quad quad A_G (x) = 1/n! sum_lambda det(x I + ii B_lambda). $
Remark 6.7 of @mira asks whether $A_G$ is itself a determinant $det(x I + ii X)$ for a real skew-symmetric $X$ "supported on the edges of $G$". If entries of $X$ on edges may vanish, such an $X$ always exists @caleshu. We call $X$ an _exact-support realization_ of $A_G$ if $X$ is real and skew-symmetric, $X_(u v) != 0$ exactly when $u v$ is an edge of $G$, and $det(x I + ii X) = A_G (x)$ for all $x$.

#stmt("Theorem 1")[There is a connected graph with 96 vertices and exactly one cycle for which $A_G$ has no exact-support realization.]

An earlier version of this note gave such a graph with 1646 vertices @old. The new graph has fewer layers of pendant vertices, so the rigidity that the old proof obtained from repeated roots is weaker. It is supplemented by two moment identities, an inequality between means, and four negative eigenvalues of $sqrt(5) I + ii X$.

= The graph <graph>

Start from the cycle $C$ with vertices $0, 1, ..., 5$ in cyclic order. Call $0$ and $1$ the _marks_. Attach three new vertices, the _centres_, to each mark. The six cycle vertices and the six centres form the _base_ $D$. Attach three _arms_ to each cycle vertex and four to each centre, where an arm at $u$ is a path $u - p - q$ with two new vertices. There are $6 dot 3 + 6 dot 4 = 42$ arms, so $G$ has $12 + 2 dot 42 = 96$ vertices. Every new vertex comes with one new edge, so $G$ is connected and $C$ is its only cycle.

#grid(columns: (1fr, 5.2cm), gutter: 0.6cm, align: horizon,
  [
    For a matrix $X$ supported on the edges of $G$ and a base vertex $u$ put
    $ b_u = sum_p X_(u p)^2, quad "summed over the inner arm vertices" p "at" u. $
    For the labellings, whose entries on edges are $plus.minus 1$, these numbers are $b_u^0 = 3$ on the cycle and $b_u^0 = 4$ at the centres. The figure shows the base; the centres are grey, and the arms are not drawn.
  ],
  image("g96base.svg", width: 5cm))

Suppose from now on that $X$ is an exact-support realization of $A_G$, and write $H_X (x) = x I + ii X$.

= Tools

The tools are those of @old. Let $Z$ be a real skew-symmetric matrix on a graph obtained from a graph $A$ by attaching pendant vertices, nonzero exactly on the edges. Let $I$ be the set of pendant vertices, $d$ a real vector, and $N = diag(d) + ii Z$.

#stmt("Lemma 2 (elimination)")[If $d_c != 0$ for all $c in I$, let $d'_a = d_a - sum_c Z_(a c)^2 \/ d_c$, summed over the pendant vertices $c$ at $a$. Then $det N = (product_(c in I) d_c) det(diag(d') + ii Z|_A)$, the two kernels have the same dimension, and restriction to $A$ maps the kernel of $N$ isomorphically onto the reduced kernel.]
#proof[Schur complement of the invertible diagonal block on $I$. The inverse map extends a vector by the equations at the pendant vertices.]

#stmt("Lemma 3 (pendant vertices)")[
(a) If $d_c = 0$ for all $c in I$, then $dim ker N >= |I| - k$, where $k$ is the number of vertices of $A$ that carry pendant vertices. \
(b) If every vertex of $A$ carries at least three pendant vertices and $dim ker N >= |I| - |A|$, then $d_c = 0$ for all $c in I$.]
#proof[(a) Vectors supported on $I$ that satisfy the $k$ equations at the vertices with pendants lie in the kernel. (b) is Lemma 3(b) of @old.]

#stmt("Lemma 4 (transfer)")[Let $beta$ be real. If $dim ker H_(B_lambda) (beta) >= r$ for every labelling $lambda$, then $dim ker H_X (beta) >= r$.]
#proof[For a Hermitian pencil $x I + K$ the order of the zero of $det(x I + K)$ at $beta$ equals the nullity of $beta I + K$. So $(x - beta)^r$ divides every summand of $A_G$, hence it divides $A_G = det H_X$.]

= First resonance at 1 <res1>

At $x = 1$, eliminate the 42 tips $q$ by Lemma 2. For every labelling the 42 inner arm vertices $p$ then have diagonal $1 - 1 = 0$, and they are pendant vertices of the 12 base vertices. By Lemma 3(a) the nullity is at least $42 - 12 = 30$. By Lemma 4 the same holds for $X$. Every base vertex carries at least three arms, so Lemma 3(b) gives $1 - X_(p q)^2 = 0$, that is, $X_(p q)^2 = 1$ for every arm.

For $x in.not {0, plus.minus 1}$ write $y = x - 1\/x$. Eliminating the tips and then the inner arm vertices gives the common factor $(x y)^42$ and the base matrix
#eq("1", $ R_X (x) = diag(x - b_u / y) + ii X|_D, quad quad det R_X (x) = 1/n! sum_lambda det R_(B_lambda) (x), $)
where the matrices $R_(B_lambda)$ have the diagonal $x - b_u^0 \/ y$.

= Two moments and the means

#stmt("Lemma 5")[$product_u b_u = 3^6 dot 4^6$ and $sum_u 1 \/ b_u = 6\/3 + 6\/4$, the product and the sum taken over the 12 base vertices.]
#proof[Multiply (1) by $y^12$. The matrix becomes $diag(x^2 - 1 - b_u) + ii y X|_D$, and both sides extend smoothly to $x = 1$. Every permutation other than the identity uses at least two off-diagonal entries, each with the factor $y$, so its term and the derivative of its term vanish at $x = 1$. The identity term has value $product_u b_u$ and derivative $-2 (product_u b_u) sum_u 1\/b_u$ at $x = 1$. The labellings give the same expressions with $b^0$.]

#stmt("Lemma 6 (means)")[If at least five centres have $b_u = 4$, then $b_u <= 4$ for every base vertex. If all six centres have $b_u = 4$, then $b_u = 3$ on the cycle.]
#proof[Remove five centres with $b_u = 4$ from both identities of Lemma 5, and replace each of the seven remaining values $b$ by $a = 3 \/ b$. Then $product a = 3\/4$ and $sum a = 6 + 3\/4$. Single out one of them as $w$ and call the others $a_i$. Since $log t <= t - 1$,
$ 0 = log(4 w \/ 3) + sum_i log a_i <= 4 w\/3 - 1 + (6 + 3\/4 - w) - 6 = w\/3 - 1\/4, $
so $w >= 3\/4$, that is, $b <= 4$. If the sixth centre also has $b = 4$, take it as $w$. Then $w = 3\/4$, and equality in $log t <= t - 1$ forces all $a_i = 1$.]

= Second resonance at $sqrt(5)$

Let $beta = sqrt(5)$, so that $y = 4 \/ sqrt(5)$ and the diagonal of $R_X (beta)$ is $beta (4 - b_u) \/ 4$. Call a centre _resonant_ if $b_u = 4$, and let $r_0, r_1$ be the numbers of resonant centres at the marks $0, 1$, and $r = r_0 + r_1$.

#stmt("Lemma 7")[$r_0, r_1 >= 1$ and $r >= 5$. If $r = 5$, some kernel vector of $R_X (beta)$ is nonzero at the cycle vertex $2$.]
#proof[For every labelling all six centres are resonant, so by Lemma 3(a), with the two marks as the only vertices carrying centres, the nullity of $R_(B_lambda) (beta)$ is at least $6 - 2 = 4$. By Lemma 4 and Lemma 2, $dim ker R_X (beta) >= 4$.

Let $f$ be a kernel vector. A resonant centre at a mark forces $f$ to vanish at that mark, and a nonresonant centre is determined by its mark. On the path $2, 3, 4, 5$, which carries no centres, two consecutive values of $f$ determine the rest, since the couplings are nonzero. If neither mark has a resonant centre, $f$ is determined by $f_0, f_1$, so the nullity is at most 2. If only one mark has resonant centres, $f$ is determined by all but one of them together with the coordinate of the other mark, so the nullity is at most $(3 - 1) + 1 = 3$. Hence both marks have resonant centres. Then $f_0 = f_1 = 0$, and $f$ is determined by $f_2$ and all but one resonant centre at each mark, so
$ 4 <= dim ker R_X (beta) <= r - 2 + 1, $
which gives $r >= 5$. If $r = 5$, the kernel vectors with $f_2 = 0$ are determined by $r - 2 = 3$ coordinates. So some kernel vector has $f_2 != 0$.]

By Lemma 2 such a vector extends to a kernel vector of $H_X (beta)$ with the same coordinate at $2$.

= Four negative directions <neg>

For regular $x$ put $V = x - 3\/y$, $Y = x - 4\/y$ and $U = V - 3\/Y$. For every labelling, eliminating the centres leaves the cycle with diagonal $(U, U, V, V, V, V)$, and the expansion of the cycle determinant used in @old gives
$ A_G (x) = (x y)^42 Y^6 (F(x) - K), quad F = U^2 V^4 - V^4 - 2 U V^3 - 3 U^2 V^2 + 4 V^2 + 4 U V + U^2, $
where $K$ is the average over the labellings of $kappa = (z_0 z_2 z_4 - z_1 z_3 z_5)^2 in {0, 4}$, with $z_j$ the signed entry on the cycle edge $j, j + 1$. So $0 <= K <= 4$. Exact rational arithmetic gives:

#align(center, table(columns: 6, align: center, stroke: none, inset: (x: 8pt, y: 4pt),
  table.hline(stroke: 0.7pt),
  [$x$], [$9\/4$], [$5\/2$], [$14\/5$], [$13\/4$], [$4$],
  table.hline(stroke: 0.4pt),
  [$F(x)$], [$> 434$], [$< -21$], [$> 4$], [$< -8$], [$> 177$],
  [sign of $A_G (x)$], [$+$], [$-$], [$+$], [$-$], [$+$],
  table.hline(stroke: 0.7pt)))

All samples lie above $sqrt(5)$, and $x$, $y$, $Y$ are positive on $[9\/4, 4]$. So $A_G = det H_X$ has a root in each of the four open intervals between the samples. These four distinct roots $x_j$ give eigenvectors of $H_X (beta)$ with eigenvalues $beta - x_j < 0$. They are orthogonal because $H_X (beta)$ is Hermitian, so their span $N$ has dimension four and the Hermitian form of $H_X (beta)$ is negative on every nonzero vector of $N$.

= Excluding exactly five resonant centres

#stmt("Lemma 8")[$r = 6$.]
#proof[Suppose $r = 5$. By Lemma 6 all twelve values $b_u$ are at most $4$. Let $pi$ retain the coordinates of a vector at the cycle vertices $0, 1, 2, 4$. On $ker pi$ the form of $H = H_X (beta)$ is nonnegative. Indeed, completing the squares on an arm $u - p - q$ gives
$ beta |f_q + H_(q p) f_p \/ beta|^2 + y |f_p + H_(p u) f_u \/ y|^2 $
and a correction $-X_(u p)^2 |f_u|^2 \/ y$. Summing over all arms leaves the form of $R_X (beta)$ on the base coordinates. On $ker pi$ the base coordinates live on the six centres and the vertices $3$ and $5$, which form an independent set. So the off-diagonal terms vanish, and the diagonal entries $beta (4 - b_u) \/ 4$ are nonnegative.

Hence $pi|_N$ is injective, and so onto $CC^4$. Let $f$ be a kernel vector of $H$ with $f_2 != 0$, which exists by Lemma 7. Choose $n in N$ with $pi n = pi f$. Then
$ 0 <= (f - n)^* H (f - n) = n^* H n <= 0, $
because $H f = 0$ and $H$ is Hermitian. Strict negativity on $N$ gives $n = 0$, so $pi f = 0$, a contradiction.]

So all six centres have $b_u = 4$, and Lemma 6 gives $b_u = 3$ on the cycle. Thus $b = b^0$ on the whole base.

= Interpolation and the six-cycle <interp>

Let $Z = X|_C$, and let $h_0, h_1$ be the sums of the squared entries from the marks to their centres. Put $h = (h_0, h_1, 0, 0, 0, 0)$ and $m = (3, 3, 0, 0, 0, 0)$. After removing the arms and the centres, the common factor $(x y)^42 Y^6$ cancels. The cycle determinant of $X$ has diagonal $A - t h_v$ with $A = V$ and $t = 1 \/ Y$, and the average of the labellings has diagonal $A - t m_v$.

#stmt("Lemma 9")[The two cycle determinants agree for all real $A$ and $t$.]
#proof[Fix $A > 1$ and let $g_A (x) = x^3 - A x^2 - 4 x + A$. Its signs at $-1$ and $1$ are $+$ and $-$, and the leading term gives the opposite signs far to the left and right, so it has three distinct real roots. They satisfy $A = x - 3 x \/ (x^2 - 1) = V$. None of them is $0$ or $plus.minus 1$, since $g_A (0) = A$ and $g_A (plus.minus 1) = minus.plus 3$. None of them gives $Y = 0$, because $Y = 0$ only at $x = plus.minus sqrt(5)$, where $V = plus.minus sqrt(5) \/ 4 != A$. Moreover $3 Y = 4 A - x$, so the three values $t = 3 \/ (4 A - x)$ are distinct. Each cycle determinant has degree at most two in $t$, since only two diagonal entries depend on $t$. So they agree for all $t$. For fixed $t$ both sides are polynomials in $A$ that agree for all $A > 1$, hence for all $A$.]

The terms of degree six give $A^4 (A - t h_0)(A - t h_1) = A^4 (A - 3 t)^2$, so $h_0 + h_1 = 6$ and $h_0 h_1 = 9$, that is, $h_0 = h_1 = 3$. The pair $(U, V) = (A - 3 t, A)$ now ranges over $RR^2$. Let $e, a, p, q, r', b$ be the squared weights of $Z$ in cyclic order starting at the edge $0 1$. The determinant with diagonal $(U, U, V, V, V, V)$ is $U^2 V^4 - S_1 + S_2 - kappa(Z)$, where
$ S_1 &= e V^4 + (a + b) U V^3 + (p + q + r') U^2 V^2, \
  S_2 &= (e (p + q + r') + a b) V^2 + (a (q + r') + b (p + q)) U V + p r' U^2. $
For the labellings all squared weights are $1$. Comparing coefficients gives $e = 1$, $a + b = 2$, $p + q + r' = 3$, $a b = 1$, $a (q + r') + b (p + q) = 4$ and $p r' = 1$. Hence $a = b = 1$, then $q = 1$ and $p = r' = 1$. So every entry of $Z$ is $plus.minus 1$, and $kappa(Z) in {0, 4}$.

The constant terms at $A = t = 0$ give $kappa(Z) = K$. But $0 < K < 4$: the orders $(0, 1, 2, 3, 5, 4)$ and $(0, 1, 2, 3, 4, 5)$ of the cycle vertices extend to labellings of $G$ and give $kappa = 0$ and $kappa = 4$. This contradiction proves Theorem 1. #h(1fr) $square$

= Formal verification

Theorem 1 is verified in Lean 4 with Mathlib, both v4.35.0, in the repository of this note. The statement is:

#block(fill: luma(246), inset: 9pt, radius: 3pt, width: 100%)[
  #set text(size: 8.6pt)
  #set par(justify: false)
```lean
theorem exact_support_counterexample96 :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 96 ∧
      ¬ ∃ X : Matrix V V ℝ, Xᵀ = -X ∧ (∀ u v, X u v ≠ 0 ↔ G.Adj u v) ∧
        ∀ x : ℂ, (x • (1 : Matrix V V ℂ) + Complex.I • X.map (fun r => (r : ℂ))).det = avgDet G x
```
]

Here `avgDet G x` is $A_G (x)$. The file `Audit96.lean` restates the theorem with this definition written out and proves that the graph is connected. The theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. That the graph has exactly one cycle follows from the construction and is not stated in Lean.

#align(center, table(columns: 2, align: (left, left), stroke: none, inset: (x: 9pt, y: 3.6pt),
  table.hline(stroke: 0.7pt),
  [*In this note*], [*In Lean* (namespaces `LabelAverage`, `LabelAverage.Mira96`)],
  table.hline(stroke: 0.4pt),
  [@graph], [`G96`, `card_vtx`, `det_D2`, `fr_D2`],
  [Lemmas 2–4], [`IsPend.det_eq`, `IsPend.card_le_supp`, `IsPend.resonant`, `transfer`],
  [@res1], [`rig_of_avg`],
  [Lemma 5], [`moments`, `real_moments`],
  [Lemma 6], [`le_four`, `cycle_three`],
  [Lemma 7], [`null_four`, `second`],
  [@neg], [`avg_core`, `four_roots`, `four_eigen`],
  [Lemma 8], [`IsPend.hform_eq`, `form_nonneg`, `not_five`],
  [Lemma 9], [`three_roots`, `plane`],
  [End of @interp], [`core_algebra`, `cst_unit`, `Kav_strict`],
  [Theorem 1], [`no_weighting96`, `exact_support_counterexample96`],
  table.hline(stroke: 0.7pt)))

The formal proof of Lemma 5 compares the two sides for $x > 1$ and lets $x$ tend to $1$, instead of extending the identity to $x = 1$. The six-cycle calculation at the end of @interp is obtained from the algebra of the 1646-vertex proof by the substitution $(A, t) |-> (A - 3 t, t \/ 3)$.

= Remarks

+ We do not claim that 96 is the smallest possible number of vertices.
+ Conjecture 6.6 of @mira, that all roots of $A_G$ are real, was proved on 21 December 2026 in @trur (in Lean) and @caleshu.
+ On 24 December 2026 we searched the web and GitHub for earlier answers to the exact-support form of the question and found none. We may have missed some.
+ The 96-vertex construction and its proof are due to GPT-6.3 Astra. The Lean formalization was written with Claude Opus 5.5.

#set text(size: 9.6pt)
#bibliography("refs96.yml", title: "References", style: "ieee")
