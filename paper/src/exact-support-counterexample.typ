#set document(title: "A graph whose label-averaged determinant has no exact-support skew-symmetric realization", author: "Constantin Mihai-Valentin")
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
#let Cor = $op("Cor")$
#let diag = $op("diag")$

#align(center)[
  #text(size: 15.5pt, weight: "bold")[A graph whose label-averaged determinant has \ no exact-support skew-symmetric realization]
  #v(0.3em)
  On Remark 6.7 of Mira-Albanés, arXiv:2612.29742
  #v(0.3em)
  #text(size: 11.5pt)[Constantin Mihai-Valentin]
  #v(0.2em)
  #text(size: 9.5pt)[Draft of 24 December 2026 #sym.dot.c not refereed #sym.dot.c #link("https://github.com/mihai14feb/mira-albanes-remark-6-7")[github.com/mihai14feb/mira-albanes-remark-6-7]]
]
#v(0.6em)
#block(inset: (x: 1.1cm))[
  #set text(size: 9.8pt)
  *Abstract.* For a finite simple graph $G$ on $n$ vertices, let $A_G (x)$ be the average of $det(x I + ii B_lambda)$ over all $n!$ vertex labellings $lambda$, where $B_lambda$ is the skew-adjacency matrix of the orientation induced by $lambda$. Mira-Albanés asked whether $A_G (x) = det(x I + ii X)$ for a real skew-symmetric matrix $X$ supported on the edges of $G$. If entries of $X$ on edges may vanish, such an $X$ always exists. We show that this fails if $X$ must be nonzero on every edge: we give a graph with 1646 vertices and exactly one cycle for which no such $X$ exists. The theorem is verified in Lean 4.
]

= The question and the result

Let $G$ be a finite simple graph with vertex set $V$, $|V| = n$, and adjacency matrix $a$. For a labelling, that is, a bijection $lambda : V -> {1, ..., n}$, put
$ (B_lambda)_(u v) = a_(u v) op("sgn")(lambda(v) - lambda(u)), quad quad A_G (x) = 1/n! sum_lambda det(x I + ii B_lambda). $
In the notation of @mira this is the averaged polynomial at $(w_1, w_2) = (x, -1)$. Remark 6.7 of @mira asks whether it is itself a determinant $det(w_1 I + s X)$, with $s^2 = w_2$, for some real skew-symmetric $X$ "supported on the edges of $G$ and canonically attached to $G$". Setting $w_1 = x$ and $s = ii$ gives the form $det(x I + ii X)$ used here, so a negative answer for this form is a negative answer for the original one.

The answer depends on what "supported on the edges" means.

- *Entries on edges may be zero.* Then a suitable $X$ always exists. This is shown in @caleshu: place the positive roots of $A_G$ on the edges of a matching.
- *Entries on edges must be nonzero.* If the positive roots of $A_G$ are distinct, a suitable $X$ exists, again by @caleshu, which uses @monfared. The same source points out that the argument does not cover repeated roots.

We call $X$ an _exact-support realization_ of $A_G$ if $X$ is real and skew-symmetric, $X_(u v) != 0$ exactly when $u v$ is an edge of $G$, and $det(x I + ii X) = A_G (x)$ for all $x$. No canonical choice is required, which makes the following statement stronger.

#stmt("Theorem 1")[There is a graph with 1646 vertices for which $A_G$ has no exact-support realization.]

The proof uses repeated roots. Rounds of pendant vertices give $A_G$ roots of high multiplicity, and these multiplicities force most edge weights of $X$ to agree, in a suitable sense, with weights $plus.minus 1$. What remains is a comparison on a 6-cycle, where averaging produces a constant term that no single matrix can have.

= The graph

For a graph $A$ and a function $m : V(A) -> {0, 1, 2, ...}$, let $Cor(A, m)$ be the graph obtained by attaching $m(a)$ new pendant vertices to every vertex $a$ of $A$. Let $C$ be the 6-cycle with vertices $0, ..., 5$ in cyclic order, let $M = (4, 4, 3, 3, 3, 3)$, and put
$ G_4 = C, quad G_3 = Cor(G_4, M), quad G_2 = Cor(G_3, 3), quad G_1 = Cor(G_2, 3), quad G = G_0 = Cor(G_1, n_0), $
where $n_0$ is $0$ on the six vertices of $C$ and $3$ on all other vertices. Let $L_j$ be the set of vertices added in the step from $G_(j+1)$ to $G_j$.

#grid(columns: (1fr, 5.6cm), gutter: 0.6cm, align: horizon,
  [
    #align(center, table(columns: 6, align: center, stroke: none, inset: (x: 7pt, y: 4pt),
      table.hline(stroke: 0.7pt),
      [$j$], [4], [3], [2], [1], [0],
      table.hline(stroke: 0.4pt),
      [$|V(G_j)|$], [6], [26], [104], [416], [1646],
      [$|L_j|$], [], [20], [78], [312], [1230],
      table.hline(stroke: 0.7pt)))
    #v(0.4em)
    Every new vertex comes with one new edge, so $G$ has 1646 edges and $C$ is its only cycle. The figure shows $G_3$. The numbers are the values of $M$; the two vertices with $M = 4$ are adjacent.
  ],
  image("g3.svg", width: 5.2cm))

Suppose from now on that $X$ is an exact-support realization of $A_G$. For a vertex $u$ of $G_(j+1)$ let
$ b_j (u) = sum_c X_(u c)^2, quad "summed over the pendant neighbours" c in L_j "of" u. $
All these numbers are positive, except that $b_0 = 0$ on $C$. For the matrices $B_lambda$, whose entries on edges are $plus.minus 1$, the corresponding numbers are $b_0 = 3$ off $C$, $b_1 = b_2 = 3$ and $b_3 = M$.

= Three lemmas

In the first two lemmas, $Z$ is a real skew-symmetric matrix that is nonzero exactly on the edges of $Cor(A, m)$, $I$ is the set of pendant vertices, $d$ is a real vector indexed by $A union I$, and $N = diag(d) + ii Z$.

#stmt("Lemma 2 (elimination)")[If $d_c != 0$ for all $c in I$, let $d'_a = d_a - sum_c Z_(a c)^2 \/ d_c$ for $a in A$, summed over the pendant vertices $c$ at $a$. Then
$ det N = (product_(c in I) d_c) dot det(diag(d') + ii Z|_A), quad dim ker N = dim ker(diag(d') + ii Z|_A). $]
#proof[Take the Schur complement of the invertible diagonal block on $I$. Its correction term at $a$ is $-(ii Z_(a c)) d_c^(-1) (ii Z_(c a)) = -Z_(a c)^2 \/ d_c$.]

#stmt("Lemma 3 (pendant vertices)")[
(a) If $d_c = 0$ for all $c in I$, then $dim ker N >= |I| - |A|$. \
(b) If $m(a) >= 3$ for all $a$ and $dim ker N >= |I| - |A|$, then $d_c = 0$ for all $c in I$.]
#proof[
(a) Vectors supported on $I$ that satisfy the $|A|$ equations at the vertices of $A$ lie in the kernel.

(b) For $a in A$ let $R_a$ be the set of pendant vertices $c$ at $a$ with $d_c = 0$. Let $J_a$ be $R_a$ with one element removed if $R_a$ is nonempty, and $J_a = {a}$ otherwise. We claim that a kernel vector $f$ that vanishes on every $J_a$ is zero. The equation at a pendant vertex $c$ of $a$ is $d_c f_c + ii Z_(c a) f_a = 0$. If $R_a$ is nonempty, a vertex $c in R_a$ gives $f_a = 0$; otherwise $f_a = 0$ by assumption. So $f$ vanishes on $A$, and then $f_c = 0$ whenever $d_c != 0$. At most one coordinate at each $a$ is left, and the equation at $a$ shows that it is zero.

Hence $dim ker N <= sum_a |J_a|$. If $R_a$ is nonempty, then $|J_a| = |R_a| - 1 <= m(a) - 1$, with equality only if $d_c = 0$ for all $c$ at $a$. If $R_a$ is empty, then $|J_a| = 1 < m(a) - 1$. Since $sum_a (m(a) - 1) = |I| - |A|$, the assumption forces equality for every $a$.]

#stmt("Lemma 4 (transfer)")[Let $beta$ be real. If $dim ker(beta I + ii B_lambda) >= r$ for every labelling $lambda$, then $dim ker(beta I + ii X) >= r$.]
#proof[The matrices $ii B_lambda$ and $ii X$ are Hermitian, so these dimensions are the multiplicities of $beta$ as a root of $det(x I + ii B_lambda)$ and $det(x I + ii X)$. Thus $(x - beta)^r$ divides every summand of $A_G (x)$, and so it divides $A_G (x) = det(x I + ii X)$.]

= The pendant weights are rigid off the cycle

Let $g(t) = t - 3 \/ t$ for real $t != 0$. For every real $y$ the equation $g(t) = y$ has exactly two solutions, one positive and one negative, and their product is $-3$. For given $x$ write
$ y_1 = g(x), quad y_2 = g(y_1), quad y_3 = g(y_2). $
Consider first $x I + ii B_lambda$ and eliminate $L_0, L_1, L_2$ in turn by Lemma 2. Off the cycle, the diagonal entries are $x$ at the start and then $y_1$, $y_2$, $y_3$. So, as long as the entries that we divide by are nonzero, the diagonal entries at $L_j$ just before $L_j$ is eliminated are all equal to $y_j$ (with $y_0 = x$).

#stmt("Lemma 5")[We have $b_0 = 3$ on $L_1 union L_2 union L_3$, $b_1 = 3$ on $L_2 union L_3$, and $b_2 = 3$ on $L_3$.]
#proof[
_Layer 1._ Let $beta = sqrt(3)$, so $g(beta) = 0$. For every $lambda$, eliminating $L_0$ from $beta I + ii B_lambda$ leaves zero diagonal entries on $L_1$, so the kernel has dimension at least $|L_1| - |V(G_2)| = 208$ by Lemmas 2 and 3(a). By Lemma 4 the same holds for $X$. By Lemmas 2 and 3(b) the reduced diagonal of $X$ vanishes on $L_1$, that is, $beta - b_0 (c) \/ beta = 0$ and $b_0 (c) = 3$ for all $c in L_1$.

_Layer 2._ By layer 1, the reduced diagonal of $X$ on $L_1$ is $y_1$ for every $x$, so $L_1$ can be eliminated from $X$ whenever $x, y_1 != 0$. Let $beta$ be one of the two solutions $p, -3 \/ p$ of $g(beta) = sqrt(3)$. Then $y_1 = sqrt(3)$ and $y_2 = 0$, and the same argument, now with $|L_2| - |V(G_3)| = 52$, gives for all $c in L_2$
$ beta - (b_0 (c)) / beta - (b_1 (c)) / sqrt(3) = 0. $
Subtracting the equations for $beta = p$ and $beta = -3 \/ p$ gives $(p + 3 \/ p)(1 - b_0 (c) \/ 3) = 0$, so $b_0 (c) = 3$. Then $beta - 3 \/ beta = sqrt(3)$ gives $b_1 (c) = 3$.

_Layer 3._ Now $L_2$ can be eliminated from $X$ as well, with diagonal entries $y_2$. Let $q$ be one of the two solutions of $g(q) = sqrt(3)$ and $beta$ one of the two solutions of $g(beta) = q$. Then $y_1 = q$, $y_2 = sqrt(3)$, $y_3 = 0$. With $|L_3| - |V(C)| = 14$ and $M >= 3$ we get for all $c in L_3$
$ beta - (b_0 (c)) / beta - (b_1 (c)) / q - (b_2 (c)) / sqrt(3) = 0. $
Comparing the two values of $beta$ for fixed $q$ gives $b_0 (c) = 3$. This leaves $q - b_1 (c) \/ q - b_2 (c) \/ sqrt(3) = 0$. Comparing the two values of $q$ gives $b_1 (c) = 3$, and then $b_2 (c) = 3$.]

= Reduction to the cycle

Let $x, y_1, y_2, y_3$ be nonzero. By Lemma 5 all four layers can be eliminated from $x I + ii X$ with the same diagonal entries $x, y_1, y_2, y_3$ as for the labellings. So both $det(x I + ii X)$ and every $det(x I + ii B_lambda)$ contain the same nonzero factor $x^(|L_0|) y_1^(|L_1|) y_2^(|L_2|) y_3^(|L_3|)$. Cancelling it gives
#eq("1", $ det(diag(w) + ii X|_C) = 1/n! sum_lambda det(diag(w^0) + ii B_lambda|_C), $)
$ w_v = x - (b_1 (v)) / y_1 - (b_2 (v)) / y_2 - (b_3 (v)) / y_3, quad quad w_v^0 = x - 3 / y_1 - 3 / y_2 - M_v / y_3. $
For a real skew-symmetric matrix $Z$ supported on $C$ write $z_j = Z_(j,j+1)$, with indices mod 6. Expanding the determinant gives, for any vector $d$,
#eq("2", $ det(diag(d) + ii Z) = product_v d_v - S_1 (d) + S_2 (d) - kappa(Z), quad kappa(Z) = (z_0 z_2 z_4 - z_1 z_3 z_5)^2, $)
where $S_1 (d) = sum_j z_j^2 product_(v in.not {j, j+1}) d_v$, and $S_2 (d)$ is the sum of $z_j^2 z_k^2 d_u d_v$ over the nine pairs of disjoint edges $j, k$ of $C$, with $u, v$ the two vertices they miss.

For $B_lambda$ all $z_j^2$ are $1$, so only $kappa$ depends on $lambda$, and $kappa(B_lambda|_C) in {0, 4}$. Let $overline(kappa)$ be its average over all $lambda$.

#stmt("Lemma 6")[$0 < overline(kappa) < 4$.]
#proof[Every order of the six cycle vertices extends to a labelling of $G$. If the vertices $0, ..., 5$ are in increasing order, then $z = (1, 1, 1, 1, 1, -1)$ and $kappa = 4$. If the order is $0 < 1 < 2 < 3 < 5 < 4$, then $z = (1, 1, 1, 1, -1, -1)$ and $kappa = 0$.]

(Enumerating the 720 orders gives $overline(kappa) = 34\/15$, but only the inequalities are used.) By (2), the right-hand side of (1) is the expression (2) with $d = w^0$, all $z_j^2 = 1$, and constant term $overline(kappa)$.

= The weights $b_1$ and $b_2$ on the cycle

#stmt("Lemma 7")[$b_1 = b_2 = 3$ on $C$.]
#proof[
Let $r(y) > 0$ be the positive solution of $g(t) = y$; it is a continuous function of $y$. Put $y_1 = epsilon$ and $x = r(epsilon)$, and let $epsilon -> 0$. Then $x -> sqrt(3)$, while $1\/y_2$ and $1\/y_3$ tend to $0$. So
$ epsilon w_v = -b_1 (v) + epsilon s_v (epsilon), quad epsilon w^0_v = -3 + epsilon s^0_v (epsilon), quad "with" s_v, s^0_v -> sigma = sqrt(3). $
Multiply (1) by $epsilon^6$ and use (2). The terms $S_1$, $S_2$ and the constants contribute $O(epsilon^2)$, hence
$ product_v (-b_1 (v) + epsilon s_v) - product_v (-3 + epsilon s^0_v) = O(epsilon^2). $
The values at $epsilon = 0$ give $product_v b_1 (v) = 3^6$. The first-order terms give $sigma sum_v product_(u != v) b_1 (u) = 6 sigma dot 3^5$. Since $sigma != 0$, we get $sum_v 1 \/ b_1 (v) = 2$. The six positive numbers $3 \/ b_1 (v)$ therefore have product $1$ and sum $6$. This is the case of equality between the arithmetic and geometric means, so all of them are $1$.

Now put $y_2 = epsilon$, $y_1 = r(epsilon)$ and $x = r(r(epsilon))$. With $b_1 = 3$ we have $epsilon w_v = -b_2 (v) + epsilon s_v (epsilon)$ and $epsilon w_v^0 = -3 + epsilon s_v^0 (epsilon)$, where both $s_v$ and $s_v^0$ tend to $sigma = r(sqrt(3)) - 3 \/ sqrt(3) = r(sqrt(3)) - sqrt(3) = 3 \/ r(sqrt(3)) != 0$. The same argument gives $b_2 = 3$.]

= The final comparison

Write $h_v = b_3 (v)$. Adding $x = y_1 + 3 \/ x$, $y_1 = y_2 + 3 \/ y_1$ and $y_2 = y_3 + 3 \/ y_2$ gives, with Lemma 7,
$ w_v = y_3 + 3 / x - h_v / y_3, quad quad w^0_v = y_3 + 3 / x - M_v / y_3. $
Fix a real $Y != 0$. The equation $g(g(g(x))) = Y$ has eight distinct solutions $x$, and $y_1$, $y_2$ are nonzero for each of them. So $A = Y + 3 \/ x$ takes eight distinct values. By (2), both sides of (1) are monic polynomials of degree 6 in $A$ when $Y$ is fixed. They agree at eight points, so they agree for all $A$. With $t = 1 \/ Y$ this says that for all real $A$ and all $t != 0$
#eq("3", $ product_v (A - t h_v) - S_1 (A - t h) + S_2 (A - t h) - kappa(X|_C) \ = product_v (A - t M_v) - S_1^0 (A - t M) + S_2^0 (A - t M) - overline(kappa), $)
where $S_1, S_2$ use the weights $z_j^2$ of $X|_C$ and $S_1^0, S_2^0$ use weights $1$. Replace $(A, t)$ by $(c A, c)$ and compare the coefficients of $c^6, c^4, c^2, c^0$:
#eq("4", $ product_v (A - h_v) = (A - 4)^2 (A - 3)^4, quad kappa(X|_C) = overline(kappa), \ S_1 (A - h) = S_1^0 (A - M), quad S_2 (A - h) = S_2^0 (A - M). $)

By the first identity, exactly two of the $h_v$ are $4$ and the other four are $3$. At $A = 4$ the right-hand side of the identity for $S_1$ is $1$. On the left, only an edge that joins the two vertices with $h_v = 4$ can contribute. So these two vertices are adjacent. Let $e, a, p, q, r, b$ be the squared weights around the cycle, starting with the edge $e$ between them. The identity for $S_1$ at $A = 4, 5, 2$ gives
$ e = 1, quad 16 e + 8 (a + b) + 4 (p + q + r) = 44, quad e + 2 (a + b) + 4 (p + q + r) = 17, $
so $a + b = 2$ and $p + q + r = 3$. The identity for $S_2$ at $A = 4, 3, 5$ gives
$ e (p + q + r) + a b = 4, quad p r = 1, quad 4 (e (p + q + r) + a b) + 2 (a (q + r) + b (p + q)) + p r = 25. $
Hence $a b = 1$ and $a = b = 1$. The last equation becomes $p + 2 q + r = 4$, so $q = 1$ and $p + r = 2$. With $p r = 1$ this gives $p = r = 1$.

So every weight of $X$ on the cycle is $plus.minus 1$, and $kappa(X|_C) in {0, 4}$. But $kappa(X|_C) = overline(kappa)$ lies strictly between $0$ and $4$ by Lemma 6. This contradiction proves Theorem 1. #h(1fr) $square$

= Formal verification

Theorem 1 is verified in Lean 4 with Mathlib, both v4.35.0. The formal proof follows the steps above. Its statement is:

#block(fill: luma(246), inset: 9pt, radius: 3pt, width: 100%)[
  #set text(size: 8.6pt)
  #set par(justify: false)
```lean
theorem exact_support_counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 1646 ∧
      ¬ ∃ X : Matrix V V ℝ, Xᵀ = -X ∧ (∀ u v, X u v ≠ 0 ↔ G.Adj u v) ∧
        ∀ x : ℂ, (x • (1 : Matrix V V ℂ) + Complex.I • X.map (fun r => (r : ℂ))).det = avgDet G x
```
]

Here `avgDet G x` is $A_G (x)$. The file `Audit.lean` restates the theorem with this definition written out.

#align(center, table(columns: 2, align: (left, left), stroke: none, inset: (x: 9pt, y: 3.6pt),
  table.hline(stroke: 0.7pt),
  [*In this note*], [*In Lean* (namespace `LabelAverage`)],
  table.hline(stroke: 0.4pt),
  [Lemma 2], [`IsPend.det_eq`, `IsPend.finrank_nker`],
  [Lemma 3], [`IsPend.card_le`, `IsPend.resonant`],
  [Lemma 4], [`transfer`],
  [Lemma 5], [`rigid`],
  [Equations (1), (2)], [`det_tower`, `det_core`],
  [Lemma 6], [`exists_cst_eq_four`, `exists_cst_eq_zero`, `sum_strictly_between`],
  [Lemma 7], [`lead`, `eq_one_of_prod_sum`],
  [Equations (3), (4) and what follows], [`core`, `core_algebra`, `core_cases`],
  [Theorem 1], [`exact_support_counterexample`],
  table.hline(stroke: 0.7pt)))

The formal statement does not mention the number of edges or the number of cycles; these follow from the construction in Section 2. The value $34\/15$ was computed separately and is not used.

= Remarks

+ We do not claim that 1646 is the smallest possible number of vertices.
+ Conjecture 6.6 of @mira, that all roots of $A_G$ are real, does not depend on Theorem 1. It was proved on 21 December 2026 in @trur (in Lean) and @caleshu. The repository of this note contains a short proof found independently, also verified in Lean; no priority is claimed for it.
+ On 24 December 2026 we searched the web and GitHub for earlier answers to the exact-support form of the question and found none. We may have missed some.
+ The mathematics and the code were developed with AI assistance.

#set text(size: 9.6pt)
#bibliography("refs.yml", title: "References", style: "ieee")
