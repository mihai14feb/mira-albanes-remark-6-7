# A 96-vertex counterexample to the exact-support form of Remark 6.7

The proof below is verified in Lean 4: `LabelAverage.exact_support_counterexample96` in
[lean/MiraAlbanes/ExactSupport96.lean](../lean/MiraAlbanes/ExactSupport96.lean), with the steps in
[lean/MiraAlbanes/Mira96/](../lean/MiraAlbanes/Mira96/). The table at the end maps the sections to the Lean modules.
We do not claim that 96 is minimal. The construction and the proof are due to GPT-6.3 Astra.

## 1. Statement and construction

For a finite simple graph $G$, let $B_\lambda$ be its real skew-adjacency matrix for the order $\lambda$. Its entry on $uv$ is $+1$ when $u$ precedes $v$, $-1$ for the reverse order, and zero off edges. Put
\[
  A_G(x)=\mathbb E_\lambda \det(xI+iB_\lambda),
\]
with a uniform order. An exact-support realization is a real skew-symmetric $X$ such that $X_{uv}\ne0$ if and only if $uv$ is an edge, and $\det(xI+iX)=A_G(x)$ identically.

**Theorem.** A connected simple unicyclic graph on 96 vertices exists for which there is no exact-support realization.

Start from the cycle $0,1,2,3,4,5,0$. Call vertices 0 and 1 the marks. At each mark attach three new vertices, called centres. These six centres and the six cycle vertices form the base $D$. Attach three arms to each cycle vertex and four to each centre. Each arm at $u$ is a path $u-p-q$ with two fresh vertices. The numbers of arms and vertices are $6\cdot3+6\cdot4=42$ and $12+2\cdot42=96$. Every attachment adds a single vertex of degree one at the time of insertion. Connectivity and the unique cycle follow.

Assume $X$ realizes the average. We use $H_X(x)=xI+iX$. At each real $\beta$, if all $H_{B_\lambda}(\beta)$ have nullity at least $m$, so does $H_X(\beta)$. Indeed $(x-\beta)^m$ divides every summand, and for a Hermitian pencil of the form $xI+H$ the order of the zero equals nullity.

## 2. First resonance at 1

An invertible scalar diagonal $d$ at a leaf with coupling $z$ contributes a determinant factor $d$, preserves nullity upon elimination, and subtracts $|z|^2/d$ from the parent's diagonal. This follows by the Schur complement.

Remove all 42 tips $q$ at $x=1$. In every ordered matrix all 42 inner leaves $p$ now have zero diagonal. Vectors supported on these leaves satisfy just 12 parent equations, so the nullity is at least 30. Transfer this bound to $X$.

Here is the equality argument. At a parent with $m\ge3$ leaves let $r$ be the number of zero leaf diagonals. If $r>0$, the leaf equations force the parent coordinate to vanish. Record all but one of the $r$ zero-diagonal leaf coordinates. If $r=0$, record the parent coordinate. These data determine the kernel vector. Indeed all parent coordinates are known, all nonzero-diagonal leaf coordinates follow, and the parent equations determine the omitted coordinates because the couplings do not vanish. At each parent this uses at most $m-1$ coordinates, strictly fewer unless $r=m$. The sum of the bounds is 30. Thus every inner leaf for $X$ has diagonal zero, which says $X_{pq}^2=1$.

For $x\notin\{0,\pm1\}$ write
\[
 y=x-1/x,\qquad b_u=\sum_{p\ \mathrm{at}\ u} X_{up}^2>0.
\]
Eliminating $q$ then $p$ gives the common factor $(xy)^{42}$ and the base matrix
\[
 R_X(x)=\operatorname{diag}(x-b_u/y)+iX|_D.
\]
The corresponding $b^0_u$ are 3 on the cycle and 4 at the centres. The reduced determinant equals the average of the reduced determinants. At real $x$ the restriction of a kernel vector to the base is a linear isomorphism onto the reduced kernel, with inverse given by the eliminated equations.

## 3. Two symmetric constraints

Multiply the reduced identity by $y^{12}$. The determinant on the left becomes that of
\[
 \operatorname{diag}(x^2-1-b_u)+iy X|_D.
\]
Both sides extend smoothly to $x=1$. In every nonidentity permutation at least two off-diagonal entries occur. Such terms and their first derivatives vanish at 1. The value there is $\prod b_u$, and the derivative is $-2(\prod b_u)\sum 1/b_u$. Hence
\[
 \prod b_u=3^6\cdot4^6,\qquad \sum 1/b_u=6/3+6/4. \tag{1}
\]
The derivative is taken with respect to $x$, explaining the factor 2.

Suppose five centres have value 4. Cancel them and replace each of the seven remaining values $b$ by $3/b$. Single out any one of these numbers as $w$, naming the other six $a_i$. Then
\[
 w\prod a_i=3/4,\qquad w+\sum a_i=6+3/4.
\]
Since $\log t\le t-1$ for $t>0$,
\[
 0=\log(4w/3)+\sum_i\log a_i
 \le 4w/3-1+3/4-w=w/3-1/4 .
\]
Thus $w\ge3/4$, or $b\le4$. If $w=3/4$, equality in the logarithmic inequality forces all $a_i=1$. In particular, six centres of value 4 force all cycle values to be 3.

## 4. At least five centres resonate at the second point

Take $\beta=\sqrt5$, so $y=4/\sqrt5$ and the base diagonals are $\beta(4-b_u)/4$. A centre is resonant when $b_u=4$. For each ordering all six centres are resonant. The vectors supported on the centres and satisfying the two mark equations give nullity at least four. By transfer, $\dim\ker R_X(\beta)\ge4$.

A nonresonant centre can be eliminated, changing only a mark diagonal. A mark with $r_j>0$ resonant centres has zero coordinate in any kernel vector. Its centre coordinates contribute $r_j-1$ free parameters after imposing its row equation. On deleting such marks, the remaining cycle equations are those on the induced paths with zero boundary data. A weighted path with nonzero edge entries has kernel dimension at most one by forward substitution from an endpoint. A cycle has kernel dimension at most two by starting with two consecutive coordinates.

If neither mark has resonant centres, nullity is at most two. If only one does, the bound is $(3-1)+1=3$. Hence both do. Write $r=r_0+r_1$. The remaining path is $2,3,4,5$. We have
\[
 4\le\dim\ker R_X(\beta)\le r-2+1,
\]
so $r\ge5$. For $r=5$ the kernel vectors vanishing on the whole path have dimension at most $r-2=3$. Consequently there is a kernel vector with nonzero path restriction, which is nonzero at each endpoint by the same recurrence.

## 5. Four strictly negative directions at the second point

This step uses only the ordered matrices and the determinant identity. It avoids transferring inertia through an average.

For regular $x$ set
\[
 V=x-3/y,\qquad Y=x-4/y,\qquad U=V-3/Y.
\]
In each ordered matrix the centres give a factor $Y^6$ and the cycle diagonal is $(U,U,V,V,V,V)$. If $z_j$ is the signed entry on $j,j+1$ in cyclic orientation, put $\kappa=(z_0z_2z_4-z_1z_3z_5)^2$. For the orders it is 0 or 4. Let $K$ denote its mean. Expanding the determinant, as in Section 8, gives
\[
 A_G(x)=(xy)^{42}Y^6\bigl(F(x)-K\bigr),
 \quad F=U^2V^4-V^4-2UV^3-3U^2V^2+4V^2+4UV+U^2.
\]
Here $0\le K\le4$ suffices. Substitution and clearing positive denominators give the following exact bounds.

| $x$ | $9/4$ | $5/2$ | $14/5$ | $13/4$ | $4$ |
|---|---:|---:|---:|---:|---:|
| $F(x)$ | $>434$ | $<-21$ | $>4$ | $<-8$ | $>177$ |
| sign of $A_G(x)$ | $+$ | $-$ | $+$ | $-$ | $+$ |

Every sample lies above $\sqrt5$ and all denominators stay nonzero throughout this interval. There is a root in each of the four disjoint open intervals between samples. These four distinct roots $x_j$ supply eigenvectors of $H_X(\beta)$ with eigenvalues $\beta-x_j<0$. They are mutually orthogonal since the matrix is Hermitian. Their span $N$ has complex dimension four and the quadratic form is strictly negative on its nonzero vectors.

## 6. Excluding exactly five by a coordinate restriction

Suppose $r=5$. By (1) and Section 3, **all twelve** values $b_u$ are at most 4. We need only this weak inequality.

Let $\pi$ retain the four coordinates $0,1,2,4$ of the full 96-vector. The base vertices left after these four are set to zero are the six centres and vertices 3 and 5. They form an independent set. On $\ker\pi$ the full quadratic form of $H_X(\beta)$ is nonnegative. Indeed, completing the squares on an arm at $u$ gives two positive squares with multipliers $\beta$ and $y$, and a correction $-X_{up}^2 |f_u|^2/y$. More explicitly, writing $H=H_X(\beta)$, the squares are
\[
 \beta\,|f_q+H_{qp} f_p/\beta|^2+
 y\,|f_p+H_{pu} f_u/y|^2 .
\]
Summing them leaves exactly the reduced base form on the base coordinates. Its off-diagonal terms vanish on this subspace and all its diagonal entries are nonnegative.

It follows that $\pi|_N$ is injective, hence onto $\mathbb C^4$. For any $f\in\ker H_X(\beta)$, choose $n\in N$ with $\pi n=\pi f$. Then
\[
 0\le (f-n)^*H_X(\beta)(f-n)=n^*H_X(\beta)n\le0.
\]
Strict negativity gives $n=0$, so $\pi f=0$. This contradicts the kernel vector with nonzero coordinate 2 obtained at the end of Section 4, lifted by arm elimination. Thus $r=6$, and (1) forces $b_u=b^0_u$ everywhere.

## 7. Interpolation

Write $Z=X|_C$, and let $h_0,h_1$ be sums of squared entries from each mark to its three centres. Put $h=(h_0,h_1,0,0,0,0)$ and $m=(3,3,0,0,0,0)$. After removing arms and centres the common factor $(xy)^{42}Y^6$ cancels. The remaining determinant has cycle diagonal $A-th_v$ with $A=V$ and $t=1/Y$. The ordering average uses $m$ instead of $h$.

For each fixed $A>1$, consider
\[
 g_A(x)=x^3-Ax^2-4x+A.
\]
Its signs at $-1,1$ are $+,-$, respectively, and the leading term gives the opposite signs sufficiently far to the left and right. Thus it has three distinct real roots in the intervals separated by $\pm1$. These give $A=x-3x/(x^2-1)$. None is 0 or $\pm\sqrt5$, since the extended rational function there takes values $0,\pm\sqrt5/4$. Thus every elimination is valid. Moreover $3Y=4A-x$, so the three values $t=3/(4A-x)$ are distinct.

Each cycle determinant is quadratic or lower in $t$, since only two diagonal slots depend on it. Equality at those three values gives equality at all $t$. For each fixed $t$ equality holds for all $A>1$, hence for all $A$ by polynomiality.

## 8. The six-cycle calculation

The homogeneous terms of degree six give
\[
 A^4(A-th_0)(A-th_1)=A^4(A-3t)^2.
\]
Consequently $h_0+h_1=6$, $h_0h_1=9$, and $h_0=h_1=3$. The pair $(U,V)=(A-3t,A)$ now ranges over all of $\mathbb R^2$.

Let $(e,a,p,q,r,b)$ be the six squared weights of $Z$ in cyclic order starting at edge $01$. Here $r$ is a squared weight, independent of the earlier resonance count. The determinant with diagonal $(U,U,V,V,V,V)$ is
\[
 U^2 V^4-S_1+S_2-\kappa(Z)
\]
where the six single edges and nine pairs of disjoint edges give, respectively,
\[
\begin{aligned}
 S_1&=eV^4+(a+b)UV^3+(p+q+r)U^2V^2,\\
 S_2&=(e(p+q+r)+ab)V^2+(a(q+r)+b(p+q))UV+prU^2.
\end{aligned}
\]
The two perfect matchings and the two oriented full cycles together contribute the negative square $-\kappa(Z)$. For every ordering all squared weights equal one, which also verifies the formula in Section 5.

Comparison gives $e=1$, $a+b=2$, $p+q+r=3$, $ab=1$, $a(q+r)+b(p+q)=4$ and $pr=1$. Hence $a=b=1$, $q=1$, and $p=r=1$. Each signed cycle entry is therefore $\pm1$.

At **$A=t=0$**, equality of the constant terms gives $\kappa(Z)=K$. But $\kappa(Z)\in\{0,4\}$, whereas $0<K<4$. Indeed the increasing orders $(0,1,2,3,5,4)$ and $(0,1,2,3,4,5)$ give 0 and 4, respectively, and both extend to full orders. Contradiction. $\square$

## Lean modules

| Section | Lean |
|---|---|
| 1. Graph, transfer of nullity | `Mira96/Graph.lean`, `Transfer.lean` (`transfer`) |
| 2. First resonance at 1 | `Mira96/Res1.lean` (`rig_of_avg`) |
| 3. Two symmetric constraints, means | `Mira96/DetMod.lean`, `Mira96/Moments.lean` (`moments`), `Mira96/AMGM.lean` (`real_moments`, `le_four`, `cycle_three`) |
| 4. Second resonance at √5 | `Mira96/Second.lean`, `Mira96/Second2.lean` (`second`) |
| 5. Four negative directions | `Mira96/Core96.lean` (`avg_core`), `Mira96/NegA.lean` (`four_eigen`) |
| 6. Excluding exactly five | `Mira96/Pend2.lean` (completion of squares), `Mira96/NegB.lean` (`not_five`) |
| 7. Interpolation | `Mira96/Interp.lean` (`plane`) |
| 8. Six-cycle calculation | `CoreAlgebra.lean` (`core_algebra`, `cst_unit`), reused from the 1646-vertex proof |
| Final theorem | `ExactSupport96.lean` (`no_weighting96`, `exact_support_counterexample96`), `Audit96.lean` |

The Lean proof of Section 3 compares the two sides for `x > 1` and lets `x` tend to `1`, instead of extending the identity
to `x = 1` as polynomials. Connectivity of the graph is proved in `Audit96.lean` (`LabelAverage.Mira96.G96_connected`). That
the graph is unicyclic follows from the construction and is not stated in Lean.
