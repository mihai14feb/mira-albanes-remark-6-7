# A computer-assisted lower bound for Remark 6.7

Every finite simple graph on at most ten vertices admits a real skew-symmetric realization of its label-averaged polynomial with nonzero entries on every edge. Together with the [96-vertex construction](https://github.com/mihai14feb/mira-albanes-remark-6-7/blob/main/notes/exact-support-96.md), this gives **11 ≤ minimum order ≤ 96**. The minimum remains unknown. The lower bound is computer-assisted and has not been formalized in Lean.

## Quick check

Download [the repository ZIP](https://github.com/mihai14feb/mira-albanes-remark-6-7/archive/refs/heads/main.zip), extract it, open the `lower-bound/` directory, and run `python verify_mira10.py` with Python 3.10 or later, without `-O`. Only the standard library is needed. This checks the 518 rational certificates and three explicit constructions against the supplied log. Checking coverage also requires running the enumeration below.

## Reproducing the enumeration

Use a C++20 compiler. Preserve the supplied log because the vertex numbering of an isomorphic representative can vary across platforms.

~~~sh
g++ -std=c++20 -O3 mira_small.cpp -o mira_small
./mira_small > regenerated.log
python compare_logs.py
~~~

On Windows PowerShell, compile with `-o mira_small.exe` and use `.\mira_small.exe | Set-Content -Encoding ascii regenerated.log`. The comparison checks the counts and the multiset of canonical graph codes with their exact coefficient vectors. It permits different vertex names and output order.

The optional script `mira_find.py` uses NumPy, SciPy and NetworkX to search for starting points. Run it in a separate copy of the directory, as it writes `mira_approx.json`. Its search is heuristic. The verification of the supplied points is exact.

Expected counts, excluding the trivial one-vertex graph:

| Order | All representatives kept | Connected tests | Exceptions after filters |
|---:|---:|---:|---:|
| 2 | 2 | 1 | 0 |
| 3 | 4 | 2 | 0 |
| 4 | 11 | 6 | 0 |
| 5 | 34 | 21 | 0 |
| 6 | 156 | 112 | 0 |
| 7 | 1044 | 853 | 0 |
| 8 | 12346 | 11117 | 0 |
| 9 | 274668 | 261080 | 0 |
| 10 | only survivors deduplicated | 23350323 (including repetitions) | 521 |

## Why the filters are sufficient

It suffices to check connected graphs. On distinct components the relative orders are independent, and one can take a direct sum of realizations. A graph with no even cycle works with any order. In the permutation expansion opposite odd cycles cancel, leaving only matchings in that case.

We use the real-rootedness of the averaged polynomial (Conjecture 6.6, see the [independent proof and references](https://github.com/mihai14feb/mira-albanes-remark-6-7/blob/main/notes/conjecture-6-6.md)). A short justification follows. On the copies $(v,j)$ with $1\le j\le N$ use the Hermitian matrix $K_{(v,j),(w,k)}=i a_{vw}\operatorname{sgn}(k-j)$. The determinant $\det(I+K\operatorname{diag}(y))$ cannot vanish if each variable is zero or in the upper half-plane. Indeed a kernel vector $w$ would have $w=-Kz$ with $z=\operatorname{diag}(y)w$, so $z^*w$ is real, forcing $z=0$. Keep one copy of a given vertex at a time and sum over choices. This replaces the restriction $p(t)$ with all its copies tied by $Np(0)+tp'(0)$, since each individual variable occurs affinely. This expression is again nonzero for $t$ in the upper half-plane or zero, by $-p'(0)/p(0)=\sum 1/r$ over roots in the closed lower half-plane. Repeat for all vertices and set $t=1/x$. The resulting normalized average over independent labels in $[N]$ has only real roots. Ties have probability tending to zero, so the monic limit is real-rooted.

Let $k$ be the matching number. All determinants have degree at most $k$ in the edge-pair count, i.e. are divisible by $x^{n-2k}$, by their permutation expansion. In the average the coefficient of $x^{n-2k}$ is nonzero. Up to a common sign it is a sum of squares of Pfaffians. On a principal subgraph covered by a maximum matching, place its matched pairs consecutively. Flipping the two labels of each pair independently changes only that edge sign. The Pfaffian has a nonzero coefficient on the monomial using all those signs, so cannot vanish on every sign choice.

If the $k$ positive roots are distinct, put them as weights on the matching, initially with zero entries elsewhere. The map from the matching weights to the $k$ nonleading coefficients in $x^{n-2j}$ has nonsingular Jacobian, by the Vandermonde determinant on the squared weights. By the implicit function theorem one can make every other edge sufficiently small and nonzero and adjust the matching weights to preserve the coefficients. This gives exact support.

## Enumeration and exact polynomial computation

Delete a minimum-degree vertex. The parent graph may be disconnected, so keep every parent through order nine. Try all sets of neighbours of the new vertex that make it a vertex of minimum degree. In a parent of minimum degree $d$, the new degree is at most $d+1$, and equality requires connection to every vertex of degree $d$. This proves coverage inductively. Canonicalization uses color refinement followed by all permutations within color classes except interchangeable twins. In particular equal codes always give the same adjacency matrix up to permutation, so no nonisomorphic pair can be lost. Order ten only requires deduplication at the end.

For a fixed vertex the permutation expansion separates a fixed point, a transposition, and the longer cycles through it. A transposition contributes $-1$. A cycle of length $2l$ contributes $-2(-1)^l$ times the mean of $(-1)^{\#\text{cyclic descents}}$. Rotate the smallest element to the start, then the cyclic descent count is one plus the ordinary descent count on $2l-1$ letters. The Eulerian recurrence gives the weights $-2/3,-4/15,-34/315,-124/2835$ for lengths 4 through 10. Disjoint cycles use independent relative orders. Enumerating undirected paths between pairs of possible neighbours of the new vertex gives the extension formula in mira_small.cpp. All coefficients are stored multiplied by 2835, divisible by the products of denominators for disjoint cycles of total length at most ten. The integer divisions are exact. The absolute sums are bounded by $2835\cdot10!$ since each permutation contributes at most one before scaling, so even multiplication by a further weight numerator fits signed 64-bit arithmetic.

Remove the zero roots, and write $A_G(x)=x^{n-2k}p(x^2)$. A repeated positive root necessitates a nonconstant gcd of $p$ and its derivative modulo both primes 1000000007 and 1000000009 because the leading coefficient 2835 stays invertible. Modular pseudo-remainders reduce after each step, using products and differences of residues that fit in signed 64-bit integers. All 521 candidates left by this one-sided test receive separate existence proofs.

## The 518 rational certificates

The approximate points in mira_approx.json are only starting values. For each graph the verifier retains unit edge entries in a collection of induced components, and chooses at most four further edge entries as variables. The remaining entries are frozen rationally. Every such matrix is real skew-symmetric. A cut of $s$ outside vertices separates $s+2$ selected components, each with eigenvalue $\sqrt P$ for $iX$. All but a possible component of order five are unit edges or three-vertex paths or triangles with unit weights, so their positive eigenvalue is the square root of the number $P$ of their edges. The cut is checked explicitly. Extending eigenvectors by zero gives $s+2$ free coefficients subject to at most $s$ equations, hence multiplicity at least two.

The optional component of order five has $P=1$. Its skew block $W$ satisfies one extra equation
$$
1-S+S^2/2-\operatorname{tr}(W^4)/4=0,\qquad S=-\operatorname{tr}(W^2)/2.
$$
This is $\det(I+iW)=0$ by expansion in the two squared frequencies. The verifier checks the double factor $(y-P)^2$ of the target $p(y)$ directly. With that factor removed we need only $k-2$ power sums by Newton's identities. Pad the positive frequencies by zeros to length $k$ when needed. For $1\le j\le k-2$ impose
$$
F_j=\operatorname{tr}(X^{2j})-2(-1)^j\sum_{\lambda>0}\lambda^{2j}=0,
$$
where the sum uses the target positive roots with multiplicity. The derivative in the upper-triangular entry $X_{ab}$ is $-4j(X^{2j-1})_{ab}$. The extra equation has derivative $2(S-1)W_{ab}+2(W^3)_{ab}$ within the block and zero outside. Thus all equations together imply exact equality of the characteristic polynomials.

To certify an actual solution the verifier takes rational Newton steps rounded to a grid of spacing $10^{-84}$, then checks a contraction on a closed sup-norm box of radius $R=10^{-33}$ about the last rational point $u$. Let $B=F'(u)^{-1}$ and $m\le4$ be the number of variables. Every entry remains below 10 in absolute value, and no edge crosses zero. Each second partial is bounded by $10^{13}$. Indeed $\|X\|_2\le\|X\|_F<100$, an elementary skew direction has norm one, and the differentiated trace gradient gives the bound $4j(2j-1)100^{2j-2}$ for $j\le3$. For the extra equation $S<5000$ and differentiating the displayed gradient gives a bound below $10^6$.

The checked rational inequalities are
$$
\|BF(u)\|_\infty<R/2,\qquad
\|B\|_\infty m^2 10^{13}R<1/2.
$$
Consequently $v\mapsto v-BF(v)$ maps the box into itself with Lipschitz constant below $1/2$. Its fixed point supplies the required nonzero weights.

## Three explicit two-hub cases

In each graph there are two nonadjacent hubs of the same degree $d$ with disjoint neighbour sets. Deleting them leaves four disjoint edges. Exactly $h$ of these edges meet both neighbourhoods, one endpoint in each. Give each internal edge weight 1. Give the two hubs real coupling rows $u,v$ on the eight other vertices, each of squared norm $d$, with their prescribed disjoint supports. Write $J$ for the direct sum of four unit skew blocks. Schur complementation using $(xI+iJ)^{-1}=(xI-iJ)/(x^2-1)$ gives
$$
(x^2-1)^2\{x^2(x^2-1-d)^2-(uJv^\top)^2\}.
$$
The three target triples $(d,h,K)$ with $K=(uJv^\top)^2$ are $(3,2,34/15),(4,2,34/15),(4,4,28/5)$, checked against the exact coefficients. Give every supported entry of $u$ and every unshared supported entry of $v$ weight 1. On the $h$ shared pairs choose entries of $v$, absorbing the sign in $J$, equal in halves to $\cos\theta+\sin\theta$ and $\cos\theta-\sin\theta$, with $\cos\theta=\sqrt K/h$. Their squared norm is $h$, their sum is $\sqrt K$, and none vanishes since $K\ne h^2/2$. This handles all three.

## Scope

All graph calculations in the lower bound are finite and independently reproducible. The exact verifier does not call the numerical search. The 96-vertex proof is separate from the lower bound. No claim is made here about orders 11 through 95. This research draft was developed with AI assistance.
