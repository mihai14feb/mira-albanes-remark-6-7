"""Numerical and exact checks for the 1646-vertex counterexample (paper/exact-support-counterexample.pdf).

Checks the size of the graph, the eigenvalue multiplicities used in Lemma 5 on one random labelling, the pendant lemma
(Lemma 3) on random matrices, the reduction to the cycle (Section 5) and the equations of Section 7. This is not a proof.
"""
import numpy as np, sympy as sp
rng = np.random.default_rng(5); k = 3
def cor(n, E, m):
    E, L = list(E), []
    for a in range(n):
        for _ in range(m[a]): E.append((a, n + len(L))); L.append(a)
    return n + len(L), E, len(L)
def build(M):
    c = len(M); n4, E4 = c, [(i, (i + 1) % c) for i in range(c)]
    n3, E3, l3 = cor(n4, E4, M); n2, E2, l2 = cor(n3, E3, [k] * n3); n1, E1, l1 = cor(n2, E2, [k] * n2)
    n0, E0, l0 = cor(n1, E1, [0] * c + [k] * (n1 - c)); return (n0, n1, n2, n3, n4), (l0, l1, l2, l3), E0
def herm(n, E, w):
    H = np.zeros((n, n), complex)
    for (a, b), t in zip(E, w): H[a, b] = 1j * t; H[b, a] = -1j * t
    return H
N, L, E = build([4, 4, 3, 3, 3, 3]); print("order", N[0], "edges", len(E), "layers L0..L3", L)
lab = rng.permutation(N[0]); w = [1.0 if lab[a] < lab[b] else -1.0 for a, b in E]
ev = np.linalg.eigvalsh(herm(N[0], E, w)); s = np.sqrt(k)
def up(Y): return [(Y + e * np.sqrt(Y * Y + 4 * k)) / 2 for e in (1, -1)]
Z1 = up(0); Z2 = [x for e in (s, -s) for x in up(e)]; Z3 = [x for e in (s, -s) for y in up(e) for x in up(y)]
for j, Z in ((1, Z1), (2, Z2), (3, Z3)):
    print("layer", j, "needed", L[j] - N[j + 1], "found", [int((abs(ev - z) < 1e-8).sum()) for z in Z])
# pendant lemma on random reduced matrices
bad = tight = 0
for _ in range(4000):
    a = rng.integers(1, 5); m = rng.integers(3, 6, a); I = [(u, i) for u in range(a) for i in range(m[u])]; n = a + len(I)
    A = np.zeros((n, n), complex); B = rng.normal(size=(a, a)); A[:a, :a] = 1j * (B - B.T) * rng.integers(0, 2); d = rng.normal(size=n)
    res = rng.random(len(I)) < rng.choice([.3, .8, 1]); d[a:][res] = 0
    if rng.random() < .5: d[:a] = 0
    for t, (u, _) in enumerate(I): x = rng.normal() + 2; A[u, a + t] = 1j * x; A[a + t, u] = -1j * x
    ker = n - np.linalg.matrix_rank(np.diag(d) - A, tol=1e-9); has = {u for t, (u, _) in enumerate(I) if res[t]}; q0 = a - len(has)
    bad += ker > res.sum() - (a - q0) + q0; bad += (ker >= len(I) - a) and not res.all(); bad += res.all() and ker < len(I) - a; tight += res.all()
print("pendant lemma violations", bad, "(all-resonant cases", tight, ")")
# reduction to the core when L1, L2, L3 are rigid, arbitrary core weights
N, L, E = build([3, 3, 3, 3]); wt = np.ones(len(E)); c = 4; core = rng.uniform(.5, 2, len(E)); b = np.zeros((c, 4))
for t, (u, v) in enumerate(E):
    if u < c and v < c: wt[t] = core[t]
    elif u < c: wt[t] = core[t]; j = 3 if v < N[3] else 2 if v < N[2] else 1; b[u, j] += core[t] ** 2
H = herm(N[0], E, wt); err = 0
for x in (4.3, 5.1, -6.2):
    y1 = x - k / x; y2 = y1 - k / y1; y3 = y2 - k / y2
    lhs = np.linalg.slogdet(x * np.eye(N[0]) - H); W = np.diag([x - b[v, 1] / y1 - b[v, 2] / y2 - b[v, 3] / y3 for v in range(c)]) - H[:c, :c]
    r = np.linalg.slogdet(W); err = max(err, abs(lhs[1] - r[1] - L[0] * np.log(abs(x)) - L[1] * np.log(abs(y1)) - L[2] * np.log(abs(y2)) - L[3] * np.log(abs(y3))))
print("core reduction, log error %.1e" % err)
# final comparison on the cycle (Section 7), exact
u, v = sp.symbols("u v"); x = sp.symbols("x0:6"); d = [u, u, v, v, v, v]; Mx = sp.zeros(6)
for i in range(6): Mx[i, i] = d[i]; j = (i + 1) % 6; Mx[i, j] += sp.I * x[i]; Mx[j, i] -= sp.I * x[i]
P = sp.Poly(sp.expand(Mx.det(method="berkowitz")), u, v); one = P.as_expr().subs({t: 1 for t in x}); D = sp.Poly(sp.expand(P.as_expr() - one), u, v)
z = sp.symbols("z0:6", positive=True); eqs = [sp.expand(c_).subs({x[i] ** 2: z[i] for i in range(6)}) for m, c_ in D.terms() if m != (0, 0)]
print("Section 7 equations:", eqs); print("solutions:", sp.solve(eqs, z, dict=True)); print("constant term:", sp.factor(P.coeff_monomial(1)))
