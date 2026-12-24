"""Test Conjecture 6.6 of arXiv 2612.29742: the average over all labellings of det(x I + i B_lambda) is real-rooted.

B_lambda is the skew-adjacency matrix of the orientation u->v when label(u) < label(v). Expanding the determinant,
fixed points give x, edges give w2 = -1 and an even cycle of length 2k gives -2 (-1)^b w2^k, with b the number of edges
traversed against the orientation. For a uniform labelling, disjoint cycles get independent orientations, so the average
is a sum over spanning families of isolated vertices, edges and even cycles with cycle weight a_{2k} w2^k, where
a_{2k} = -2 E[(-1)^{cyclic descents}] over random permutations of length 2k. Brute force over labellings checks this
formula on small graphs before it is used."""
import itertools, random, sys, time
from fractions import Fraction
from math import factorial
import networkx as nx
import numpy as np
import sympy as sp

X = sp.symbols("x")

def cyc_weight(m):
    tot = 0
    for p in itertools.permutations(range(m)):
        tot += (-1) ** sum(p[i] > p[(i + 1) % m] for i in range(m))
    return Fraction(-2 * tot, factorial(m))

A = {m: cyc_weight(m) for m in (4, 6, 8)}
A[10] = None

def even_cycles(G):
    """List of (vertex bitmask, length) for every simple cycle (as an edge set) of even length."""
    out = []
    for c in nx.simple_cycles(G):
        if len(c) % 2 == 0:
            out.append((sum(1 << v for v in c), len(c)))
    return out

def avg_poly(G, w2=-1):
    n = G.number_of_nodes()
    cyc = even_cycles(G)
    if any(L >= 10 for _, L in cyc) and A[10] is None:
        A[10] = cyc_weight(10)
    by_min = {}
    for mask, L in cyc:
        by_min.setdefault((mask & -mask).bit_length() - 1, []).append((mask, L))
    adj = [sum(1 << u for u in G[v]) for v in range(n)]
    memo = {}
    full = (1 << n) - 1
    def f(covered):
        # returns dict degree -> Fraction coefficient for the uncovered part
        if covered == full:
            return {0: Fraction(1)}
        if covered in memo:
            return memo[covered]
        free = full & ~covered
        v = (free & -free).bit_length() - 1
        res = {}
        def add(sub, coef, deg):
            for d, c in sub.items():
                res[d + deg] = res.get(d + deg, 0) + coef * c
        add(f(covered | 1 << v), 1, 1)
        nb = adj[v] & free
        while nb:
            u = (nb & -nb).bit_length() - 1; nb &= nb - 1
            add(f(covered | 1 << v | 1 << u), Fraction(w2), 0)
        for mask, L in by_min.get(v, []):
            if mask & covered == 0:
                add(f(covered | mask), A[L] * Fraction(w2) ** (L // 2), 0)
        memo[covered] = res
        return res
    return f(0)

def brute_avg(G):
    n = G.number_of_nodes()
    tot = sp.zeros(1, 1)[0]
    acc = None
    for lab in itertools.permutations(range(n)):
        B = sp.zeros(n, n)
        for u, v in G.edges():
            if lab[u] < lab[v]: B[u, v], B[v, u] = 1, -1
            else: B[u, v], B[v, u] = -1, 1
        p = sp.expand((X * sp.eye(n) + sp.I * B).det())
        acc = p if acc is None else acc + p
    return sp.expand(acc / factorial(n))

def as_poly(d):
    return sp.Poly(sum(sp.Rational(c.numerator, c.denominator) * X ** k for k, c in d.items()), X)

def real_rooted(P):
    # count_roots counts distinct roots, so test the square-free part (multiplicities do not matter here)
    Q = sp.Poly(sp.quo(P.as_expr(), sp.gcd(P.as_expr(), sp.diff(P.as_expr(), X))), X)
    return Q.count_roots() == Q.degree()

if __name__ == "__main__":
    t0 = time.time()
    # formula check against the definition on small graphs with even cycles
    for G in [nx.cycle_graph(4), nx.complete_graph(4), nx.complete_bipartite_graph(2, 3), nx.wheel_graph(5)]:
        G = nx.convert_node_labels_to_integers(G)
        assert sp.expand(as_poly(avg_poly(G)).as_expr() - brute_avg(G)) == 0, G
    print("formula agrees with brute force; a_4, a_6, a_8 =", A[4], A[6], A[8], flush=True)
    bad, tested = [], 0
    for G in nx.graph_atlas_g()[1:]:
        if G.number_of_nodes() < 2 or not nx.is_connected(G): continue
        tested += 1
        P = as_poly(avg_poly(G))
        if not real_rooted(P):
            bad.append((G.number_of_nodes(), sorted(G.edges()), P.as_expr())); print("NOT REAL-ROOTED:", bad[-1], flush=True)
    print("atlas (all connected graphs on <= 7 vertices):", tested, "tested,", len(bad), "failures,", round(time.time() - t0, 1), "s", flush=True)
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    limit = float(sys.argv[2]) if len(sys.argv) > 2 else 40
    cnt = 0
    while time.time() - t0 < limit:
        n = rng.randint(8, 10); p = rng.choice([.3, .4, .5, .6, .75])
        G = nx.gnp_random_graph(n, p, seed=rng.randint(0, 10 ** 9))
        if not nx.is_connected(G): continue
        cnt += 1
        P = as_poly(avg_poly(G))
        if not real_rooted(P):
            print("NOT REAL-ROOTED:", n, sorted(G.edges()), P.as_expr(), flush=True); break
    print("random graphs on 8-10 vertices:", cnt, "tested", flush=True)
