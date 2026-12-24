"""Search small connected unicyclic graphs (even cycle) whose label average has a repeated positive root, then test
numerically whether a real skew matrix with ALL edges nonzero can have that characteristic polynomial.
For a unicyclic graph the spectrum depends only on the squares z_e and on one sign for the cycle."""
import sys, time
from fractions import Fraction as Fr
import networkx as nx, numpy as np
from scipy.optimize import least_squares
nmin, nmax, seconds, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
t0 = time.time(); P = 2 ** 31 - 1
Z = {4: Fr(-2, 3), 6: Fr(-4, 15), 8: Fr(-34, 315), 10: Fr(-124, 2835)}          # cycle weights at w2 = -1

def matching_counts(G):
    """numbers of k-matchings, by edge recursion with memo on frozen edge sets of forests/unicyclic graphs"""
    if G.number_of_edges() == 0: return [1]
    comps = list(nx.connected_components(G))
    if len(comps) > 1:
        r = [1]
        for c in comps:
            if len(c) > 1: r = np.convolve(r, matching_counts(G.subgraph(c))).tolist()
        return [int(q) for q in r]
    leaf = next((v for v in G if G.degree(v) == 1), None)
    u = leaf if leaf is not None else next(iter(G)); v = next(iter(G[u]))
    A = nx.Graph(G); A.remove_edge(u, v); B = nx.Graph(G); B.remove_nodes_from([u, v])
    a, b = matching_counts(A), [0] + matching_counts(B); m = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(m)]

def target(G, C):
    """coefficients of prod (y - lambda_j^2), y = x^2, highest first"""
    m = matching_counts(G); H = nx.Graph(G); H.remove_nodes_from(C); c = matching_counts(H); k = len(C) // 2
    return [Fr((-1) ** j * m[j]) + (Z[len(C)] * (1 if k % 2 == 0 else 1) * (-1) ** (j - k) * c[j - k] if 0 <= j - k < len(c) else 0) for j in range(len(m))]

def repeated(c):
    a = [q.numerator * pow(q.denominator, P - 2, P) % P for q in c]; n = len(a) - 1
    b = [a[i] * (n - i) % P for i in range(n)]
    def trim(p):
        i = 0
        while i < len(p) and p[i] == 0: i += 1
        return p[i:]
    a, b = trim(a), trim(b)
    while b:
        inv = pow(b[0], P - 2, P)
        while len(a) >= len(b):
            q = a[0] * inv % P; a = trim([(a[i] - q * b[i]) % P if i < len(b) else a[i] for i in range(len(a))][0:]) if q else a[1:]
        a, b = b, a
    return len(a) - 1

seen, hits = {}, []
for n in range(nmin, nmax + 1):
    for T in nx.nonisomorphic_trees(n):
        for u, v in nx.non_edges(T):
            C = nx.shortest_path(T, u, v)
            if len(C) % 2 or len(C) not in Z: continue
            G = nx.Graph(T); G.add_edge(u, v); key = (n, len(C), nx.weisfeiler_lehman_graph_hash(G, iterations=4))
            if key in seen: continue
            seen[key] = 1; c = target(G, C); d = repeated(c)
            if d: hits.append((n, G, C, c, d))
    print(f"n={n}: {sum(k[0]==n for k in seen)} unicyclic graphs, {sum(h[0]==n for h in hits)} with a repeated positive root, {time.time()-t0:.0f}s", flush=True)
rng = np.random.default_rng(seed); fails = []; done = 0
order = list(range(len(hits))); rng.shuffle(order)
for i in order:
    if time.time() - t0 > seconds: break
    n, G, C, c, d = hits[i]; nodes = list(G); ix = {v: k for k, v in enumerate(nodes)}; E = [(ix[a], ix[b]) for a, b in G.edges()]
    lam = np.sort(np.sqrt(np.maximum(np.roots([float(q) for q in c]).real, 0)))[::-1]; k = len(lam); best = 9
    cyc = {frozenset((ix[C[j]], ix[C[j - 1]])) for j in range(len(C))}; first = next(j for j, e in enumerate(E) if frozenset(e) in cyc)
    for trial in range(24):
        sg = 1 if trial % 2 else -1
        def f(s):
            M = np.zeros((n, n), complex); w = np.exp(s)
            for j, (a, b) in enumerate(E): q = w[j] * (sg if j == first else 1); M[a, b] = 1j * q; M[b, a] = -1j * q
            return np.linalg.eigvalsh(M)[::-1][:k] - lam
        r = least_squares(f, rng.uniform(-.7, .7, len(E)), bounds=(-3, 2.5), xtol=1e-13, ftol=1e-13, max_nfev=150)
        best = min(best, np.abs(r.fun).max())
        if best < 1e-7: break
    done += 1
    if best > 1e-5: fails.append((best, n, len(C), sorted(G.edges()), [str(q) for q in c], d))
print("tested", done, "of", len(hits), "; not realised numerically:", len(fails))
for f in sorted(fails, key=lambda q: (q[1], -q[0]))[:12]: print("  ", "%.1e" % f[0], *f[1:])
