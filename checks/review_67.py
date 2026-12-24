"""Independent checks for the review of the Remark 6.7 manuscript (own code, not the script printed in the PDF)."""
import importlib.util, itertools, pathlib, random, sys, time
from fractions import Fraction as Fr
from math import factorial
import networkx as nx, numpy as np
from sympy import Poly, symbols, ZZ
t0 = time.time(); part = sys.argv[1]
spec = importlib.util.spec_from_file_location("cm", pathlib.Path(__file__).with_name("label_average_polynomial.py"))
cm = importlib.util.module_from_spec(spec); spec.loader.exec_module(cm)
RED = {0, 1, 4, 5}

if part == "A":
    # F(u,v) as a true average of 8x8 determinants over all 7! orders, on a grid, against the claimed coefficients
    P = np.array([(0,) + p for p in itertools.permutations(range(1, 8))]); M = np.zeros((len(P), 8, 8), complex)
    for j in range(8):
        k = (j + 1) % 8; s = np.sign(P[:, k] - P[:, j]); M[:, j, k] = 1j * s; M[:, k, j] = -1j * s
    def F(u, v): return np.linalg.det(M + np.diag([u if i in RED else v for i in range(8)])).mean().real
    G = nx.cycle_graph(8); coef = {}
    for r in range(5):
        for m in itertools.combinations(range(8), r):
            used = {q for e in m for q in (e, (e + 1) % 8)}
            if len(used) == 2 * r and len(used) < 8:
                key = (4 - len(used & RED), 4 - len(used - RED)); coef[key] = coef.get(key, 0) + (-1) ** r
    coef[0, 0] = Fr(596, 315)
    err = max(abs(F(u, v) - sum(float(c) * u ** a * v ** b for (a, b), c in coef.items())) for u in (-2.3, .4, 1.7) for v in (-1.1, .6, 3))
    print("F(u,v): average of 5040 determinants vs coefficients, max error %.1e;" % err, "table", [coef[k] for k in [(2, 4), (4, 2), (3, 3), (0, 4), (4, 0), (2, 2)]])
    # the full graph with 491592 vertices, evaluated modulo a prime at random points
    p = 2 ** 61 - 1; adj = [[] for _ in range(8)]
    def new(par): adj.append([]); adj[par].append(len(adj) - 1); return len(adj) - 1
    for r in sorted(RED):
        for _ in range(16):
            c = new(r)
            for _ in range(12):
                q = c
                for _ in range(64):
                    q = new(q); [new(q) for _ in range(9)]
    n = len(adj); inv = lambda a: pow(a, p - 2, p)
    def tree(x, order, kids):
        f, g = {}, {}
        for v in order:
            pr, su = 1, 0
            for c in kids(v): pr = pr * f[c] % p; su = (su + g[c] * inv(f[c])) % p
            g[v] = pr; f[v] = (x * pr - su * pr) % p
        return f, g
    ok = True
    for _ in range(2):
        x = random.randrange(p); f, g = tree(x, range(n - 1, 7, -1), lambda v: adj[v])
        # cycle vertex j with its trees: diagonal d_j = f_j/g_j; continuants along the cycle give the matching polynomial
        d, off = [], 1
        for j in range(8):
            pr = 1; su = 0
            for c in adj[j]: pr = pr * f[c] % p; su = (su + g[c] * inv(f[c])) % p
            off = off * pr % p; d.append((x - su) % p)
        def cont(ds):
            a, b = 1, 0
            for t in ds: a, b = (t * a - b) % p, a
            return a
        match = (cont(d) - cont(d[1:7])) % p
        direct = off * (match - 34 * inv(315)) % p
        o, c = 1, (x * x - 9) % p
        for _ in range(63): o, c = c, ((x * x - 9) * c - x * x * o) % p
        A, B = c, x * (c - 12 * o) % p; u = (x - 16 * A * inv(B)) % p
        Fu = sum((k if isinstance(k, int) else k.numerator * inv(k.denominator)) * pow(u, a, p) * pow(x, b, p) for (a, b), k in coef.items()) % p
        ok &= direct == pow(x, 6144 * 64, p) * pow(A, 704, p) * pow(B, 64, p) * Fu % p
    print("vertices:", n, "| formula for P_G agrees with a direct tree recursion on the whole graph mod 2^61-1:", ok)
    X = Poly(symbols("x"), domain=ZZ); o, c = X ** 0, X ** 2 - 9
    for _ in range(63): o, c = c, (X ** 2 - 9) * c - X ** 2 * o
    A, B = c, X * (c - 12 * o)
    print("gcd(A,B) degree", A.gcd(B).degree(), "deg B", B.degree(), "roots above 2:", A.count_roots(2, None), B.count_roots(2, None), "%.0fs" % (time.time() - t0))
else:
    # cut lemma with random nonzero weights: branches are stars/paths sharing a chosen eigenvalue
    rng = np.random.default_rng(5); bad = 0
    for _ in range(300):
        k, a = rng.integers(2, 6), 2; core = 5; blocks = []; t = 1.0
        for v in range(a):
            for q in range(k):
                w = rng.normal(size=3); J = np.zeros((3, 3)); J[0, 1] = J[1, 0] = w[0]; J[1, 2] = J[2, 1] = w[1]
                if q == 0 or rng.random() < .6: J *= t / np.hypot(w[0], w[1])
                blocks.append((v, J))
        N = core + 3 * len(blocks); H = np.zeros((N, N)); C = rng.normal(size=(core, core)); C = C + C.T
        if rng.random() < .5:
            R = C[a:, a:]; C[a:, a:] = R + (t - np.linalg.eigvalsh(R)[0]) * np.eye(core - a)
        H[:core, :core] = C
        for i, (v, J) in enumerate(blocks):
            s = core + 3 * i; H[s:s + 3, s:s + 3] = J; H[v, s] = H[s, v] = rng.normal() + 2
        mu = lambda Z: int((np.abs(np.linalg.eigvalsh(Z) - t) < 1e-8).sum())
        bad += mu(H) != sum(mu(J) for _, J in blocks) - a + mu(C[a:, a:])
    print("cut lemma, 300 random weighted cases, mismatches:", bad)
    for k in (2, 3, 4):
        G = nx.Graph()
        for i in range(k): nx.add_path(G, ["s", (i, 0), (i, 1), "t"])
        d = cm.avg_poly(nx.convert_node_labels_to_integers(G), 1).get(0, 0); print("  D_%d =" % k, d, "claimed", Fr(k * (2 * k + 13), 15))
    def block_ok(G):
        return all((lambda H: H.number_of_edges() == H.order() * (H.order() - 1) // 2 or (H.order() % 2 == 1 and all(x == 2 for _, x in H.degree())))(G.subgraph(b)) for b in nx.biconnected_components(G))
    mism = tested = special = 0
    for G in nx.graph_atlas_g()[1:]:
        n = G.order()
        if n <= 7 and block_ok(G) and any(len(b) >= 4 and G.subgraph(b).number_of_edges() == len(b) * (len(b) - 1) // 2 for b in nx.biconnected_components(G)): special += 1
        if n > 6 or time.time() - t0 > 60: continue
        integral = all(Fr(cm.avg_poly(nx.convert_node_labels_to_integers(G.subgraph(S)), 1).get(0, 0)).denominator == 1 for r in (2, 4, 6) for S in itertools.combinations(G.nodes(), r))
        tested += 1; mism += integral != block_ok(G)
    print("Appendix A on graphs with <= 6 vertices:", tested, "tested, mismatches", mism, "| block graphs with an even cycle, <= 7 vertices:", special, "(the paper's search reports 46)")
    # contained support: matching realisation on random graphs
    worst = 0
    for G in random.Random(1).sample([g for g in nx.graph_atlas_g()[53:] if g.number_of_edges()], 150):
        n = G.order(); d = cm.avg_poly(G); c = [float(d.get(n - j, 0)) for j in range(n + 1)]; nu = len(nx.max_weight_matching(G, True))
        assert all(d.get(n - 2 * j, 0) == 0 for j in range(nu + 1, n // 2 + 1))
        y = np.roots([c[2 * j] for j in range(nu + 1)]); worst = max(worst, np.abs(y.imag).max(), -y.real.min())
    print("contained support: lambda_j^2 real and positive on 150 graphs, worst violation %.1e" % max(worst, 0), "%.0fs" % (time.time() - t0))
