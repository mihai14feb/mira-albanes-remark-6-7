"""Independent numerical checks of the steps of the proof (not part of the proof).

(1) General theorem: for a Hermitian V x V matrix a, a finite label set L and a Hermitian kernel h on L,
    sum over t: V -> L of det(x I + (a_uv h(t_u, t_v))) has only real roots.
(2) One averaging step: sum_s D(z on copy s of block v) = N p(0) + z p'(0), p(z) = D(z on the whole block v),
    where D(Y) = det(I + K diag Y), K = a (x) h.
(3) Limit: N^{-n} sum_t det(x I + i a_uv sgn(t_v - t_u)) -> average over labellings, error O(1/N)."""
import itertools
from math import factorial
import numpy as np
rng = np.random.default_rng(7)

def herm(n, zero_diag=False):
    m = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)); m = (m + m.conj().T) / 2
    if zero_diag: np.fill_diagonal(m, 0)
    return m

worst = 0
for trial in range(400):
    n, N = rng.integers(2, 5), rng.integers(1, 5)
    a, h = herm(n, trial % 2 == 0), herm(N)
    p = sum(np.poly(-(a * h[np.ix_(t, t)])) for t in itertools.product(range(N), repeat=n)) / N ** n
    r = np.roots(p); worst = max(worst, np.abs(r.imag).max())
print("(1) largest |Im root| over 400 random Hermitian kernels:", f"{worst:.2e}")

err = 0
for _ in range(100):
    n, N = 3, 3
    K = np.kron(herm(n), herm(N)); D = lambda Y: np.linalg.det(np.eye(n * N) + K * Y[None, :])
    Y = rng.normal(size=n * N) + 1j * rng.random(n * N); v = 1; z = .3 + .7j
    def on(w): Z = Y.copy(); Z[v * N:(v + 1) * N] = w; return D(Z)
    pts = np.exp(2j * np.pi * np.arange(N + 1) / (N + 1)); c = np.fft.fft([on(q) for q in pts]) / (N + 1)
    lhs = sum(on(z * np.eye(N)[s]) for s in range(N)); err = max(err, abs(lhs - (N * c[0] + z * c[1])) / (1 + abs(lhs)))
print("(2) largest relative error of the averaging identity:", f"{err:.2e}")

n = 4; E = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]; adj = np.zeros((n, n)); 
for u, w in E: adj[u, w] = adj[w, u] = 1
poly = lambda t: np.poly(-1j * adj * np.sign(np.subtract.outer(t, t)).T).real
exact = sum(poly(np.array(l)) for l in itertools.permutations(range(n))) / factorial(n)
for N in (4, 8, 16):
    q = sum(poly(np.array(t)) for t in itertools.product(range(N), repeat=n)) / N ** n
    print(f"(3) N={N:3d}  max coefficient error {np.abs(q - exact).max():.4f}   N*error {N*np.abs(q - exact).max():.3f}")
print("    exact average (K4 minus an edge):", np.round(exact, 6))
