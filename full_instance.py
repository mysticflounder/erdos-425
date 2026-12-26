# /// script
# requires-python = ">=3.10"
# dependencies = ["sympy", "numpy"]
# ///
"""End-to-end finite check of the coloured band construction (Erdos #425).
A = (primes <= n minus band primes) + {k_c p p' : kept coloured edges, k_c p p' <= n}.
Checks: A subset [1,n], all pairwise products a*b (a<b) distinct (exhaustive)."""
import sys, random, numpy as np
from sympy import primerange
sys.path.insert(0, ".")
from check_design import bose, build

def instance(n, windows, q, m, mults, seed):
    rt = n ** 0.5
    P = list(primerange(2, n + 1))
    band = [p for p in P if any(a * rt < p <= b * rt for a, b in windows)]
    N, D = bose(q)
    Np, E, _ = build(N, D, m)
    assert Np <= len(band), (Np, len(band))
    rng = random.Random(seed)
    img = rng.sample(band, Np)
    perm = list(range(m)); rng.shuffle(perm)
    kept = set()
    for (x, z), c in E.items():
        k = mults[perm[c]]
        v = k * img[x] * img[z]
        if v <= n:
            kept.add(v)
    bs = set(band)
    A = [p for p in P if p not in bs] + sorted(kept)
    A = np.array(sorted(A), dtype=np.int64)
    assert A[-1] <= n
    i, j = np.triu_indices(len(A), 1)
    prods = A[i] * A[j]
    prods.sort()
    dup = int(np.sum(prods[1:] == prods[:-1]))
    return len(A), len(P), len(kept), dup

for n, wins, q, m, seed in [(30000, [(0.2, 1.0), (1.0, 2.2)], 13, 3, 1),
                            (30000, [(0.2, 1.0), (1.0, 2.2)], 11, 2, 2),
                            (60000, [(0.15, 1.0), (1.0, 2.5)], 17, 3, 3),
                            (60000, [(0.15, 1.0), (1.0, 2.5)], 13, 2, 4)]:
    sz, pi, kept, dup = instance(n, wins, q, m, [1, 2, 3, 5], seed)
    print(f"n={n} q={q} m={m}: |A|={sz} pi(n)={pi} kept_edges={kept} duplicate_products={dup}")
