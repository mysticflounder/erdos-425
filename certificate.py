# /// script
# requires-python = ">=3.10"
# dependencies = ["mpmath"]
# ///
"""High-precision evaluation of the 12-band, multi-colour coefficient C for Erdos #425.

Windows are given as exact decimal strings (rounded from the optimiser output).
Band value  G = sqrt(2) * sum_{k in K_m} A_k / sqrt(m * M),  M = total window length,
A_k = ordered-pair Lebesgue measure of {(s,t) in W x W : k s t <= 1},  W = union of windows.
K_2 = {1,2}, K_3 = {1,2,3}.  Each cell-pair measure is evaluated in closed form:
 meas{(s,t) in [s0,s1]x[t0,t1]: kst<=1} = int_{s0}^{s1} (clip(1/(ks), t0, t1) - t0) ds.
Also cross-checks the closed form against direct numerical quadrature.
"""
from mpmath import mp, mpf, sqrt, log, quad
mp.dps = 50
MULTS = [1, 2, 3, 5]

BANDS = [  # (lower window, upper window, m)
 (("2.0238e-10", "6.3589e-10"), ("359149000", "2096944000"), 2),
 (("6.3589e-10", "3.6464e-9"), ("69456600", "359149000"), 3),
 (("3.6464e-9", "1.2642e-8"), ("12284190", "69456600"), 3),
 (("1.2642e-8", "1.18206e-7"), ("1457760", "12284190"), 3),
 (("1.18206e-7", "9.38638e-7"), ("198580", "1457760"), 3),
 (("9.38638e-7", "6.57326e-6"), ("28731.6", "198580"), 3),
 (("6.57326e-6", "4.45544e-5"), ("4252.46", "28731.6"), 3),
 (("4.45544e-5", "3.01986e-4"), ("631.114", "4252.46"), 3),
 (("3.01986e-4", "2.02691e-3"), ("94.1748", "631.114"), 3),
 (("2.02691e-3", "1.35674e-2"), ("14.1010", "94.1748"), 3),
 (("1.35674e-2", "9.10822e-2"), ("2.17060", "14.1010"), 3),
 (("9.10822e-2", "1.18211"), ("1.18211", "2.17060"), 3),
]

def cpm(s0, s1, t0, t1, k):
    if s1 <= s0 or t1 <= t0: return mpf(0)
    a = 1/(k*t1); b = 1/(k*t0)
    tot = mpf(0)
    lo, hi = s0, min(s1, a)
    if hi > lo: tot += (hi-lo)*(t1-t0)
    lo, hi = max(s0, a), min(s1, b)
    if hi > lo: tot += log(hi/lo)/k - t0*(hi-lo)
    return tot

def cpm_quad(s0, s1, t0, t1, k):
    f = lambda s: max(mpf(0), min(t1, 1/(k*s)) - t0)
    pts = [s0] + [x for x in (1/(k*t1), 1/(k*t0)) if s0 < x < s1] + [s1]
    return quad(f, pts)

def band(wins, m, check=False):
    M = sum(b - a for a, b in wins)
    A = mpf(0)
    for k in MULTS[:m]:
        for (a, b) in wins:
            for (c, d) in wins:
                v = cpm(a, b, c, d, k)
                if check:
                    w = cpm_quad(a, b, c, d, k)
                    assert abs(v - w) < mpf(10)**-25 * (1 + abs(v)), (a, b, c, d, k, v, w)
                A += v
    return sqrt(2) * A / sqrt(m * M)

tot = mpf(0); tot1 = mpf(0)
prev_hi = mpf(0)
allw = []
for i, (lo, up, m) in enumerate(BANDS):
    wins = [(mpf(lo[0]), mpf(lo[1])), (mpf(up[0]), mpf(up[1]))]
    allw += wins
    g = band(wins, m, check=True)
    g1 = band(wins, 1)
    tot += g; tot1 += g1
    print(f"band {i:2d} m={m} G={mp.nstr(g, 12)}   (same windows, m=1: {mp.nstr(g1, 12)})")
# disjointness of all windows
allw.sort()
for (a, b), (c, d) in zip(allw, allw[1:]):
    assert b <= c, ((a, b), (c, d))
assert all(a > 0 and a < b for a, b in allw)
print("windows pairwise disjoint: OK")
print("C =", mp.nstr(tot, 20)); print("same windows, all m=1:", mp.nstr(tot1, 12))
