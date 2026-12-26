# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy"]
# ///
"""Parametrised band optimisation (lower window + upper window per band).

Band b: lower window (l_b, l_{b+1}], upper window (u_{pi(b)}, u_{pi(b)+1}],
colour count m_b with multipliers MULTS[:m_b].  Value
  sum_b sqrt(2) * sum_{k} A_k(band) / sqrt(m_b * mass_b)
in units of n^{3/4}/(log n)^{3/2}.  A_k = ordered-pair measure of k s t <= 1.
"""
import numpy as np, sys, json
from scipy.optimize import minimize

MULTS = [1, 2, 3, 5, 7, 11, 13, 17, 19, 23]

def cpm(s0, s1, t0, t1, k):
    if s1 <= s0 or t1 <= t0: return 0.0
    a = 1.0/(k*t1); b = 1.0/(k*t0)
    total = 0.0
    lo, hi = s0, min(s1, a)
    if hi > lo: total += (hi-lo)*(t1-t0)
    lo, hi = max(s0, a), min(s1, b)
    if hi > lo: total += np.log(hi/lo)/k - t0*(hi-lo)
    return total

def band_value(wins, m):
    mass = sum(b - a for a, b in wins)
    if mass <= 0: return 0.0
    tot = 0.0
    for k in MULTS[:m]:
        for (a, b) in wins:
            for (c, d) in wins:
                tot += cpm(a, b, c, d, k)
    return np.sqrt(2.0) * tot / np.sqrt(m * mass)

def unpack(z, B, lo0):
    # z: 2B+2 numbers: log l_0 , log-gaps lower (B), log u_0, log-gaps upper (B)
    l0 = np.exp(z[0]); lg = np.exp(z[1:B+1])
    u0 = np.exp(z[B+1]); ug = np.exp(z[B+2:2*B+2])
    l = np.concatenate([[l0], l0 + np.cumsum(lg)])
    u = np.concatenate([[u0], u0 + np.cumsum(ug)])
    return l, u

def total_value(z, B, ms, perm, tail):
    l, u = unpack(z, B, None)
    # overlap of lower and upper ranges is not allowed: penalise
    pen = 0.0
    if u[0] < l[-1]:
        pen = 1e3*(l[-1]-u[0])
    v = 0.0
    for b in range(B):
        wins = [(l[b], l[b+1]), (u[perm[b]], u[perm[b]+1])]
        v += band_value(wins, ms[b])
    if tail:
        # tail band: (0, l_0] alone, single colour, as one complete-host block (l0<=1)
        v += band_value([(1e-9, l[0])], 1)
    return v - pen

def run(B, ms, perm_kind, restarts=8, seed=1, tail=True):
    rng = np.random.default_rng(seed)
    perm = list(range(B)) if perm_kind == "same" else list(range(B))[::-1]
    best = None
    for r in range(restarts):
        l0 = rng.uniform(0.01, 0.2); lmax = rng.uniform(0.6, 1.0)
        lg = np.full(B, (lmax-l0)/B) * rng.uniform(0.5, 1.5, B)
        u0 = lmax*1.0001 + rng.uniform(0.0, 0.5); umax = rng.uniform(3, 30)
        ug = np.full(B, (umax-u0)/B) * rng.uniform(0.5, 1.5, B)
        z0 = np.concatenate([[np.log(l0)], np.log(lg), [np.log(u0)], np.log(ug)])
        f = lambda z: -total_value(z, B, ms, perm, tail)
        res = minimize(f, z0, method="Nelder-Mead", options={"maxiter": 40000, "maxfev": 40000, "xatol": 1e-9, "fatol": 1e-12, "adaptive": True})
        res = minimize(f, res.x, method="Powell", options={"maxiter": 20000, "xtol": 1e-9, "ftol": 1e-13})
        if best is None or res.fun < best.fun:
            best = res
    l, u = unpack(best.x, B, None)
    return -best.fun, l, u, perm

if __name__ == "__main__":
    spec = json.loads(sys.argv[1])
    B = spec["B"]; ms = spec.get("ms", [1]*B)
    val, l, u, perm = run(B, ms, spec.get("perm", "same"), spec.get("restarts", 6), spec.get("seed", 1), spec.get("tail", True))
    print(json.dumps({"B": B, "ms": ms, "perm": spec.get("perm", "same"), "value": val,
                      "lower": [round(x, 6) for x in l], "upper": [round(x, 6) for x in u]}))
