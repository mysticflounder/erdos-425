# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy"]
# ///
"""Reverse-paired band cascade with m colours per band; optimise cut points.

Band i (i=0..B-1): lower (l_i, l_{i+1}], upper (u_{B-1-i}, u_{B-i}].
Parameters: log l_0, log-ratios r_i = log(l_{i+1}/l_i) > 0, log u_0 - log l_B >= 0,
log-ratios of upper cuts.  Value = sum of band values (exact formula).
"""
import numpy as np, sys, json, csv
from scipy.optimize import minimize
sys.path.insert(0, ".")
from bands_param import band_value

def cuts(z, B):
    l0 = z[0]; lr = np.exp(z[1:B+1]); gap = np.exp(z[B+1]); ur = np.exp(z[B+2:2*B+2])
    logl = l0 + np.concatenate([[0], np.cumsum(lr)])
    logu = logl[-1] + gap + np.concatenate([[0], np.cumsum(ur)])
    return np.exp(logl), np.exp(logu)

def value(z, B, ms, detail=False):
    l, u = cuts(z, B)
    vals = []
    for i in range(B):
        wins = [(l[i], l[i+1]), (u[B-1-i], u[B-i])]
        vals.append(band_value(wins, ms[i]))
    return (sum(vals), vals) if detail else sum(vals)

def from_windows(rows):
    # rows sorted by band index 0..B-1 (band 0 deepest)
    B = len(rows)
    l = [rows[0][0]] + [r[1] for r in rows]
    u = [rows[-1][2]] + [rows[B-1-j][3] for j in range(B)]
    z = [np.log(l[0])] + [np.log(l[i+1]/l[i]) for i in range(B)]
    z = [z[0]] + [np.log(x) for x in z[1:]]
    gap = max(np.log(u[0]/l[-1]), 1e-6)
    z += [np.log(gap)] + [np.log(np.log(u[j+1]/u[j])) for j in range(B)]
    return np.array(z)

def optimise(z0, B, ms):
    f = lambda z: -value(z, B, ms)
    res = minimize(f, z0, method="L-BFGS-B", options={"maxiter": 3000})
    res = minimize(f, res.x, method="Nelder-Mead", options={"maxiter": 20000, "maxfev": 20000, "adaptive": True, "xatol": 1e-10, "fatol": 1e-13})
    res = minimize(f, res.x, method="L-BFGS-B", options={"maxiter": 3000})
    return res.x, -res.fun

if __name__ == "__main__":
    spec = json.loads(sys.argv[1])
    rows = []
    for r in csv.DictReader(open(spec["init"])):
        if r["piece"].startswith("band"):
            rows.append(tuple(float(r[x]) for x in "abcd"))
    B = len(rows)
    z = from_windows(rows)
    ms = spec.get("ms", [1]*B)
    if isinstance(ms, int): ms = [ms]*B
    print("init value", value(z, B, ms))
    for rnd in range(spec.get("rounds", 2)):
        z, v = optimise(z, B, ms)
        # try switching colour counts per band
        changed = False
        for i in range(B):
            for m in spec.get("mchoices", [ms[i]]):
                if m == ms[i]: continue
                trial = list(ms); trial[i] = m
                if value(z, B, trial) > value(z, B, ms) + 1e-12:
                    ms = trial; changed = True
        print(f"round {rnd}: value {value(z, B, ms):.6f} ms={ms}")
        if not changed and rnd > 0: break
    v, vals = value(z, B, ms, detail=True)
    l, u = cuts(z, B)
    out = {"value": v, "ms": ms, "bands": []}
    for i in range(B):
        out["bands"].append({"lower": [l[i], l[i+1]], "upper": [u[B-1-i], u[B-i]], "m": ms[i], "value": vals[i]})
    json.dump(out, open(spec["out"], "w"), indent=1)
    print(json.dumps({"value": v, "ms": ms}))
