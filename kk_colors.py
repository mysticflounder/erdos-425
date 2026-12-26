# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy"]
# ///
import csv, sys
sys.path.insert(0, ".")
from bands_param import band_value
rows = list(csv.DictReader(open(sys.argv[1] if len(sys.argv) > 1 else "kitamura_12band_windows.csv")))
tot = {m: 0.0 for m in range(1, 6)}
best = 0.0
for r in rows:
    if not r["piece"].startswith("band"): continue
    a, b, c, d = (float(r[x]) for x in "abcd")
    vals = {m: band_value([(a, b), (c, d)], m) for m in range(1, 6)}
    for m in vals: tot[m] += vals[m]
    best += max(vals.values())
    print(r["piece"], " ".join(f"m{m}={v:.5f}" for m, v in vals.items()))
print("totals", {m: round(v, 5) for m, v in tot.items()}, "best-per-band", round(best, 5))
