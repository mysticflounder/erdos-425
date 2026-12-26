# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy"]
# ///
import csv, sys
sys.path.insert(0, ".")
from bands_param import band_value
rows = list(csv.DictReader(open(sys.argv[1] if len(sys.argv) > 1 else "kitamura_12band_windows.csv")))
tot = 0.0
for r in rows:
    if not r["piece"].startswith("band"): continue
    a, b, c, d = (float(r[x]) for x in "abcd")
    v = band_value([(a, b), (c, d)], 1)
    tot += v
    # The bundled csv has the windows only; Kitamura's original csv
    # (records/425_v23_interval_certificate_clean.csv) also has his values.
    theirs = f"theirs={float(r['lower']):.10f}" if r.get("lower") else ""
    print(r["piece"], f"mine={v:.10f}", theirs)
print("sum bands mine", tot)
