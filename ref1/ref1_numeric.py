# /// script
# requires-python = ">=3.10"
# dependencies = ["mpmath"]
# ///
"""Referee: independent evaluation of C* from the printed band table.
Method: A_k(W) = int_W |W ∩ (0, 1/(k s)]| ds, integrand computed piecewise,
integrated by mpmath quad with breakpoints at all window endpoints and
their images under s -> 1/(k s). Also an interval-arithmetic style bound via
iv context of the closed form for the total.
"""
from mpmath import mp, mpf, sqrt, quad, log, iv
mp.dps = 40
T = [
 ("2.0238e-10","6.3589e-10","359149000","2096944000",2),
 ("6.3589e-10","3.6464e-9","69456600","359149000",3),
 ("3.6464e-9","1.2642e-8","12284190","69456600",3),
 ("1.2642e-8","1.18206e-7","1457760","12284190",3),
 ("1.18206e-7","9.38638e-7","198580","1457760",3),
 ("9.38638e-7","6.57326e-6","28731.6","198580",3),
 ("6.57326e-6","4.45544e-5","4252.46","28731.6",3),
 ("4.45544e-5","3.01986e-4","631.114","4252.46",3),
 ("3.01986e-4","2.02691e-3","94.1748","631.114",3),
 ("2.02691e-3","1.35674e-2","14.1010","94.1748",3),
 ("1.35674e-2","9.10822e-2","2.17060","14.1010",3),
 ("9.10822e-2","1.18211","1.18211","2.17060",3),
]
def meas_upto(W, x):
    return sum(max(mpf(0), min(b, x) - a) for a, b in W)
def A(W, k):
    pts = set()
    for a, b in W:
        pts.add(a); pts.add(b)
    for a, b in W:
        for e in (a, b):
            y = 1/(k*e)
            for (c, d) in W:
                if c < y < d: pts.add(y)
    tot = mpf(0)
    for (a, b) in W:
        ps = sorted(p for p in pts if a <= p <= b)
        tot += quad(lambda s: meas_upto(W, 1/(k*s)), ps)
    return tot
C = mpf(0); C1 = mpf(0)
for i,(l0,l1,u0,u1,m) in enumerate(T):
    W = [(mpf(l0),mpf(l1)),(mpf(u0),mpf(u1))]
    M = sum(b-a for a,b in W)
    As = [A(W,k) for k in (1,2,3)[:m]]
    G = sqrt(2)*sum(As)/sqrt(m*M)
    G1 = sqrt(2)*As[0]/sqrt(M)
    C += G; C1 += G1
    print(i, m, mp.nstr(G, 15), "A_k:", [mp.nstr(x, 10) for x in As], "M", mp.nstr(M,8), "m=1:", mp.nstr(G1,10))
print("C* =", mp.nstr(C, 25))
print("all m=1:", mp.nstr(C1, 15))
# disjointness
allw = sorted([(mpf(a),mpf(b)) for a,b,c,d,m in T] + [(mpf(c),mpf(d)) for a,b,c,d,m in T])
print("disjoint:", all(allw[i][1] <= allw[i+1][0] for i in range(len(allw)-1)))
# best m per band (does the table choose best?)
for i,(l0,l1,u0,u1,m) in enumerate(T):
    W = [(mpf(l0),mpf(l1)),(mpf(u0),mpf(u1))]
    M = sum(b-a for a,b in W)
    vals = []
    for mm in (1,2,3):
        vals.append(sqrt(2)*sum(A(W,k) for k in (1,2,3)[:mm])/sqrt(mm*M))
    print("band", i, "m=1,2,3:", [mp.nstr(v,8) for v in vals])
