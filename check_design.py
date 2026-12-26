# /// script
# requires-python = ">=3.10"
# dependencies = ["sympy"]
# ///
"""Brute-force check of the multi-colour Singer/Bose designs for Erdos #425.

For a design (vertex set T, coloured edges), assign distinct primes to the
vertices, multiplier k_c to colour c, form A = {k_c * p_x * p_z} together with
a set of extra primes (including the small primes used as multipliers), and
check that all products a*b (a<b in A) are distinct.  Also checks the
combinatorial condition (each vertex pair is the endpoint pair of at most one
monochromatic cherry; no doubled edges).
"""
import itertools, sys
from sympy import primerange, isprime

def poly_mulmod(a, b, f, q):
    # a,b: coefficient lists low->high, deg<3 ; f monic cubic [f0,f1,f2,1]
    res = [0]*5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i+j] = (res[i+j] + x*y) % q
    for d in (4, 3):
        c = res[d]
        if c:
            res[d] = 0
            for t in range(3):
                res[d-3+t] = (res[d-3+t] - c*f[t]) % q
    return res[:3]

def singer(q):
    N = q*q + q + 1
    order = q**3 - 1
    for f0 in range(1, q):
        for f1 in range(q):
            for f2 in range(q):
                f = [f0, f1, f2, 1]
                # check x has order q^3-1 (primitive) by brute force powers
                cur = [1, 0, 0]
                seen_one_at = None
                for i in range(1, order+1):
                    cur = poly_mulmod(cur, [0, 1, 0], f, q)
                    if cur == [1, 0, 0]:
                        seen_one_at = i
                        break
                if seen_one_at != order:
                    continue
                D = []
                cur = [1, 0, 0]
                for i in range(N):
                    if cur[2] == 0:
                        D.append(i)
                    cur = poly_mulmod(cur, [0, 1, 0], f, q)
                return N, D
    raise RuntimeError("no primitive cubic")

def bose(q):
    # relative difference set in Z_{q^2-1}: D = {i : alpha^i - alpha in F_q}... use
    # standard: D = { i : alpha^i in alpha + F_q }, alpha primitive in F_{q^2}
    from sympy import Poly, symbols
    order = q*q - 1
    for f0 in range(1, q):
        for f1 in range(q):
            f = [f0, f1, 1]
            def mul(a, b):
                r = [0]*3
                for i, x in enumerate(a):
                    for j, y in enumerate(b):
                        r[i+j] = (r[i+j] + x*y) % q
                c = r[2]
                if c:
                    r[2] = 0
                    r[0] = (r[0] - c*f[0]) % q
                    r[1] = (r[1] - c*f[1]) % q
                return r[:2]
            cur = [1, 0]
            ok = None
            for i in range(1, order+1):
                cur = mul(cur, [0, 1])
                if cur == [1, 0]:
                    ok = i
                    break
            if ok != order:
                continue
            D = []
            cur = [1, 0]
            for i in range(order):
                if cur[1] == 1:   # alpha^i = t + alpha  (coefficient of alpha is 1)
                    D.append(i)
                cur = mul(cur, [0, 1])
            return order, D
    raise RuntimeError

def check_diffset(N, D, H=None):
    cnt = {}
    for a in D:
        for b in D:
            if a != b:
                d = (a - b) % N
                cnt[d] = cnt.get(d, 0) + 1
    return max(cnt.values()), len(cnt)

def build(N, D, m):
    assert N % m == 0
    Np = N // m
    V = [j*Np for j in range(m)]
    Dset = set(D)
    edges = {}
    for x in range(Np):
        for z in range(x+1, Np):
            cols = [ci for ci, c in enumerate(V) if (x + z + c) % N in Dset]
            if len(cols) == 1:
                edges[(x, z)] = cols[0]
            elif len(cols) > 1:
                edges[(x, z)] = None  # doubled: drop
    E = {e: c for e, c in edges.items() if c is not None}
    ndouble = sum(1 for c in edges.values() if c is None)
    return Np, E, ndouble

def comb_check(Np, E):
    # each unordered pair {x,y} has at most one monochromatic cherry
    adj = {}
    for (x, z), c in E.items():
        adj.setdefault((x, c), set()).add(z)
        adj.setdefault((z, c), set()).add(x)
    pairs = {}
    for (v, c), nb in adj.items():
        for a, b in itertools.combinations(sorted(nb), 2):
            pairs[(a, b)] = pairs.get((a, b), 0) + 1
    return max(pairs.values()) if pairs else 0

def int_check(Np, E, mults, extra_primes):
    vp = list(primerange(1000, 10**6))[:Np]
    A = set(extra_primes)
    for (x, z), c in E.items():
        A.add(mults[c] * vp[x] * vp[z])
    A = sorted(A)
    seen = {}
    for i in range(len(A)):
        for j in range(i+1, len(A)):
            pr = A[i]*A[j]
            if pr in seen:
                return False, (seen[pr], (A[i], A[j])), len(A)
            seen[pr] = (A[i], A[j])
    return True, None, len(A)

if __name__ == "__main__":
    mults = [1, 2, 3, 5, 7, 11, 13]
    extra = list(primerange(2, 200))
    for q, m in [(4, 3), (7, 3), (13, 3), (7, 1), (13, 1)]:
        if not isprime(q):
            continue
        N, D = singer(q)
        mx, nd = check_diffset(N, D)
        Np, E, nd2 = build(N, D, m)
        cc = comb_check(Np, E)
        ok, wit, size = int_check(Np, E, mults, extra)
        deg = 2*len(E)/Np
        print(f"Singer q={q} N={N} |D|={len(D)} maxdiffmult={mx} ndiffs={nd} m={m} |T|={Np} edges={len(E)} doubled={nd2} avgdeg={deg:.2f} maxMonoCherry={cc} intSidon={ok} |A|={size} {wit if wit else ''}")
    for q, m in [(5, 2), (7, 2), (11, 2), (7, 3), (13, 2), (11, 3)]:
        N, D = bose(q)
        Np, E, nd2 = build(N, D, m)
        cc = comb_check(Np, E)
        ok, wit, size = int_check(Np, E, mults, extra)
        print(f"Bose q={q} N={N} |D|={len(D)} m={m} |T|={Np} edges={len(E)} doubled={nd2} avgdeg={2*len(E)/Np:.2f} maxMonoCherry={cc} intSidon={ok} |A|={size} {wit if wit else ''}")
    # negative control: merge two colours into the same multiplier -> must fail
    N, D = singer(13)
    Np, E, _ = build(N, D, 3)
    ok, wit, size = int_check(Np, E, [1, 1, 2], extra)
    print("negative control (colours 0,1 both multiplier 1):", ok, wit)
    ok, wit, size = int_check(Np, E, [1, 2, 4], extra)
    print("negative control (multipliers 1,2,4, not mult. Sidon):", ok, wit)
