# /// script
# requires-python = ">=3.10"
# dependencies = ["sympy"]
# ///
"""Referee: independent brute-force check of Lemma 1, Lemma 2 (MC + degree bound),
and Lemma 3 (integer realisation, all pairwise products distinct), with a negative control."""
import itertools, random, sys
from sympy import primerange, isprime

def field(q):
    # find monic irreducible x^2+f1 x+f0 whose root alpha is primitive in F_{q^2}
    N = q*q - 1
    fac = [p for p in range(2, N+1) if N % p == 0 and isprime(p)]
    for f1 in range(q):
        for f0 in range(1, q):
            if any((x*x + f1*x + f0) % q == 0 for x in range(q)):
                continue
            def mul(u, v):
                a0, a1 = u; b0, b1 = v
                c0 = a0*b0; c1 = a0*b1 + a1*b0; c2 = a1*b1
                # alpha^2 = -f1 alpha - f0
                return ((c0 - c2*f0) % q, (c1 - c2*f1) % q)
            # powers
            pw = [(1, 0)]
            for i in range(N):
                pw.append(mul(pw[-1], (0, 1)))
            if pw[N] != (1, 0):
                continue
            if any(pw[N//p] == (1, 0) for p in fac):
                continue
            return f1, f0, pw[:N]
    raise RuntimeError

def bose(q):
    f1, f0, pw = field(q)
    N = q*q - 1
    log = {pw[i]: i for i in range(N)}
    D = sorted(log[(s % q, 1)] for s in range(q))
    return N, D

def check_lemma1(N, D):
    cnt = {}
    for d in D:
        for e in D:
            if d != e:
                g = (d - e) % N
                cnt[g] = cnt.get(g, 0) + 1
    return max(cnt.values()) <= 1, len(D)

def design(q, m):
    N, D = bose(q)
    Dset = set(D)
    step = N // m
    V = [i*step for i in range(m)]
    # random transversal T: for each coset pick a random rep
    reps = list(range(step))  # cosets of V are {r + V}, r in [0, step)
    T = [ (r + random.choice(V)) % N for r in reps]
    rich = {}
    for r in range(step):
        rich[r] = sum(1 for c in V if (r + c) % N in Dset) >= 2
    edges = {}
    for i in range(len(T)):
        for j in range(i+1, len(T)):
            x, z = T[i], T[j]
            s = (x + z) % N
            r = s % step
            if rich[r]:
                continue
            cs = [c for c in V if (x + z + c) % N in Dset]
            if len(cs) == 1:
                edges[(i, j)] = V.index(cs[0])
    return N, D, T, edges, sum(rich.values())

def check_MC(nv, edges):
    adj = [dict() for _ in range(nv)]
    for (i, j), c in edges.items():
        adj[i][j] = c; adj[j][i] = c
    cherries = {}
    for z in range(nv):
        nb = list(adj[z].items())
        for a in range(len(nb)):
            for b in range(a+1, len(nb)):
                if nb[a][1] == nb[b][1]:
                    key = (min(nb[a][0], nb[b][0]), max(nb[a][0], nb[b][0]))
                    cherries[key] = cherries.get(key, 0) + 1
    worst = max(cherries.values()) if cherries else 0
    mindeg = min(len(a) for a in adj)
    return worst <= 1, mindeg

random.seed(12345)
ok = True
for q in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
    N, D = bose(q)
    l1, sz = check_lemma1(N, D)
    for m in (1, 2, 3):
        N, D, T, edges, nrich = design(q, m)
        mc, mindeg = check_MC(len(T), edges)
        E = len(edges)
        bound = len(T)*(q - m)/2
        good = l1 and sz == q and mc and mindeg >= q - m and E >= bound
        ok &= good
        print(f"q={q} m={m} |T|={len(T)} |D|={sz} L1={l1} rich={nrich} MC={mc} mindeg={mindeg} (>= q-m={q-m}) E={E} bound={bound:.0f} {'OK' if good else 'FAIL'}")
print("Lemma 1/2 checks all OK:", ok)

# Lemma 3: integer realisation with two bands (m=3 and m=2), plus ordinary primes
def realise(colour_mode="design"):
    random.seed(7)
    primes = list(primerange(5, 20000))
    random.shuffle(primes)
    bands = [(23, 3), (13, 2), (11, 1)]
    A = set()
    used = set()
    pos = 0
    for q, m in bands:
        N, D, T, edges, _ = design(q, m)
        Bb = primes[pos:pos+len(T)]; pos += len(T)
        used |= set(Bb)
        K = [1, 2, 3][:m]
        perm = K[:]; random.shuffle(perm)
        for (i, j), c in edges.items():
            if colour_mode == "random":
                k = random.choice(K)
            else:
                k = perm[c]
            A.add(k * Bb[i] * Bb[j])
    others = [p for p in primerange(2, 3000) if p not in used]
    A |= set(others)
    A = sorted(A)
    seen = {}
    coll = 0
    for i in range(len(A)):
        a = A[i]
        for j in range(i+1, len(A)):
            pr = a * A[j]
            if pr in seen:
                coll += 1
            else:
                seen[pr] = (a, A[j])
    return len(A), coll
print("Lemma 3 instance (design colours): |A|, collisions =", realise("design"))
print("negative control (random colours): |A|, collisions =", realise("random"))
