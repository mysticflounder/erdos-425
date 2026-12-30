# Erdős #425(i): a lower bound with multiplied semiprimes

Status label: **PROVEN (1 AI referee report, confirmed: `referee/0425-proof1.json`)**, 2026-12-25.
Both statements of Theorem 1 are also proved in Lean, with no hypotheses
(`Erdos425.lean`, 2026-12-26).
The problem itself (existence of the constant c) stays open; this is a lower
bound for the liminf. It is not the best claimed one: see below.

This file is the working proof that the referee checked and that the Lean code
follows. The paper [`paper/erdos-425.pdf`](paper/erdos-425.pdf) gives the same
results with references. Edits after 2026-12-25 add dates and attribution and
correct Remarks 1 and 2 and the description of `check_design.py`; the theorem and
lemma statements and their proofs are those of that date.

## Statement

Let F(n) be the largest size of a set A ⊆ {1,…,n} such that the products ab
with a < b, a, b ∈ A, are pairwise distinct. Write X_n = √n / log n, so that
X_n^{3/2} = n^{3/4}(log n)^{-3/2}.

**Theorem 1.** Let C* = 3.88046878895653… be the number defined by the band
table of Section 6 (formula (6.1)). For every c < C*, for all sufficiently
large n,

  F(n) ≥ π(n) + c · n^{3/4} (log n)^{-3/2}.

In particular liminf_{n→∞} (F(n) − π(n)) (log n)^{3/2} n^{-3/4} ≥ 3.8804.

On 2026-12-25 the best published lower constant found was 3.499 (K. Kitamura,
erdosproblems.com forum thread 425, 6 June 2026, with a Lean proof that assumes
the prime number theorem). That construction uses only primes and semiprimes pq.
On 2026-12-28, J. C. Osorio Oviedo announced the constant 4.45816279
(github.com/osvo/erdos-425-factor-partitions, `bands/`, commit 95f7489; a
rational certificate, no Lean proof), which is larger than C*. His construction
also uses elements m·p·p'; it lets the largest multiplier vary with the prime and
forbids only four-cycles with equal products of opposite multipliers. With that
largest multiplier constant and equal to m_b on W_b, his construction theorem
gives formula (∗) of Theorem 2 (conditional on his theorem). The added
ingredient here, relative to Kitamura's construction, is a set of elements
k·p·q with a small multiplier k ∈ {1, 2, 3}. For these elements the collision condition is weaker than
C₄-freeness (Lemma 3). Theorem 1 uses only the prime number theorem (PNT) and
elementary finite-field facts.

**Theorem 2 (general band principle).** Let W_1, …, W_r ⊂ (0, ∞) be pairwise
disjoint sets. Each W_b is a finite union of bounded intervals with left
endpoints > 0. Let m_b ∈ {1, 2, 3}, let K_1 = {1}, K_2 = {1,2}, K_3 = {1,2,3},
let M_b = |W_b| (Lebesgue measure), and let

  A_k(W) = λ²{(s,t) ∈ W × W : k s t ≤ 1}   (λ² = planar Lebesgue measure).

Then, as n → ∞,

  F(n) ≥ π(n) + (Σ_b G_b − o(1)) X_n^{3/2},
  G_b = √2 · Σ_{k ∈ K_{m_b}} A_k(W_b) / √(m_b M_b).        (∗)

Theorem 1 is Theorem 2 applied to the twelve sets W_b of Section 6.
With m_b = 1, and W_b made of one window below position 1 (length P) and one
above it (length D), the term G_b of (∗) is Kitamura's band coefficient
G = √2 (P² + 2J)/√(P+D). The script `kk_check.py` evaluates (∗) on his 12
windows and compares the result with his published band values.

## 1. Notation and conventions

Positions: a prime p has position s = p/√n. For a set W of positions,
B(W) = {p prime : p/√n ∈ W}.

The multiplier sets K_m (m ≤ 3) consist of 1 and primes. They therefore have
the following property.

**(MS)** If k_1, k_2, k_3, k_4 ∈ K_m and k_1 k_2 = k_3 k_4, then
{k_1, k_2} = {k_3, k_4} as multisets.

*Proof.* Every element is 1 or a prime, so a product of two elements
determines the multiset of its two factors by unique factorization (a product
equal to 1 forces 1·1, a prime ℓ forces {1, ℓ}, and ℓℓ' forces {ℓ, ℓ'}). ∎

A *coloured graph* (Γ, χ) is a simple graph Γ together with a map χ from its
edge set to a set of colours. A *monochromatic cherry* with endpoints {x, y}
(x ≠ y) and centre z ∉ {x, y} is a pair of edges {x,z}, {y,z} with
χ({x,z}) = χ({y,z}).

**(MC)** (Γ, χ) has property MC if, for every pair of distinct vertices x, y,
there is at most one monochromatic cherry with endpoints {x, y}.

## 2. Bose's relative difference set

Let q be an odd prime, G = Z/(q² − 1)Z, α a generator of the cyclic group
F_{q²}^*, so α ∉ F_q, and let x² + f_1 x + f_0 be the minimal polynomial of α
over F_q. Let H = (q+1)G, the subgroup of order q − 1, which corresponds to
F_q^* under i ↦ α^i. Put

  D = { i ∈ G : α^i ∈ α + F_q }.

**Lemma 1 (Bose 1942).** |D| = q, and for every g ∈ G ∖ {0} there is at most
one ordered pair (d, d') ∈ D² with d − d' = g.

*Proof.* For s ∈ F_q we have α + s ≠ 0 because α ∉ F_q. So α + s = α^i for exactly one
i ∈ G, and |D| = q. Suppose that d − d' = g with α^d = α + s, α^{d'} = α + t.
Then α + s = α^g (α + t). Write α^g = ρ_0 + ρ_1 α with ρ_0, ρ_1 ∈ F_q. Using
α² = −f_1 α − f_0 and comparing coefficients in the basis {1, α}:

  s = ρ_0 t − ρ_1 f_0,   1 = ρ_0 + ρ_1 t − ρ_1 f_1.

If ρ_1 ≠ 0 the second equation determines t, then the first determines s,
and (s, t) determines (d, d'). If ρ_1 = 0 the second equation gives ρ_0 = 1,
so α^g = 1 and g = 0, which is excluded. ∎

## 3. Coloured designs

The quotient of a Bose–Chowla Sidon set by a subgroup, without colours, is the
construction of M. Tait and C. Timmons (arXiv:1801.09219, Section 4), which for a
subgroup of order t | q − 1 gives graphs without K_{2,t+1}. They describe these
graphs as similar to, and not in all cases known to be isomorphic to, those of
Z. Füredi (*J. Combin. Theory Ser. A* 75 (1996) 141–144,
doi:10.1006/jcta.1996.0067; not read by me). Lemma 2 adds the colour of an edge, the property MC
and the deletion needed for m | q² − 1.

**Lemma 2.** Let q ≥ 5 be a prime and m ∈ {1, 2, 3}, so that m | q² − 1. Let
V = ((q² − 1)/m)·G, the subgroup of G of order m, and let T ⊂ G be a set of
coset representatives of V, |T| = (q² − 1)/m. There is a coloured graph
(Γ, χ) on T with colour set V that has property MC and satisfies

  |E(Γ)| ≥ |T| (q − 2m + 1)/2.

*Proof.* Call a coset C of V *rich* if |D ∩ C| ≥ 2. For distinct x, z ∈ T,
join x and z if the coset x + z + V is not rich and contains an element of D.
In that case it contains exactly one, x + z + c, and we set χ({x,z}) = c. The
definition is symmetric in x and z, so Γ is a simple graph.

*Property MC.* Let x ≠ y in T, and let z ∈ T ∖ {x, y} be the centre of a
monochromatic cherry of colour c with endpoints {x, y}. Then x + z + c ∈ D and
y + z + c ∈ D, so w = z + c lies in (D − x) ∩ (D − y). Since T is a transversal of V,
the map T × V → G, (z, c) ↦ z + c, is a bijection, so distinct cherries give
distinct w. By Lemma 1 with g = x − y ≠ 0, |(D − x) ∩ (D − y)| ≤ 1.
So there is at most one such cherry.

*Edge count.* Fix x ∈ T. The q elements w ∈ D − x correspond bijectively to
the pairs (z, c) ∈ T × V with x + z + c ∈ D. Such a pair gives an edge {x, z}
of colour c unless (a) z = x, or (b) the coset x + z + V (which contains
x + w) is rich. By Lemma 1, the number of ordered pairs (d, d') of distinct
elements of D in a common coset of V is at most |V ∖ {0}| = m − 1. Hence
R := Σ_{C rich} |D ∩ C| ≤ Σ_C |D∩C|(|D∩C| − 1) ≤ m − 1. Case (b) removes at most R values of
w. Case (a) removes the w ∈ (D − x) ∩ (x + V), that is the elements of D in the coset 2x + V. If that
coset is not rich there is at most one, and if it is rich they were already
counted in (b). So deg_Γ(x) ≥ q − 1 − R ≥ q − m, and

  |E(Γ)| ≥ |T|(q − m)/2 ≥ |T|(q − 2m + 1)/2. ∎

(The brute-force check in `check_design.py` confirms MC and the integer
realisation of Lemma 3 for (q, m) = (5, 2), (7, 2), (7, 3), (11, 2), (11, 3),
(13, 2). It also checks the Singer variant for q ∈ {7, 13} with m ∈ {1, 3}. This
check is not used in the proof.)

## 4. The integer realisation

**Lemma 3.** Let n ≥ 1. Let B_1, …, B_r be pairwise disjoint sets of primes,
all > 3. For each b, let (Γ_b, χ_b) be a coloured graph on B_b with property
MC and colour set V_b, and let π_b : V_b → K_{m_b} be injective. Let E_b^* be
a set of edges e = {p, p'} of Γ_b with k_e p p' ≤ n, where
k_e = π_b(χ_b(e)). Put

  A = { primes ≤ n } ∖ (B_1 ∪ … ∪ B_r)  ∪  { k_e p p' : e = {p,p'} ∈ ∪_b E_b^* }.

Then A ⊆ {1, …, n}, the displayed elements are pairwise distinct, so
|A| = π(n) − Σ_b |B_b ∩ [1,n]| + Σ_b |E_b^*|, and all products ab with a < b in A are
distinct.

*Proof.* Call an element of the second kind an *edge element*. Its *vertex
part* is pp'. Since all multipliers are products of primes ≤ 3 and all band
primes are > 3, unique factorization recovers from k_e p p' the pair {p, p'}
and the multiplier k_e. So distinct edges give distinct edge elements, and an
edge element is never prime. For an element a ∈ A let v(a) be the multiset
of prime factors of a that lie in ∪_b B_b. This multiset is empty if a is a
prime of A, because band primes were removed. If a is an edge element, v(a)
is its two endpoints.

Suppose ab = cd with a ≠ b, c ≠ d, {a,b} ≠ {c,d}, all in A. Then
v(a) + v(b) = v(c) + v(d) as multisets, so {a, b} and {c, d} contain the same
number j ∈ {0, 1, 2} of edge elements.

- j = 0: a, b, c, d are primes and ab = cd forces {a,b} = {c,d}.
- j = 1: say a = k_e e, c = k_f f are edge elements (e, f edges, written
  also for the product of their endpoints) and b, d are primes of A. Then the
  vertex parts agree, so e = f. An edge has a single colour, so k_e = k_f and
  a = c. Then b = d, a contradiction.
- j = 2: a = k_1 e_1, b = k_2 e_2, c = k_3 e_3, d = k_4 e_4. Here e_1 ≠ e_2
  because a ≠ b and each edge has one colour, and likewise e_3 ≠ e_4. The
  multisets of endpoints agree, and k_1 k_2 = k_3 k_4 (the parts coprime to
  the band primes). If {e_1, e_2} = {e_3, e_4} then the multipliers match
  edge by edge and {a,b} = {c,d}, a contradiction. Otherwise, if e_1 and e_2
  share a vertex v, the endpoint multiset is {v, v, x, y}. Its only splitting
  into two edges with no loop is {v,x}, {v,y}, which gives {e_3, e_4} = {e_1, e_2}.
  So e_1 = {p, q}, e_2 = {r, s} with p, q, r, s distinct, and {e_3, e_4} is
  one of the other two perfect matchings of {p,q,r,s}. By symmetry take
  e_3 = {p, r}, e_4 = {q, s}. All four edges have both endpoints in one band
  B_b (edges join vertices of the same band, and the four edges connect
  p, q, r, s). By (MS), (k_1, k_2) = (k_3, k_4) or (k_1, k_2) = (k_4, k_3).
  Since π_b is injective, equal multipliers inside the band mean equal colours.
  If k_1 = k_3 and k_2 = k_4: the edges {p,q}, {p,r} form a monochromatic cherry
  with endpoints {q, r} and centre p. The edges {r,s}, {q,s} form one with the
  same endpoints and centre s ≠ p. This contradicts MC. If k_1 = k_4 and
  k_2 = k_3: {p,q}, {q,s} give a monochromatic cherry with endpoints {p, s} and
  centre q, and {r,s}, {p,r} give one with endpoints {p, s} and centre r ≠ q.
  This also contradicts MC. The matching e_3 = {p,s}, e_4 = {q,r} is the same
  case with r and s exchanged. ∎

Note that the small primes 2 and 3 stay in A, even though they are also
multipliers. Case j = 1 covers them: an identity like 2·(3pq) = 3·(2pq) would
need the edge {p,q} to carry two colours.

## 5. Transfer to the hyperbola, and counting

**Lemma 4 (averaging).** Let (Γ, χ) be a coloured graph on a finite set T
with colour set V, |V| = m. Let B be a finite set with |B| ≥ |T|, and for each
k ∈ K_m let Π_k be a set of 2-subsets of B. Then there exist an injection
σ : T → B and a bijection π : V → K_m such that the number of edges
e = {x,z} of Γ with {σx, σz} ∈ Π_{π(χ(e))} is at least

  (|E(Γ)| / m) · Σ_{k ∈ K_m} |Π_k| / binom(|B|, 2).

*Proof.* Choose σ uniformly among injections and π uniformly among
bijections, independently. For a fixed edge e, {σx, σz} is a uniformly
distributed 2-subset of B, and π(χ(e)) is uniform on K_m and independent of
it. So P({σx,σz} ∈ Π_{π(χ(e))}) = (1/m) Σ_k |Π_k| / binom(|B|,2). Sum over
edges, and pick a pair (σ, π) at least as good as the expectation. ∎

**Lemma 5 (PNT counts).** Fix 0 < a < b, 0 < c < d and k ≥ 1. As n → ∞:

1. |B((a,b])| = (2(b − a) + o(1)) X_n;
2. #{(p, p') : p ∈ B((a,b]), p' ∈ B((c,d]), k p p' ≤ n}
   = (4 λ²{(s,t) ∈ (a,b] × (c,d] : k s t ≤ 1} + o(1)) X_n²;
3. for every fixed ε > 0 and all large y, there is a prime in [(1−ε)y, y].

*Proof.* (1) and (3) follow from PNT, π(x) = (1 + o(1)) x / log x, and from
log(β√n) = (1/2 + o(1)) log n for fixed β. For (2), split (a,b] into L
intervals I_j = (s_{j−1}, s_j] of equal length. For p ∈ B(I_j) the admissible
p' lie in B((c, min(d, 1/(k s)))] with s = p/√n ∈ I_j. Their number is
between |B((c, min(d, 1/(k s_j))])| and |B((c, min(d, 1/(k s_{j−1}))])|, where
an empty interval counts as zero. By (1), applied to the finitely many fixed
intervals involved, the count lies between 4X_n² times the lower and upper
Riemann sums of f(s) = (min(d, 1/(ks)) − c)_+ over this partition, up to an
additive o_L(X_n²) for each fixed L. Since f is monotone on (a,b], the two
sums differ by at most (b − a) f(a)/L. Let L → ∞ slowly. ∎

**Proof of Theorem 2.** Fix ε ∈ (0, 1). Write W_b as a finite union of
intervals and let B_b = B(W_b) ∩ (3, n]. For large n the sets B_b are pairwise
disjoint, consist of primes > 3, and by Lemma 5(1) satisfy
|B_b| = (2M_b + o(1)) X_n. By Lemma 5(3) choose a prime q_b with
(q_b² − 1)/m_b ∈ [(1 − ε)|B_b|, |B_b|]. Take (Γ_b, χ_b) from Lemma 2 on
T_b, with |T_b| ≥ (1 − ε)|B_b| and q_b ≥ √(m_b |T_b|). For k ∈ K_{m_b} let
Π_{b,k} be the set of 2-subsets {p,p'} ⊂ B_b with k p p' ≤ n. By Lemma 5(2),
applied to each pair of intervals of W_b and with the O(X_n) diagonal
removed, |Π_{b,k}| = (2A_k(W_b) + o(1)) X_n². Lemma 4 gives σ_b, π_b. Transport
(Γ_b, χ_b) along σ_b to B_b, and let E_b^* be the edges e = {p,p'} with
{p,p'} ∈ Π_{b, π_b(χ_b(e))}, so that k_e p p' ≤ n. Then

  |E_b^*| ≥ (|E(Γ_b)|/m_b) Σ_k |Π_{b,k}| / binom(|B_b|, 2)
        ≥ (1 − ε)^{3/2} (1 − o(1)) · (|B_b|^{3/2} √m_b / (2 m_b)) · Σ_k 2A_k(W_b) X_n² / (|B_b|²/2)
        = (1 − ε)^{3/2} (1 − o(1)) · √2 · Σ_k A_k(W_b) / √(m_b M_b) · X_n^{3/2},

using |E(Γ_b)| ≥ |T_b|(q_b − 5)/2 and |B_b| = (2M_b + o(1))X_n. Lemma 3 gives
a valid set A with |A| ≥ π(n) − Σ_b |B_b| + Σ_b |E_b^*|. The loss Σ_b |B_b|
is O(X_n) = o(X_n^{3/2}). Since ε is arbitrary, (∗) follows. ∎

## 6. The band table (Theorem 1)

Each band b = 0, …, 11 is W_b = L_b ∪ U_b, a lower window L_b and an upper
window U_b (positions in units of √n), with m_b colours:

| b | L_b | U_b | m_b | G_b |
|---|-----|-----|-----|-----|
| 0 | (2.0238e-10, 6.3589e-10] | (359149000, 2096944000] | 2 | 0.0000536405 |
| 1 | (6.3589e-10, 3.6464e-9] | (69456600, 359149000] | 3 | 0.0001658063 |
| 2 | (3.6464e-9, 1.2642e-8] | (12284190, 69456600] | 3 | 0.0002644568 |
| 3 | (1.2642e-8, 1.18206e-7] | (1457760, 12284190] | 3 | 0.0011426589 |
| 4 | (1.18206e-7, 9.38638e-7] | (198580, 1457760] | 3 | 0.0030782924 |
| 5 | (9.38638e-7, 6.57326e-6] | (28731.6, 198580] | 3 | 0.0078840500 |
| 6 | (6.57326e-6, 4.45544e-5] | (4252.46, 28731.6] | 3 | 0.0203290367 |
| 7 | (4.45544e-5, 3.01986e-4] | (631.114, 4252.46] | 3 | 0.0528848691 |
| 8 | (3.01986e-4, 2.02691e-3] | (94.1748, 631.114] | 3 | 0.1366090224 |
| 9 | (2.02691e-3, 1.35674e-2] | (14.1010, 94.1748] | 3 | 0.3530474760 |
| 10 | (1.35674e-2, 9.10822e-2] | (2.17060, 14.1010] | 3 | 0.9119698584 |
| 11 | (9.10822e-2, 1.18211] | (1.18211, 2.17060] | 3 | 2.3930396215 |

All 24 windows are pairwise disjoint. Band 11's lower window crosses position 1.
That is allowed: the measures A_k count only pairs with k s t ≤ 1. Then

  C* = Σ_b G_b = 3.880468788956537396…              (6.1)

Each A_k(W_b) is a finite sum of terms λ²{(s,t) ∈ [s_0,s_1]×[t_0,t_1] : kst ≤ 1}
= ∫_{s_0}^{s_1} (clip(1/(ks), t_0, t_1) − t_0) ds. These terms have a closed form
in logarithms, which `certificate.py` evaluates at 50 significant digits. It
also checks each term against adaptive quadrature (agreement to 10^{-25}) and
checks that the windows are disjoint. The evaluation is floating-point at 50
digits, not interval arithmetic. The margin C* − 3.88 = 4.7·10^{-4} is far
above any rounding error at that precision. **EMPIRICALLY VERIFIED** (numerical
evaluation of an explicit closed form). The Lean theorem `Erdos425.erdos_425`
proves 3.88046878895653 < C* < 3.88046878895654 by exact rational arithmetic.

For comparison, the same twelve windows with m_b = 1 give 3.3099
(`certificate.py` prints both). Kitamura's own windows give 3.4985 with
m_b = 1 and 3.6767 with m_b = 2 (`kk_colors.py`). His value 3.4990177 is the sum
of the same twelve band values, 3.4984765, and a term 0.0005413 from an
additional layered tail, which Theorem 2 does not include and for which
`kitamura_12band_windows.csv` holds no window. The windows above were
found by local optimisation (`cascade_opt.py`). I make no optimality claim.

## 7. Remarks

1. **Why multipliers help.** For semiprimes, a collision is any 4-cycle, so a pair
   of vertices may have at most one common neighbour. With colours, a 4-cycle
   collides only if the products of opposite multipliers agree, and with
   multipliers in {1, 2, 3} that forces two monochromatic cherries across one of
   its diagonals. So only monochromatic cherries are counted by MC. On a
   vertex set of size N the cherry count allows about √m N^{3/2}/2 edges
   instead of N^{3/2}/2. Lemma 2 attains this order. The price is that colour
   k needs k p p' ≤ n, which shrinks the usable region under the hyperbola.
   In the deep bands, where most admissible pairs lie well inside the
   hyperbola, three colours win.
2. **Consequence for the upper-bound side (HEURISTIC).** Any argument that
   determines the constant c must handle elements k·p·q with bounded k ≥ 2.
   With these elements the same windows give a larger constant than with primes
   and semiprimes alone, which suggests that the extremal problem is not a pure
   C₄-free problem on primes.
3. Larger colour sets {1,2,3,5,…} also satisfy (MS) and Lemma 2 extends to
   m | q − 1 (then V ⊆ H and no coset is rich, and the underlying graph is that
   of Tait–Timmons, Section 4, with t = m, up to the choice of T). The optimiser did not prefer
   m ≥ 4 in this ansatz (`cascade_opt.py` with choices 1–6; EMPIRICALLY VERIFIED).

## Files

- `check_design.py`: brute-force validation of Lemma 2 designs (Singer and
  Bose) and of Lemma 3 on actual primes, with a negative control.
- `full_instance.py`: end-to-end finite instances (n = 3·10⁴, 6·10⁴), full
  pairwise product check of A, and the observation |A| > π(n).
- `kk_check.py`, `kk_colors.py`: evaluate (∗) with one colour on Kitamura's 12
  bands; the same windows with more colours. `kk_check.py` prints his published
  values next to ours only if it is given his original file. Input `kitamura_12band_windows.csv` holds his
  windows (columns a, b, c, d of `records/425_v23_interval_certificate_clean.csv`
  in github.com/KitaKen1/erdos-425-lower-bound-3499-attempt). The same file
  is the `init` input of `cascade_opt.py`.
- `bands_param.py` (band formula), `cascade_opt.py` (optimiser),
  `cascade_mbest.json` (optimiser output), `certificate.py` (the value (6.1)).
