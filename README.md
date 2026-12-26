# Erdős Problem #425: F(n) ≥ π(n) + 3.8804 · n^{3/4}(log n)^{-3/2} for all large n, with multiplied semiprimes

Let F(n) be the largest size of a set A ⊆ {1, …, n} whose products ab (a < b in A)
are pairwise distinct. We raise the lower bound for the second-order term of F(n)
from the constant 3.499 to 3.8804. The gain comes from elements k·p·q with a small
multiplier k ∈ {1, 2, 3}, placed by edge-coloured designs. The result is proved in
Lean 4 with no hypotheses.

Problem page: https://www.erdosproblems.com/425

## The problem

Let `F(n)` be the maximum size of a set `A ⊆ {1,...,n}` such that the products `ab`
with `a < b` in `A` are pairwise distinct.

(i) Is there a constant `c` such that

```text
F(n) = π(n) + (c + o(1)) n^{3/4} (log n)^{-3/2} ?
```

(ii) If all products `a_1 ⋯ a_r` with `a_1 < ⋯ < a_r` in `A ⊆ {1,...,n}` are
distinct, is `|A| ≤ π(n) + O(n^{(r+1)/(2r)})`?

**Both questions stay open.** This repository improves the lower bound in (i). It
does not show that `c` exists, and it says nothing about (ii).

## Result

**Theorem 1.** Let C\* = 3.88046878895653… be the number defined by the table of
twelve bands in Section 6 of [`proof.md`](proof.md). For every c < C\* and all
sufficiently large n,

```text
F(n) ≥ π(n) + c · n^{3/4} (log n)^{-3/2}.
```

In particular, liminf (F(n) − π(n)) (log n)^{3/2} n^{-3/4} ≥ 3.8804.

Theorem 1 is a case of a general band principle (Theorem 2 of `proof.md`), which
gives a lower bound for every finite family of disjoint bands of primes with 1, 2 or
3 colours each. We make no claim that the twelve bands are optimal.

## What is new and earlier work

Lower bounds for the constant, that is, for
liminf (F(n) − π(n)) (log n)^{3/2} n^{-3/4}:

| Constant | Source | Date |
|---|---|---|
| 1/36 | P. Erdős, *On sequences of integers no one of which divides the product of two others and on some related problems*, Tomsk | 1938 |
| 2^{3/4} ≈ 1.681 (sketch) | vilc, [forum thread](https://www.erdosproblems.com/forum/thread/425) | May 2026 |
| 2^{11/4}/3^{3/4} ≈ 2.951 | Woett, [Lean file](https://github.com/Woett/Lean-files/blob/HEAD/ErdosProblem425Lower.lean) | April 2026 |
| 3.499 | K. Kitamura, [repository](https://github.com/KitaKen1/erdos-425-lower-bound-3499-attempt), Lean 4, with the prime number theorem as a hypothesis | 6 June 2026 |
| **3.8804** | this repository | December 2026 |

Erdős (*On some applications of graph theory to number theoretic problems*, Publ.
Ramanujan Inst. 1, 1968/69) proved
π(n) + c₁ n^{3/4}(log n)^{-3/2} ≤ F(n) ≤ π(n) + c₂ n^{3/4}(log n)^{-3/2} with
unspecified positive constants, so the order of the second term was known.

For the upper bound, Woett announced a constant below 13.1 on 17 May 2026 (Lean, with
some analytic estimates taken as axioms), and the repository
[theslyprofessor/erdos539-425-lean4](https://github.com/theslyprofessor/erdos539-425-lean4)
(13 December 2026) announces a constant below 9.48. We have not checked either one.

**Taken from earlier work.** Replacing primes near √n by semiprimes pq along the
edges of C₄-free graphs goes back to Erdős. The bands (a lower window paired with an
upper window) and the averaging embedding are Kitamura's. With one colour in every
band, our formula is his band coefficient. The relative difference set of Lemma 1 is
due to R. C. Bose (*An affine analogue of Singer's theorem*, J. Indian Math. Soc. 6,
1942).

**Ours.**

- The use of elements k·p·q with k ∈ {1, 2, 3}, and the lemma that says when they
  keep all products distinct: colour the edge {p, q} by k; it is enough that each pair
  of vertices is the endpoint pair of at most one monochromatic path of length two
  (Lemma 3).
- Coloured designs with this property, built from Bose's set, with about √m times as
  many edges as in the case of one colour (Lemma 2).
- The band formula for m colours (Theorem 2), the twelve bands, and the constant C\*.
- The Lean proof, which has no hypotheses. The prime number theorem comes from
  Mathlib.

The search for earlier work (last run on 26 December 2026) covered the problem page
and its forum thread, GitHub, arXiv, Zenodo and the papers of Erdős and of Pach on
this problem. Its best earlier lower constant was 3.499. Some sources were read only
as a README, an abstract or a theorem statement, and a search cannot rule out work we
did not find. If you know of earlier work, please open an issue.

## Lean formalization

Lean v4.37.0, Mathlib v4.37.0. The main theorems are in
[`Erdos425.lean`](Erdos425.lean):

```lean
theorem Erdos425.erdos_425 :
    ((3.88046878895653 : ℝ) < Cstar ∧ Cstar < 3.88046878895654) ∧
    ∀ c : ℝ, c < Cstar → ∀ᶠ n : ℕ in atTop,
      (F n : ℝ) ≥ (Nat.primeCounting n : ℝ) +
        c * (n : ℝ) ^ (3 / 4 : ℝ) * Real.log n ^ (-(3 / 2) : ℝ)

theorem Erdos425.erdos_425_liminf :
    ((3.8804 : ℝ) : EReal) ≤ liminf (fun n : ℕ =>
      ((((F n : ℝ) - Nat.primeCounting n) * Real.log n ^ (3 / 2 : ℝ) *
        (n : ℝ) ^ (-(3 / 4) : ℝ) : ℝ) : EReal)) atTop
```

- **External hypotheses:** none.
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry` and no
  `native_decide` in the project library. The two `sorry` proofs in
  `comparator/Headline/Challenge.lean` are intended: that file only states the
  theorems.
- **Files:** `Bose` (Lemma 1), `Design` (Lemma 2), `Realisation` (Lemma 3),
  `Averaging` (Lemma 4), `Counts` (Lemma 5), `Band` (Theorem 2), `Area` and `Table`
  (the digits of C\*, by exact rational arithmetic), all in `Erdos425/`.

Build:

```bash
lake exe cache get    # Mathlib build cache
lake build            # the project library
```

Check the statement and the proof without reading the project: read
[`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean), which
imports Mathlib only and writes out every definition, then run

```bash
comparator/check-conformance.sh    # build and axiom audit
```

and the [leanprover/comparator](https://github.com/leanprover/comparator) as described
in [`comparator/README.md`](comparator/README.md).

## Supporting programs

They are not used in the proof. Run them with `uv run <file>` from the repository
root. The two optimiser files also need a JSON argument, for example

```bash
uv run cascade_opt.py '{"init": "kitamura_12band_windows.csv", "out": "out.json", "ms": 2, "mchoices": [1,2,3,4,5,6], "rounds": 6}'
```

- `certificate.py`: C\* to 50 digits from the closed form.
- `check_design.py`, `full_instance.py`: brute-force checks of the designs and of
  finite sets A.
- `bands_param.py`, `cascade_opt.py`, `cascade_mbest.json`: the band formula, the
  optimiser and its output.
- `kk_check.py`, `kk_colors.py`, `kitamura_12band_windows.csv`: our formula on
  Kitamura's twelve windows. To print his values next to ours, pass his file
  `records/425_v23_interval_certificate_clean.csv` to `kk_check.py`.
- `ref1/`: the AI referee's own programs.

## How this was produced and checked

- AI agents (Anthropic Claude models, among them claude-opus-5-6) wrote the proof, the
  programs and the Lean code in a sweep of the Erdős problems in December 2026.
- One AI referee checked the proof line by line and confirmed it:
  [`referee/0425-proof1.json`](referee/0425-proof1.json). The report is unedited; its
  paths `work/0425/…` refer to the root of this repository. It predates the Lean proof
  and the wider search for earlier work.
- No human has peer-reviewed this work. The Lean proof is checked by the Lean kernel,
  and by the comparator as described above.

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code, including the
Lean code.
