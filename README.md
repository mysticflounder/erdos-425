# Erdős Problem #425: a lower bound for F(n) with multiplied semiprimes

Let F(n) be the largest size of a set A ⊆ {1, …, n} whose products ab (a < b in A)
are pairwise distinct.

**This repository proves liminf (F(n) − π(n)) (log n)^{3/2} n^{-3/4} ≥ 3.8804, in
Lean 4 with no hypotheses. This is not the best claimed lower bound:** J. C. Osorio
Oviedo announced 4.45816279 on 28 December 2026. Whether the limit exists is open.

Paper: [`paper/erdos-425.pdf`](paper/erdos-425.pdf)
(source [`paper/erdos-425.tex`](paper/erdos-425.tex)).

## The problem

https://www.erdosproblems.com/425

(i) Is there a constant `c` such that

```text
F(n) = π(n) + (c + o(1)) n^{3/4} (log n)^{-3/2} ?
```

(ii) If all products `a_1 ⋯ a_r` with `a_1 < ⋯ < a_r` in `A ⊆ {1,...,n}` are
distinct, is `|A| ≤ π(n) + O(n^{(r+1)/(2r)})`?

**Both questions stay open.** This repository concerns the lower bound in (i) only.

## Prior and concurrent work

Erdős proved (Publ. Ramanujan Inst. 1, 1968/69) that F(n) − π(n) has order
n^{3/4}(log n)^{-3/2}. Explicit lower constants, that is, lower bounds for
liminf (F(n) − π(n)) (log n)^{3/2} n^{-3/4}:

| Constant | Source | Date |
|---|---|---|
| 1/36 | P. Erdős, Mitt. Forsch.-Inst. Math. Mech. Univ. Tomsk 2 | 1938 |
| 2^{11/4}/3^{3/4} ≈ 2.951 | Woett, [Lean file](https://github.com/Woett/Lean-files/blob/HEAD/ErdosProblem425Lower.lean) (assumes the prime number theorem) | April 2026 |
| 2^{3/4} ≈ 1.681 (sketch) | vilc, [forum thread](https://www.erdosproblems.com/forum/thread/425) | May 2026 |
| 3.499 | K. Kitamura, [repository](https://github.com/KitaKen1/erdos-425-lower-bound-3499-attempt), Lean 4, with the prime number theorem as a hypothesis | 6 June 2026 |
| 3.8804 | this repository (then private) | 25 December 2026 |
| 4.45816279 (claimed) | J. C. Osorio Oviedo, [repository](https://github.com/osvo/erdos-425-factor-partitions), `bands/`, commit `95f7489` | 28 December 2026 |

**Osorio Oviedo's note** has a certificate in rational arithmetic and no Lean proof.
It uses integers m·p·p′, lets the largest multiplier vary with the size of the prime,
and forbids only four-cycles with equal products of opposite multipliers, which is a
weaker condition than ours. With the largest multiplier constant and equal to m_b on
W_b, its construction theorem gives the formula of our Theorem 2, so it contains that
theorem (conditional on his theorem). Our proof is dated 25 December and our Lean proof
26 December, and both were obtained independently of the note; they were not public
on 28 December, and we make no claim of priority. We read the proof of his construction
theorem once and found no gap. That is not an audit, and we did not run his
certificate program.

**Upper bounds** (none checked by us): below 13.1, Woett, May 2026 (Lean, with some
analytic estimates taken as axioms); below 9.48,
[theslyprofessor/erdos539-425-lean4](https://github.com/theslyprofessor/erdos539-425-lean4),
December 2026; below 8.78, Osorio Oviedo, `core/`, commit `296776f`, 28 December 2026,
with a reduction of F(n) − π(n) to a labelled-graph problem.

**Finite values** (they do not bear on the constant):
[alextorres94/erdos-425](https://github.com/alextorres94/erdos-425) (certified exact
F(N), N ≤ 110) and
[davidbp87-droid/erdos-425-lower-bounds-n159](https://github.com/davidbp87-droid/erdos-425-lower-bounds-n159)
(lower bounds for some N ≤ 159).

**Taken from earlier work.** Replacing primes near √n by semiprimes pq along the
edges of C₄-free graphs goes back to Erdős. Splitting those primes into ranges, each
range below √n paired with a range above it, is the layered form formalised by Woett.
The bands as used here are Kitamura's: one graph on the union of a lower and an upper
window, and an averaging embedding that makes every pair under the hyperbola usable.
With one colour, and one window below position 1 and one above it, our band formula is
his band coefficient. The relative difference set of Lemma 1 is due to R. C. Bose
(J. Indian Math. Soc. 6, 1942). The quotient of such a set by a subgroup, as a graph
without colours, is the construction of M. Tait and C. Timmons
([arXiv:1801.09219](https://arxiv.org/abs/1801.09219), Section 4), who describe it as
similar to, and not in all cases known to be isomorphic to, the construction of
Z. Füredi (J. Combin. Theory Ser. A 75, 1996; we have not read it).

## What is proved here

**Theorem 1** (PROVEN). Let C\* = 3.88046878895653… be the number defined by the table
of twelve bands. For every c < C\* and all sufficiently large n,

```text
F(n) ≥ π(n) + c · n^{3/4} (log n)^{-3/2}.
```

In particular, liminf (F(n) − π(n)) (log n)^{3/2} n^{-3/4} ≥ 3.8804.

**Theorem 2** (PROVEN), the general band principle: a lower bound for every finite
family of disjoint bands of primes with 1, 2 or 3 colours each.

The parts of the construction for which we found no source dated before
28 December 2026 (the graphs under the designs are the earlier ones named above):

- elements k·p·q with k ∈ {1, 2, 3}. Colour the edge {p, q} by k; all products stay
  distinct if each pair of vertices is the endpoint pair of at most one monochromatic
  path of length two (Lemma 3);
- coloured designs with this property, built from Bose's set, with about √m times as
  many edges as in the case of one colour (Lemma 2);
- the band formula for m colours, twelve bands, and the constant C\*.

The twelve bands come from a local numerical optimisation; they are not claimed to be
optimal. The optimiser command below ends at about 3.880510, slightly above C\*
(EMPIRICALLY VERIFIED, double precision); the theorems use the table as printed.

Numerical comparisons (EMPIRICALLY VERIFIED, by `certificate.py`, `kk_check.py`,
`kk_colors.py`): the same windows with one colour give 3.3099; Kitamura's twelve
windows give 3.4985 with one colour and 3.6767 with two. His 3.4990177 is those twelve
values (3.4984765) plus a layered tail (0.0005413) that Theorem 2 does not include.

## Lean formalization

Lean v4.37.0, Mathlib v4.37.0. No external hypotheses: the prime number theorem comes
from Mathlib. The main statements are in [`Erdos425.lean`](Erdos425.lean):

| Lean theorem | Content |
|---|---|
| `Erdos425.erdos_425` | 3.88046878895653 < C\* < 3.88046878895654, and Theorem 1 |
| `Erdos425.erdos_425_liminf` | the liminf bound 3.8804, taken in the extended reals |
| `Erdos425.band_principle` | Theorem 2, for finite unions of half-open intervals (x, y] with x > 0 |

Theorem 2 for other types of interval follows because the measures do not depend on
the endpoints; that step is in the paper, not in Lean. The comparisons above, the
50-digit value of C\* and the statements about other work are not formalised.

- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`.
- The project library has no `sorry`, no added axiom and no `native_decide`. The
  `sorry` proofs in `comparator/Headline/Challenge.lean` are intended: that file only
  states the theorems.
- **Files** in `Erdos425/`: `Bose` (Lemma 1), `Design` (Lemma 2), `Realisation`
  (Lemma 3), `Averaging` (Lemma 4), `Counts` (Lemma 5), `Band` (Theorem 2), `Area` and
  `Table` (the digits of C\*, by exact rational arithmetic).

## Build and check

With [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get                 # Mathlib build cache
lake build                         # the project library
comparator/check-conformance.sh    # build the gate and print the axioms
```

To check the results without reading the project, read
[`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean), which
imports Mathlib only and writes out every definition, and run
[leanprover/comparator](https://github.com/leanprover/comparator) as described in
[`comparator/README.md`](comparator/README.md). The GitHub workflow
[`comparator.yml`](.github/workflows/comparator.yml) does both.

The paper builds with `latexmk -pdf erdos-425.tex` in `paper/`.

## Supporting programs

They are not used in the Lean proof. Run them with [`uv`](https://docs.astral.sh/uv/)
from the repository root, `uv run <file>`:

- `certificate.py`: C\* to 50 digits from the closed form.
- `check_design.py`, `full_instance.py`: brute-force checks of the designs and of
  finite sets A.
- `kk_check.py`, `kk_colors.py`, with `kitamura_12band_windows.csv`: our formula on
  Kitamura's twelve windows. The window file is taken from his repository and is under
  the Apache License 2.0. To print his values next to ours, pass his file
  `records/425_v23_interval_certificate_clean.csv` to `kk_check.py`.
- `bands_param.py` (the band formula), `cascade_opt.py` (the optimiser) and
  `cascade_mbest.json` (its output). The optimiser takes a JSON argument:

  ```bash
  uv run cascade_opt.py '{"init": "kitamura_12band_windows.csv", "out": "out.json", "ms": 2, "mchoices": [1,2,3,4,5,6], "rounds": 6}'
  ```

- `ref1/`: the AI referee's own programs.

## How this was produced and checked

- AI agents (Anthropic Claude models, among them claude-opus-5-6) wrote the proofs, the
  programs, the Lean code and the paper in December 2026.
- The Lean statements are checked by the Lean kernel, and by the comparator, which
  replays the proof in the independent kernel `nanoda` as well.
- One AI referee checked the informal proof [`proof.md`](proof.md) line by line and
  confirmed it: [`referee/0425-proof1.json`](referee/0425-proof1.json). File paths in
  the report were made relative to this repository; its text is otherwise unchanged.
  It predates the Lean proof and the wider search for earlier work.
- No human has peer-reviewed this work.

The search for earlier work was last run on 29 December 2026. It covered the problem
page and its forum thread, GitHub, arXiv, Zenodo, HAL, several preprint servers and
problem trackers, zbMATH, OpenAlex and a local library of papers. The best lower
constant it found is 4.45816279; before 28 December it was 3.499, apart from our own.
It did not reach Füredi's paper, MathSciNet, or a working search of viXra and rxiv,
and a search cannot rule out work we did not find. If you know of earlier work, please
open an issue.

## How to cite

DOI (all versions): [10.5281/zenodo.25785933](https://doi.org/10.5281/zenodo.25785933).

See [`CITATION.cff`](CITATION.cff):

> Adam McKenna, *Distinct pair products and multiplied semiprimes: a lower bound for
> Erdős Problem 425*, version 1.0.0, December 30, 2026.
> https://github.com/mysticflounder/erdos-425, doi:10.5281/zenodo.25785933

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, including the paper; MIT for
code, including the Lean code. `kitamura_12band_windows.csv` is third-party data under
the [Apache License 2.0](LICENSE-APACHE-2.0).
