/-
Copyright (c) 2026 mysticflounder. Released under the MIT license as described in the file LICENSE.
-/
import Mathlib

/-!
# Erdős problem 425 (i), lower bound: comparator challenge module (Mathlib only)

This file imports Mathlib only and states the results with `sorry` proofs. Every
definition that the statements use is written out here, so a reader can see what is
claimed without reading the project. `Solution.lean` repeats the same definitions
and statements and proves them from the project.

`F n` is the largest size of a set `A ⊆ {1, …, n}` whose products `a * b`
(`a < b`, `a, b ∈ A`) are pairwise distinct. `Cstar` is an explicit finite sum,
given by a table of twelve bands. The theorems are lower bounds for `F n`; they do
not say that `(F n - π(n)) (log n)^(3/2) n^(-3/4)` has a limit.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Headline

/-- The products `a * b` with `a < b` and `a, b ∈ A` are pairwise distinct. -/
def DistinctProducts (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a < b → c < d → a * b = c * d → a = c ∧ b = d

open Classical in
/-- `F n` is the largest size of a set `A ⊆ {1, …, n}` such that the products `a * b` with
`a < b`, `a, b ∈ A`, are pairwise distinct. -/
noncomputable def F (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter DistinctProducts).sup Finset.card

/-- `A_k(W)`: the planar Lebesgue measure of `{(s, t) ∈ W × W : k s t ≤ 1}`. -/
noncomputable def pairArea (k : ℕ) (W : Set ℝ) : ℝ :=
  volume.real {x : ℝ × ℝ | x.1 ∈ W ∧ x.2 ∈ W ∧ (k : ℝ) * x.1 * x.2 ≤ 1}

/-- The band coefficient `G = √2 · (∑_{k ∈ K_m} A_k(W)) / √(m |W|)` of formula (∗). Here
`K_1 = {1}`, `K_2 = {1, 2}`, `K_3 = {1, 2, 3}`, that is `K_m = Finset.Icc 1 m` for
`m ∈ {1, 2, 3}`. -/
noncomputable def bandCoeff (W : Set ℝ) (m : ℕ) : ℝ :=
  √2 * (∑ k ∈ Finset.Icc 1 m, pairArea k W) / √(m * volume.real W)

/-- `W` is a finite union of bounded intervals `(x, y]` with left endpoints `x > 0`. -/
def IsBandSet (W : Set ℝ) : Prop :=
  ∃ S : Finset (ℝ × ℝ), (∀ I ∈ S, 0 < I.1) ∧ W = ⋃ I ∈ S, Ioc I.1 I.2

/-- The lower windows `L_b = (x, y]`, `b = 0, …, 11`, of the band table (Section 6). -/
noncomputable def lowerWindow : Fin 12 → ℝ × ℝ :=
  ![(2.0238e-10, 6.3589e-10),
    (6.3589e-10, 3.6464e-9),
    (3.6464e-9, 1.2642e-8),
    (1.2642e-8, 1.18206e-7),
    (1.18206e-7, 9.38638e-7),
    (9.38638e-7, 6.57326e-6),
    (6.57326e-6, 4.45544e-5),
    (4.45544e-5, 3.01986e-4),
    (3.01986e-4, 2.02691e-3),
    (2.02691e-3, 1.35674e-2),
    (1.35674e-2, 9.10822e-2),
    (9.10822e-2, 1.18211)]

/-- The upper windows `U_b = (x, y]`, `b = 0, …, 11`, of the band table (Section 6). -/
noncomputable def upperWindow : Fin 12 → ℝ × ℝ :=
  ![(359149000, 2096944000),
    (69456600, 359149000),
    (12284190, 69456600),
    (1457760, 12284190),
    (198580, 1457760),
    (28731.6, 198580),
    (4252.46, 28731.6),
    (631.114, 4252.46),
    (94.1748, 631.114),
    (14.1010, 94.1748),
    (2.17060, 14.1010),
    (1.18211, 2.17060)]

/-- The number of colours `m_b` of the band table: `2` for band `0`, and `3` for the others. -/
def colours : Fin 12 → ℕ := ![2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

/-- The band `W_b = L_b ∪ U_b`. -/
noncomputable def band (b : Fin 12) : Set ℝ :=
  Ioc (lowerWindow b).1 (lowerWindow b).2 ∪ Ioc (upperWindow b).1 (upperWindow b).2

/-- The constant `C* = ∑_b G_b` of formula (6.1). -/
noncomputable def Cstar : ℝ := ∑ b, bandCoeff (band b) (colours b)

/-- **Theorem 1.** Let `C* = 3.88046878895653…` be the number defined by the band table
(formula (6.1)). For every `c < C*`, for all sufficiently large `n`,
`F(n) ≥ π(n) + c · n^{3/4} (log n)^{-3/2}`. -/
theorem erdos_425 :
    ((3.88046878895653 : ℝ) < Cstar ∧ Cstar < 3.88046878895654) ∧
    ∀ c : ℝ, c < Cstar → ∀ᶠ n : ℕ in atTop,
      (F n : ℝ) ≥ (Nat.primeCounting n : ℝ) +
        c * (n : ℝ) ^ (3 / 4 : ℝ) * Real.log n ^ (-(3 / 2) : ℝ) :=
  sorry

/-- The last sentence of Theorem 1:
`liminf_{n → ∞} (F(n) − π(n)) (log n)^{3/2} n^{-3/4} ≥ 3.8804`. The lower limit is taken in the
extended reals, so that it is defined without a boundedness assumption. -/
theorem erdos_425_liminf :
    ((3.8804 : ℝ) : EReal) ≤ liminf (fun n : ℕ =>
      ((((F n : ℝ) - Nat.primeCounting n) * Real.log n ^ (3 / 2 : ℝ) *
        (n : ℝ) ^ (-(3 / 4) : ℝ) : ℝ) : EReal)) atTop :=
  sorry

/-- **Theorem 2** (general band principle), for finitely many pairwise disjoint sets `W i`, each
a finite union of half-open intervals with positive left endpoints, and `m i ∈ {1, 2, 3}`
colours. The `o(1)` is written with an arbitrary `δ > 0`. -/
theorem band_principle {ι : Type*} [Fintype ι] (W : ι → Set ℝ) (hW : ∀ i, IsBandSet (W i))
    (hdisj : Pairwise fun i j => Disjoint (W i) (W j))
    (m : ι → ℕ) (hm : ∀ i, m i ∈ Finset.Icc 1 3) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) + ((∑ i, bandCoeff (W i) (m i)) - δ) *
        ((n : ℝ) ^ (3 / 4 : ℝ) * Real.log n ^ (-(3 / 2) : ℝ)) ≤ (F n : ℝ) :=
  sorry

end Headline
