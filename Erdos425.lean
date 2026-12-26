import Mathlib
import Erdos425.Bose
import Erdos425.Design
import Erdos425.Averaging
import Erdos425.Realisation
import Erdos425.Counts
import Erdos425.Band
import Erdos425.Area
import Erdos425.Table

/-!
# Erdős problem 425 (i): a lower bound with multiplied semiprimes

Let `F n` be the largest size of a set `A ⊆ {1, …, n}` such that the products `a * b` with
`a < b`, `a, b ∈ A`, are pairwise distinct. The main theorem `Erdos425.erdos_425` says: with
`Cstar = 3.88046878895653…` the number given by the explicit table of twelve bands
(`Erdos425.Cstar`, formula (6.1) of the informal proof), for every `c < Cstar` and all
sufficiently large `n`,

  `F n ≥ π(n) + c * n^(3/4) * (log n)^(-3/2)`.

**Hypotheses.** None. The only analytic input of the informal proof is the prime number
theorem, and mathlib proves it (`Nat.isEquivalent_primeCounting`, with the short-interval
consequence `Nat.eventually_exists_prime_mem_Ioc_sub`), so nothing is assumed.

**Status.** Complete: every lemma is proved, with no axioms beyond the three standard ones. The proof follows
`proof.md`. The lemmas are proved in
`Erdos425/`:
`Bose` (Lemma 1), `Design` (Lemma 2), `Realisation` (Lemma 3), `Averaging` (Lemma 4), `Counts`
(Lemma 5), `Band` (Theorem 2), `Area` and `Table` (Section 6, the digits of `Cstar`, by exact
rational arithmetic).
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Erdos425

/-! ## The extremal function -/

/-- The products `a * b` with `a < b` and `a, b ∈ A` are pairwise distinct. -/
def DistinctProducts (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a < b → c < d → a * b = c * d → a = c ∧ b = d

open Classical in
/-- `F n` is the largest size of a set `A ⊆ {1, …, n}` such that the products `a * b` with
`a < b`, `a, b ∈ A`, are pairwise distinct. -/
noncomputable def F (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter DistinctProducts).sup Finset.card

/-- Every admissible set has at most `F n` elements. -/
theorem card_le_F {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) (h : DistinctProducts A) :
    A.card ≤ F n := by
  classical
  exact Finset.le_sup (f := Finset.card) (by simp [hA, h])

/-- The maximum in the definition of `F n` is attained. -/
theorem exists_card_eq_F (n : ℕ) :
    ∃ A ⊆ Finset.Icc 1 n, DistinctProducts A ∧ A.card = F n := by
  classical
  obtain ⟨A, hA, h⟩ := Finset.exists_mem_eq_sup
    ((Finset.Icc 1 n).powerset.filter DistinctProducts)
    ⟨∅, by simp [DistinctProducts]⟩ Finset.card
  simp only [Finset.mem_filter, Finset.mem_powerset] at hA
  exact ⟨A, hA.1, hA.2, h.symm⟩

/-! ## The band coefficient and the constant `Cstar` -/

/-- `A_k(W)`: the planar Lebesgue measure of `{(s, t) ∈ W × W : k s t ≤ 1}`. -/
noncomputable def pairArea (k : ℕ) (W : Set ℝ) : ℝ :=
  volume.real {x : ℝ × ℝ | x.1 ∈ W ∧ x.2 ∈ W ∧ (k : ℝ) * x.1 * x.2 ≤ 1}

/-- The band coefficient `G = √2 · (∑_{k ∈ K_m} A_k(W)) / √(m |W|)` of formula (∗). Here
`K_1 = {1}`, `K_2 = {1, 2}`, `K_3 = {1, 2, 3}`, that is `K_m = Finset.Icc 1 m` for
`m ∈ {1, 2, 3}`. -/
noncomputable def bandCoeff (W : Set ℝ) (m : ℕ) : ℝ :=
  √2 * (∑ k ∈ Finset.Icc 1 m, pairArea k W) / √(m * volume.real W)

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

/-! ## Finite-field and graph lemmas (Sections 2 to 5) -/

/-- Property (MC). For all distinct vertices `x, y` there is at most one monochromatic cherry
with endpoints `x, y`. The colour of an edge `e` is `χ e`; the values of `χ` at pairs that are
not edges play no role. -/
def MC {T C : Type*} (Γ : SimpleGraph T) (χ : Sym2 T → C) : Prop :=
  ∀ x y, x ≠ y → ∀ z w,
    Γ.Adj x z → Γ.Adj y z → χ s(x, z) = χ s(y, z) →
    Γ.Adj x w → Γ.Adj y w → χ s(x, w) = χ s(y, w) → z = w

/-- proof.md, Section 2, Lemma 1 (Bose's relative difference set), in existence form. -/
theorem bose (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ D : Finset (ZMod (q ^ 2 - 1)), D.card = q ∧
      ∀ d₁ ∈ D, ∀ d₁' ∈ D, ∀ d₂ ∈ D, ∀ d₂' ∈ D,
        d₁ ≠ d₁' → d₁ - d₁' = d₂ - d₂' → d₁ = d₂ ∧ d₁' = d₂' :=
  Aux.bose q hq

/-- proof.md, Section 3, Lemma 2 (coloured designs), with the vertex set `T` numbered by
`Fin ((q ^ 2 - 1) / m)` and the colour set `V` numbered by `Fin m`. -/
theorem exists_design (q m : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hm : m ∈ Finset.Icc 1 3) :
    ∃ (Γ : SimpleGraph (Fin ((q ^ 2 - 1) / m))) (χ : Sym2 (Fin ((q ^ 2 - 1) / m)) → Fin m),
      MC Γ χ ∧
        (((q ^ 2 - 1) / m : ℕ) : ℝ) * ((q : ℝ) - 2 * m + 1) / 2 ≤ (Γ.edgeSet.ncard : ℝ) :=
  Aux.exists_design q m hq hq5 hm

open Classical in
/-- The set `A` of proof.md, Section 4, Lemma 3: the primes up to `n` outside the bands `B i`,
together with the elements `k_e * p * p'` for the chosen edges `e = {p, p'} ∈ E i`, where
`k_e = κ i e`. -/
noncomputable def realisation {ι : Type*} [Fintype ι] (n : ℕ) (B : ι → Finset ℕ)
    (E : ι → Finset (Sym2 ℕ)) (κ : ι → Sym2 ℕ → ℕ) : Finset ℕ :=
  ((Finset.Icc 1 n).filter fun p => p.Prime ∧ ∀ i, p ∉ B i) ∪
    Finset.univ.biUnion fun i => (E i).image fun e => κ i e * e.mul

/-- proof.md, Section 4, Lemma 3 (the integer realisation). The coloured graph on `B i` is a
graph `Γ i` on `ℕ` all of whose edges lie inside `B i`. -/
theorem realisation_spec {ι : Type*} [Fintype ι] (n : ℕ) (B : ι → Finset ℕ)
    (hB : ∀ i, ∀ p ∈ B i, p.Prime ∧ 3 < p) (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (m : ι → ℕ) (hm : ∀ i, m i ∈ Finset.Icc 1 3)
    (Γ : ι → SimpleGraph ℕ) (hΓ : ∀ i p p', (Γ i).Adj p p' → p ∈ B i ∧ p' ∈ B i)
    (χ : ∀ i, Sym2 ℕ → Fin (m i)) (hMC : ∀ i, MC (Γ i) (χ i))
    (π : ∀ i, Fin (m i) → ℕ) (hπ : ∀ i, Function.Injective (π i))
    (hπK : ∀ i c, π i c ∈ Finset.Icc 1 (m i))
    (E : ι → Finset (Sym2 ℕ)) (hE : ∀ i, ∀ e ∈ E i, e ∈ (Γ i).edgeSet)
    (hEn : ∀ i, ∀ e ∈ E i, π i (χ i e) * e.mul ≤ n) :
    realisation n B E (fun i e => π i (χ i e)) ⊆ Finset.Icc 1 n ∧
    DistinctProducts (realisation n B E (fun i e => π i (χ i e))) ∧
    (realisation n B E (fun i e => π i (χ i e))).card + ∑ i, (B i ∩ Finset.Icc 1 n).card =
      Nat.primeCounting n + ∑ i, (E i).card :=
  Aux.realisation_spec n B hB hdisj m hm Γ hΓ χ hMC π hπ hπK E hE hEn _ rfl

/-- proof.md, Section 5, Lemma 4 (averaging). An injective `π : Fin m → ℕ` with values in
`K_m = Finset.Icc 1 m` is a bijection of the colour set onto `K_m`. -/
theorem averaging {T : Type*} [Fintype T] (Γ : SimpleGraph T) (m : ℕ) (hm : 1 ≤ m)
    (χ : Sym2 T → Fin m) (B : Finset ℕ) (hTB : Fintype.card T ≤ B.card)
    (P : ℕ → Finset (Sym2 ℕ)) (hP : ∀ k, ∀ e ∈ P k, ¬ e.IsDiag ∧ ∀ p ∈ e, p ∈ B) :
    ∃ (σ : T → ℕ) (π : Fin m → ℕ),
      Function.Injective σ ∧ (∀ t, σ t ∈ B) ∧
      Function.Injective π ∧ (∀ c, π c ∈ Finset.Icc 1 m) ∧
      (Γ.edgeSet.ncard : ℝ) / m * (∑ k ∈ Finset.Icc 1 m, ((P k).card : ℝ)) / (B.card.choose 2) ≤
        ({e | e ∈ Γ.edgeSet ∧ e.map σ ∈ P (π (χ e))}.ncard : ℝ) :=
  Aux.averaging Γ m hm χ B hTB P hP

/-! ## Prime counts (Section 5) -/

/-- `B(W)`: the primes `p` whose position `p / √n` lies in `W`. -/
def bandPrimes (W : Set ℝ) (n : ℕ) : Set ℕ := {p | p.Prime ∧ (p : ℝ) / √n ∈ W}

/-- `X_n = √n / log n`. -/
noncomputable def X (n : ℕ) : ℝ := √n / Real.log n

/-- proof.md, Section 5, Lemma 5 (1). -/
theorem card_bandPrimes (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Tendsto (fun n : ℕ => ((bandPrimes (Ioc a b) n).ncard : ℝ) / X n) atTop
      (𝓝 (2 * (b - a))) :=
  Aux.card_bandPrimes a b ha hab.le

/-- proof.md, Section 5, Lemma 5 (2). (Part (3) of Lemma 5 is
`Nat.eventually_exists_prime_mem_Ioc_sub` in mathlib.) -/
theorem card_bandPairs (a b c d : ℝ) (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
        ({x : ℕ × ℕ | x.1 ∈ bandPrimes (Ioc a b) n ∧ x.2 ∈ bandPrimes (Ioc c d) n ∧
          k * x.1 * x.2 ≤ n}.ncard : ℝ) / X n ^ 2) atTop
      (𝓝 (4 * volume.real
        {x : ℝ × ℝ | x.1 ∈ Ioc a b ∧ x.2 ∈ Ioc c d ∧ (k : ℝ) * x.1 * x.2 ≤ 1})) := by
  refine (Aux.tendsto_region k a b c d (by exact_mod_cast hk) ha hab.le hc hcd.le).congr
    fun n => ?_
  rw [Aux.pairMeasure_real (Aux.measurableSet_region _ _ _ _ _)]
  congr 3
  ext x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Aux.pairSet, Aux.region, bandPrimes, ha.not_gt]
  simp only [Aux.pairSet, Aux.region, bandPrimes, Set.mem_ofPred_eq, Aux.hyp_iff hn]
  tauto

/-! ## The general band principle (Theorem 2) -/

/-- `W` is a finite union of bounded intervals `(x, y]` with left endpoints `x > 0`. -/
def IsBandSet (W : Set ℝ) : Prop :=
  ∃ S : Finset (ℝ × ℝ), (∀ I ∈ S, 0 < I.1) ∧ W = ⋃ I ∈ S, Ioc I.1 I.2

/-- proof.md, Theorem 2 (general band principle), for half-open intervals. The `o(1)` is
written with an arbitrary `δ > 0`. -/
theorem band_principle {ι : Type*} [Fintype ι] (W : ι → Set ℝ) (hW : ∀ i, IsBandSet (W i))
    (hdisj : Pairwise fun i j => Disjoint (W i) (W j))
    (m : ι → ℕ) (hm : ∀ i, m i ∈ Finset.Icc 1 3) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) + ((∑ i, bandCoeff (W i) (m i)) - δ) *
        ((n : ℝ) ^ (3 / 4 : ℝ) * Real.log n ^ (-(3 / 2) : ℝ)) ≤ (F n : ℝ) := by
  choose S hS hS' using hW
  obtain rfl : W = fun i => ⋃ I ∈ S i, Ioc I.1 I.2 := funext hS'
  filter_upwards [Aux.band_principle S hS hdisj m hm δ hδ] with n ⟨A, hA, hA', h⟩
  exact h.trans (by exact_mod_cast card_le_F hA hA')

/-! ## The band table (Section 6) -/

theorem isBandSet_band (b : Fin 12) : IsBandSet (band b) := by
  classical
  refine ⟨{lowerWindow b, upperWindow b}, ?_, by simp [band]⟩
  fin_cases b <;> simp [lowerWindow, upperWindow] <;> norm_num

set_option maxHeartbeats 1000000 in
-- 66 pairs of bands, each a comparison of explicit decimals
theorem windows_ordered (b b' : Fin 12) (h : b < b') :
    (lowerWindow b).2 ≤ (lowerWindow b').1 ∧ (upperWindow b').2 ≤ (upperWindow b).1 := by
  fin_cases b <;> fin_cases b' <;>
    first
    | exact absurd h (by decide)
    | (constructor <;> simp [lowerWindow, upperWindow] <;> norm_num)

theorem lowerWindow_le (b : Fin 12) : (lowerWindow b).2 ≤ 1.18211 := by
  fin_cases b <;> simp [lowerWindow] <;> norm_num

theorem le_upperWindow (b : Fin 12) : 1.18211 ≤ (upperWindow b).1 := by
  fin_cases b <;> simp [upperWindow] <;> norm_num

/-- proof.md, Section 6: the windows are pairwise disjoint. -/
theorem band_disjoint : Pairwise fun b b' => Disjoint (band b) (band b') := by
  have key : ∀ b b' : Fin 12, b < b' → Disjoint (band b) (band b') := by
    intro b b' h
    obtain ⟨h₁, h₂⟩ := windows_ordered b b' h
    have := lowerWindow_le b
    have := lowerWindow_le b'
    have := le_upperWindow b
    have := le_upperWindow b'
    rw [Set.disjoint_left]
    rintro x (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) <;> linarith
  intro b b' h
  rcases lt_or_gt_of_ne h with h | h
  · exact key b b' h
  · exact (key b' b h).symm

theorem colours_mem (b : Fin 12) : colours b ∈ Finset.Icc 1 3 := by
  revert b; decide

/-- proof.md, Section 6, formula (6.1): the decimal expansion `C* = 3.88046878895653…`. -/
theorem Cstar_digits : (3.88046878895653 : ℝ) < Cstar ∧ Cstar < 3.88046878895654 := by
  have h0 := Aux.band_0
  rw [show (Ioc (0.00000000020238 : ℝ) 0.00000000063589 ∪ Ioc (359149000 : ℝ) 2096944000) = band 0 by
    simp only [band]; congr 2] at h0
  have h1 := Aux.band_1
  rw [show (Ioc (0.00000000063589 : ℝ) 0.0000000036464 ∪ Ioc (69456600 : ℝ) 359149000) = band 1 by
    simp only [band]; congr 2] at h1
  have h2 := Aux.band_2
  rw [show (Ioc (0.0000000036464 : ℝ) 0.000000012642 ∪ Ioc (12284190 : ℝ) 69456600) = band 2 by
    simp only [band]; congr 2] at h2
  have h3 := Aux.band_3
  rw [show (Ioc (0.000000012642 : ℝ) 0.000000118206 ∪ Ioc (1457760 : ℝ) 12284190) = band 3 by
    simp only [band]; congr 2] at h3
  have h4 := Aux.band_4
  rw [show (Ioc (0.000000118206 : ℝ) 0.000000938638 ∪ Ioc (198580 : ℝ) 1457760) = band 4 by
    simp only [band]; congr 2] at h4
  have h5 := Aux.band_5
  rw [show (Ioc (0.000000938638 : ℝ) 0.00000657326 ∪ Ioc (28731.6 : ℝ) 198580) = band 5 by
    simp only [band]; congr 2] at h5
  have h6 := Aux.band_6
  rw [show (Ioc (0.00000657326 : ℝ) 0.0000445544 ∪ Ioc (4252.46 : ℝ) 28731.6) = band 6 by
    simp only [band]; congr 2] at h6
  have h7 := Aux.band_7
  rw [show (Ioc (0.0000445544 : ℝ) 0.000301986 ∪ Ioc (631.114 : ℝ) 4252.46) = band 7 by
    simp only [band]; congr 2] at h7
  have h8 := Aux.band_8
  rw [show (Ioc (0.000301986 : ℝ) 0.00202691 ∪ Ioc (94.1748 : ℝ) 631.114) = band 8 by
    simp only [band]; congr 2] at h8
  have h9 := Aux.band_9
  rw [show (Ioc (0.00202691 : ℝ) 0.0135674 ∪ Ioc (14.1010 : ℝ) 94.1748) = band 9 by
    simp only [band]; congr 2] at h9
  have h10 := Aux.band_10
  rw [show (Ioc (0.0135674 : ℝ) 0.0910822 ∪ Ioc (2.17060 : ℝ) 14.1010) = band 10 by
    simp only [band]; congr 2] at h10
  have h11 := Aux.band_11
  rw [show (Ioc (0.0910822 : ℝ) 1.18211 ∪ Ioc (1.18211 : ℝ) 2.17060) = band 11 by
    simp only [band]; congr 2] at h11
  have e : Cstar = Aux.coeff (band 0) 2 + Aux.coeff (band 1) 3 + Aux.coeff (band 2) 3 +
      Aux.coeff (band 3) 3 + Aux.coeff (band 4) 3 + Aux.coeff (band 5) 3 + Aux.coeff (band 6) 3 +
      Aux.coeff (band 7) 3 + Aux.coeff (band 8) 3 + Aux.coeff (band 9) 3 + Aux.coeff (band 10) 3 +
      Aux.coeff (band 11) 3 := by
    simp only [Cstar, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [← add_assoc, add_zero]
    rfl
  rw [e]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
    h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2]

/-! ## The main theorem -/

/-- **Theorem 1.** Let `C* = 3.88046878895653…` be the number defined by the band table
(formula (6.1)). For every `c < C*`, for all sufficiently large `n`,
`F(n) ≥ π(n) + c · n^{3/4} (log n)^{-3/2}`. -/
theorem erdos_425 :
    ((3.88046878895653 : ℝ) < Cstar ∧ Cstar < 3.88046878895654) ∧
    ∀ c : ℝ, c < Cstar → ∀ᶠ n : ℕ in atTop,
      (F n : ℝ) ≥ (Nat.primeCounting n : ℝ) +
        c * (n : ℝ) ^ (3 / 4 : ℝ) * Real.log n ^ (-(3 / 2) : ℝ) := by
  refine ⟨Cstar_digits, fun c hc => ?_⟩
  have h := band_principle band isBandSet_band band_disjoint colours colours_mem
    (Cstar - c) (sub_pos.2 hc)
  filter_upwards [h] with n hn
  have e : (∑ i, bandCoeff (band i) (colours i)) - (Cstar - c) = c := by
    simp [Cstar]
  rw [e, ← mul_assoc] at hn
  exact hn

/-- The last sentence of Theorem 1:
`liminf_{n → ∞} (F(n) − π(n)) (log n)^{3/2} n^{-3/4} ≥ 3.8804`. The lower limit is taken in the
extended reals, so that it is defined without a boundedness assumption. -/
theorem erdos_425_liminf :
    ((3.8804 : ℝ) : EReal) ≤ liminf (fun n : ℕ =>
      ((((F n : ℝ) - Nat.primeCounting n) * Real.log n ^ (3 / 2 : ℝ) *
        (n : ℝ) ^ (-(3 / 4) : ℝ) : ℝ) : EReal)) atTop := by
  have hc : (3.8804 : ℝ) < Cstar := lt_trans (by norm_num) erdos_425.1.1
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [erdos_425.2 _ hc, eventually_gt_atTop 1] with n hn h1
  rw [EReal.coe_le_coe_iff]
  have hn0 : (0 : ℝ) < n := by positivity
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast h1)
  have hx := Real.rpow_pos_of_pos hn0 (3 / 4)
  have hy := Real.rpow_pos_of_pos hl (3 / 2)
  rw [Real.rpow_neg hl.le] at hn
  rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, le_div_iff₀ hx]
  rw [← div_eq_mul_inv] at hn
  have := (div_le_iff₀ hy).1 (by linarith :
    3.8804 * (n : ℝ) ^ (3 / 4 : ℝ) / Real.log n ^ (3 / 2 : ℝ) ≤ F n - Nat.primeCounting n)
  exact this

end Erdos425
