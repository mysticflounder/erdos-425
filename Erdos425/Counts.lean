import Mathlib

/-! # Erdős 425: prime counts in bands (proof.md, Section 5, Lemma 5) -/

open Filter MeasureTheory Set
open scoped Topology

namespace Erdos425.Aux

/-- `X_n = √n / log n`. -/
noncomputable def X (n : ℕ) : ℝ := √n / Real.log n

theorem tendsto_sqrt_nat : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_log_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `π(β √n) / X_n → 2 β`. -/
theorem primeCounting_scaled (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun n : ℕ => (Nat.primeCounting ⌊β * √(n : ℝ)⌋₊ : ℝ) / X n) atTop (𝓝 (2 * β)) := by
  have hx : Tendsto (fun n : ℕ => β * √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_nat.const_mul_atTop hβ
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).1 Nat.isEquivalent_primeCounting
  have h2 := h1.comp hx
  have h3 : Tendsto (fun n : ℕ => β / (Real.log β / Real.log n + 1 / 2)) atTop
      (𝓝 (β / (0 + 1 / 2))) :=
    tendsto_const_nhds.div ((tendsto_log_nat.const_div_atTop _).add_const _) (by norm_num)
  have h4 := h2.mul h3
  have e : 1 * (β / (0 + 1 / 2)) = 2 * β := by ring
  rw [e] at h4
  refine h4.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 1, eventually_gt_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by positivity
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  have hlb := Real.log_pos hn
  have e2 : Real.log (β * √(n : ℝ)) = Real.log β + Real.log n / 2 := by
    rw [Real.log_mul hβ.ne' hs.ne', Real.log_sqrt hn0.le]
  have e3 : Real.log β / Real.log n + 1 / 2 = Real.log (β * √(n : ℝ)) / Real.log n := by
    rw [e2]; field_simp
  simp only [Function.comp_apply, Pi.div_apply, X]
  rw [e3]
  field_simp

/-- `B(W)`: the primes `p` whose position `p / √n` lies in `W`. -/
def bandPrimes (W : Set ℝ) (n : ℕ) : Set ℕ := {p | p.Prime ∧ (p : ℝ) / √n ∈ W}

theorem bandPrimes_finite {W : Set ℝ} {M : ℝ} (hW : W ⊆ Iic M) {n : ℕ} (hn : 0 < n) :
    (bandPrimes W n).Finite := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  refine (Set.finite_Iic ⌊M * √n⌋₊).subset ?_
  rintro p ⟨-, hp⟩
  exact Nat.le_floor ((div_le_iff₀ hs).1 (hW hp))

theorem ncard_bandPrimes_Ioc (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    ((bandPrimes (Ioc a b) n).ncard : ℝ) =
      (Nat.primeCounting ⌊b * √(n : ℝ)⌋₊ : ℝ) - Nat.primeCounting ⌊a * √(n : ℝ)⌋₊ := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hle : ⌊a * √(n : ℝ)⌋₊ ≤ ⌊b * √(n : ℝ)⌋₊ := Nat.floor_mono (by gcongr)
  have hpc : ∀ N : ℕ, Nat.primeCounting N = ((Finset.range (N + 1)).filter Nat.Prime).card := by
    intro N
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hset : bandPrimes (Ioc a b) n =
      (((Finset.range (⌊b * √(n : ℝ)⌋₊ + 1)).filter Nat.Prime) \
        ((Finset.range (⌊a * √(n : ℝ)⌋₊ + 1)).filter Nat.Prime) : Finset ℕ) := by
    ext p
    simp only [bandPrimes, Set.mem_ofPred_eq, Set.mem_Ioc, Finset.coe_sdiff, Set.mem_sdiff,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    rw [lt_div_iff₀ hs, div_le_iff₀ hs, Nat.le_floor_iff (a := b * √(n : ℝ)) (mul_nonneg (ha.le.trans hab) hs.le),
      Nat.le_floor_iff (a := a * √(n : ℝ)) (mul_nonneg ha.le hs.le)]
    constructor
    · rintro ⟨hp, h1, h2⟩; exact ⟨⟨h2, hp⟩, fun h => absurd h.1 (not_le.2 h1)⟩
    · rintro ⟨⟨h2, hp⟩, h⟩; exact ⟨hp, not_le.1 fun h1 => h ⟨h1, hp⟩, h2⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_sdiff_of_subset, hpc, hpc, Nat.cast_sub]
  · exact Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_subset_range.2 (by omega)))
  · exact Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by omega))

theorem card_bandPrimes (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun n : ℕ => ((bandPrimes (Ioc a b) n).ncard : ℝ) / X n) atTop
      (𝓝 (2 * (b - a))) := by
  have h := (primeCounting_scaled b (ha.trans_le hab)).sub (primeCounting_scaled a ha)
  rw [← mul_sub] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ncard_bandPrimes_Ioc a b ha hab hn, sub_div]

/-- The number of pairs of primes whose positions form a point of `S`. -/
def pairSet (S : Set (ℝ × ℝ)) (n : ℕ) : Set (ℕ × ℕ) :=
  {x | x.1.Prime ∧ x.2.Prime ∧ ((x.1 : ℝ) / √n, (x.2 : ℝ) / √n) ∈ S}

theorem pairSet_prod (I J : Set ℝ) (n : ℕ) :
    pairSet (I ×ˢ J) n = bandPrimes I n ×ˢ bandPrimes J n := by
  ext x
  simp only [pairSet, bandPrimes, Set.mem_ofPred_eq, Set.mem_prod]
  tauto

theorem pairSet_finite {S : Set (ℝ × ℝ)} {M : ℝ} (hS : S ⊆ Iic M ×ˢ Iic M) {n : ℕ} (hn : 0 < n) :
    (pairSet S n).Finite := by
  have h := (bandPrimes_finite (W := Iic M) subset_rfl hn).prod
    (bandPrimes_finite (W := Iic M) subset_rfl hn)
  rw [← pairSet_prod] at h
  exact h.subset fun x hx => ⟨hx.1, hx.2.1, hS hx.2.2⟩

/-- The pair count as a measure on the plane. -/
noncomputable def pairMeasure (n : ℕ) : Measure (ℝ × ℝ) :=
  (Measure.count.restrict {x : ℕ × ℕ | x.1.Prime ∧ x.2.Prime}).map
    fun x => ((x.1 : ℝ) / √n, (x.2 : ℝ) / √n)

theorem pairMeasure_real {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (n : ℕ) :
    (pairMeasure n).real S = (pairSet S n).ncard := by
  have hf : Measurable fun x : ℕ × ℕ => ((x.1 : ℝ) / √n, (x.2 : ℝ) / √n) :=
    measurable_of_countable _
  rw [Measure.real, pairMeasure, Measure.map_apply hf hS,
    Measure.restrict_apply (MeasurableSet.of_discrete), Measure.count_apply
      (MeasurableSet.of_discrete), Set.ncard]
  have : (fun x : ℕ × ℕ => ((x.1 : ℝ) / √n, (x.2 : ℝ) / √n)) ⁻¹' S ∩
      {x : ℕ × ℕ | x.1.Prime ∧ x.2.Prime} = pairSet S n := by
    ext x; simp only [pairSet, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]; tauto
  rw [this]
  by_cases h : (pairSet S n).encard = ⊤
  · rw [h]; rfl
  · lift (pairSet S n).encard to ℕ using h with k
    simp

theorem pairMeasure_ne_top {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S) {M : ℝ}
    (hS : S ⊆ Iic M ×ˢ Iic M) {n : ℕ} (hn : 0 < n) : pairMeasure n S ≠ ⊤ := by
  have hf : Measurable fun x : ℕ × ℕ => ((x.1 : ℝ) / √n, (x.2 : ℝ) / √n) :=
    measurable_of_countable _
  rw [pairMeasure, Measure.map_apply hf hSm, Measure.restrict_apply MeasurableSet.of_discrete]
  refine (Measure.count_apply_lt_top.2 ((pairSet_finite hS hn).subset ?_)).ne
  rintro x ⟨h1, h2⟩; exact ⟨h2.1, h2.2, h1⟩

/-- The clipped hyperbola `s ↦ clip(1/(k s), c, d)`. -/
noncomputable def clip (k c d s : ℝ) : ℝ := max c (min d (1 / (k * s)))

theorem clip_anti {k c d s t : ℝ} (hk : 0 < k) (hs : 0 < s) (hst : s ≤ t) :
    clip k c d t ≤ clip k c d s := by
  unfold clip; gcongr

theorem le_clip (k c d s : ℝ) : c ≤ clip k c d s := le_max_left _ _
theorem clip_le {k c d s : ℝ} (h : c ≤ d) : clip k c d s ≤ d := max_le h (min_le_left _ _)

theorem mem_clip {k c d s t : ℝ} (hk : 0 < k) (hs : 0 < s) :
    t ∈ Ioc c (clip k c d s) ↔ t ∈ Ioc c d ∧ k * s * t ≤ 1 := by
  have : t ≤ 1 / (k * s) ↔ k * s * t ≤ 1 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
  simp only [clip, Set.mem_Ioc, le_max_iff, le_min_iff, this]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact absurd h1 (not_lt.2 h2)
    · exact ⟨⟨h1, h2.1⟩, h2.2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, Or.inr ⟨h2, h3⟩⟩

/-- The region `{(s, t) ∈ (a,b] × (c,d] : k s t ≤ 1}`. -/
def region (k a b c d : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Ioc a b ∧ x.2 ∈ Ioc c d ∧ k * x.1 * x.2 ≤ 1}

theorem measurableSet_region (k a b c d : ℝ) : MeasurableSet (region k a b c d) := by
  have h1 : MeasurableSet {x : ℝ × ℝ | k * x.1 * x.2 ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  exact (measurable_fst measurableSet_Ioc).inter ((measurable_snd measurableSet_Ioc).inter h1)

/-- The staircase bounds, for any measure that is finite on the box. -/
theorem staircase (μ : Measure (ℝ × ℝ)) (k c d : ℝ) (hk : 0 < k) (hc : 0 ≤ c) (hcd : c ≤ d)
    (s : ℕ → ℝ)
    (hs : Monotone s) (h0 : 0 < s 0) (L : ℕ)
    (hμ : μ (Ioc (s 0) (s L) ×ˢ Ioc c d) ≠ ⊤) :
    ∑ j ∈ Finset.range L, μ.real (Ioc (s j) (s (j + 1)) ×ˢ Ioc c (clip k c d (s (j + 1)))) ≤
        μ.real (region k (s 0) (s L) c d) ∧
      μ.real (region k (s 0) (s L) c d) ≤
        ∑ j ∈ Finset.range L, μ.real (Ioc (s j) (s (j + 1)) ×ˢ Ioc c (clip k c d (s j))) := by
  have hpos : ∀ j, 0 < s j := fun j => h0.trans_le (hs (Nat.zero_le j))
  have hU : region k (s 0) (s L) c d =
      ⋃ j ∈ Finset.range L, region k (s j) (s (j + 1)) c d := by
    ext x
    simp only [region, Set.mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      have : x.1 ∈ ⋃ j ∈ Finset.range L, Ioc (s j) (s (j + 1)) := by
        clear hμ hpos
        induction L with
        | zero => simp at h1
        | succ L ih =>
          simp only [mem_iUnion, Finset.mem_range, exists_prop] at ih ⊢
          rcases le_or_gt x.1 (s L) with h | h
          · obtain ⟨j, hj, h'⟩ := ih ⟨h1.1, h⟩
            exact ⟨j, by omega, h'⟩
          · exact ⟨L, by omega, h, h1.2⟩
      simp only [mem_iUnion, Finset.mem_range, exists_prop] at this
      obtain ⟨j, hj, h⟩ := this
      exact ⟨j, hj, h, h2⟩
    · rintro ⟨j, hj, h1, h2⟩
      exact ⟨⟨(hs (Nat.zero_le j)).trans_lt h1.1, h1.2.trans (hs hj)⟩, h2⟩
  have hsub : ∀ j ∈ Finset.range L, Ioc (s j) (s (j + 1)) ×ˢ Ioc c d ⊆
      Ioc (s 0) (s L) ×ˢ Ioc c d := by
    intro j hj
    exact prod_mono (Ioc_subset_Ioc (hs (Nat.zero_le j)) (hs (Finset.mem_range.1 hj))) subset_rfl
  have hfin : ∀ j ∈ Finset.range L, ∀ S ⊆ Ioc (s j) (s (j + 1)) ×ˢ Ioc c d, μ S ≠ ⊤ :=
    fun j hj S hS => measure_ne_top_of_subset (hS.trans (hsub j hj)) hμ
  have hreg : ∀ j, region k (s j) (s (j + 1)) c d ⊆ Ioc (s j) (s (j + 1)) ×ˢ Ioc c d :=
    fun j x hx => ⟨hx.1, hx.2.1⟩
  have hsum : μ.real (region k (s 0) (s L) c d) =
      ∑ j ∈ Finset.range L, μ.real (region k (s j) (s (j + 1)) c d) := by
    rw [hU]
    apply measureReal_biUnion_finset
    · intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      rintro x ⟨h1, -⟩ ⟨h2, -⟩
      rcases lt_or_gt_of_ne hij with h | h
      · exact absurd (h1.2.trans (hs h)) (not_le.2 h2.1)
      · exact absurd (h2.2.trans (hs h)) (not_le.2 h1.1)
    · intro j _; exact measurableSet_region _ _ _ _ _
    · intro j hj; exact hfin j hj _ (hreg j)
  rw [hsum]
  constructor
  · refine Finset.sum_le_sum fun j hj => measureReal_mono ?_ (hfin j hj _ (hreg j))
    rintro x ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := (mem_clip hk (hpos _)).1 h2
    refine ⟨h1, h3, h4.trans' ?_⟩
    have := h1.2
    have : 0 ≤ x.2 := hc.trans h3.1.le
    gcongr
  · refine Finset.sum_le_sum fun j hj => measureReal_mono ?_ (hfin j hj _ ?_)
    · rintro x ⟨h1, h2, h3⟩
      refine ⟨h1, (mem_clip hk (hpos _)).2 ⟨h2, h3.trans' ?_⟩⟩
      have := h1.1.le
      have : 0 ≤ x.2 := hc.trans h2.1.le
      gcongr
    · exact prod_mono subset_rfl (Ioc_subset_Ioc_right (clip_le hcd))

/-- Pairs in a rectangle. -/
theorem tendsto_rect (a b c d : ℝ) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    Tendsto (fun n : ℕ => (pairMeasure n).real (Ioc a b ×ˢ Ioc c d) / X n ^ 2) atTop
      (𝓝 (4 * ((b - a) * (d - c)))) := by
  have h := (card_bandPrimes a b ha hab).mul (card_bandPrimes c d hc hcd)
  have e : 2 * (b - a) * (2 * (d - c)) = 4 * ((b - a) * (d - c)) := by ring
  rw [e] at h
  refine h.congr fun n => ?_
  rw [pairMeasure_real (measurableSet_Ioc.prod measurableSet_Ioc), pairSet_prod, Set.ncard_prod]
  push_cast
  ring

theorem region_box (k a b c d : ℝ) : region k a b c d ⊆ Ioc a b ×ˢ Ioc c d :=
  fun _ hx => ⟨hx.1, hx.2.1⟩

theorem region_subset (k a b c d : ℝ) :
    region k a b c d ⊆ Iic (max b d) ×ˢ Iic (max b d) :=
  fun _ hx => ⟨hx.1.2.trans (le_max_left _ _), hx.2.1.2.trans (le_max_right _ _)⟩

/-- proof.md, Section 5, Lemma 5 (2). -/
theorem tendsto_region (k a b c d : ℝ) (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hcd : c ≤ d) :
    Tendsto (fun n : ℕ => (pairMeasure n).real (region k a b c d) / X n ^ 2) atTop
      (𝓝 (4 * volume.real (region k a b c d))) := by
  have main : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      4 * volume.real (region k a b c d) - ε < (pairMeasure n).real (region k a b c d) / X n ^ 2 ∧
      (pairMeasure n).real (region k a b c d) / X n ^ 2 <
        4 * volume.real (region k a b c d) + ε := by
    intro ε hε
    obtain ⟨L, hL⟩ := exists_nat_gt (8 * ((b - a) * (d - c)) / ε)
    have hnn : 0 ≤ (b - a) * (d - c) := mul_nonneg (by linarith) (by linarith)
    have hL0 : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hL
    set h : ℝ := (b - a) / L with hh
    have hh0 : 0 ≤ h := div_nonneg (by linarith) hL0.le
    let s : ℕ → ℝ := fun j => a + j * h
    have hs : Monotone s := by
      intro i j hij
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      simp only [s]; gcongr
    have hs0 : s 0 = a := by simp [s]
    have hsL : s L = b := by simp only [s, hh]; field_simp; ring
    have hdiff : ∀ j, s (j + 1) - s j = h := by intro j; simp only [s]; push_cast; ring
    have hspos : ∀ j, 0 < s j := fun j => ha.trans_le (hs0 ▸ hs (Nat.zero_le j))
    have hbox : (Ioc a b ×ˢ Ioc c d : Set (ℝ × ℝ)) ⊆ Iic (max b d) ×ˢ Iic (max b d) :=
      fun _ hx => ⟨hx.1.2.trans (le_max_left _ _), hx.2.2.trans (le_max_right _ _)⟩
    have hstep : ∀ j, s j ≤ s (j + 1) := fun j => hs (Nat.le_succ j)
    have hvol := staircase volume k c d hk hc.le hcd s hs (hs0 ▸ ha) L (by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have hrect : ∀ j z, c ≤ z → volume.real (Ioc (s j) (s (j + 1)) ×ˢ Ioc c z) = h * (z - c) := by
      intro j z hz
      rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc_of_le (hstep j),
        Real.volume_real_Ioc_of_le hz, hdiff]
    rw [Finset.sum_congr rfl fun j _ => hrect j _ (le_clip k c d _),
      Finset.sum_congr rfl fun j _ => hrect j _ (le_clip k c d _), hs0, hsL] at hvol
    have hgap : ∑ j ∈ Finset.range L, h * (clip k c d (s j) - c) -
        ∑ j ∈ Finset.range L, h * (clip k c d (s (j + 1)) - c) ≤ ε / 8 := by
      rw [← Finset.sum_sub_distrib]
      have : ∀ j ∈ Finset.range L, h * (clip k c d (s j) - c) - h * (clip k c d (s (j + 1)) - c) =
          h * (clip k c d (s j) - clip k c d (s (j + 1))) := fun j _ => by ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum,
        Finset.sum_range_sub' (fun j => clip k c d (s j))]
      have h1 : clip k c d (s 0) - clip k c d (s L) ≤ d - c :=
        sub_le_sub (clip_le hcd) (le_clip _ _ _ _)
      calc h * (clip k c d (s 0) - clip k c d (s L)) ≤ h * (d - c) := by gcongr
        _ ≤ ε / 8 := by
          rw [hh, div_mul_eq_mul_div, div_le_iff₀ hL0]
          rw [div_lt_iff₀ hε] at hL
          linarith
    have hlow : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range L,
        (pairMeasure n).real (Ioc (s j) (s (j + 1)) ×ˢ Ioc c (clip k c d (s (j + 1)))) / X n ^ 2)
        atTop (𝓝 (∑ j ∈ Finset.range L, 4 * (h * (clip k c d (s (j + 1)) - c)))) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      have := tendsto_rect (s j) (s (j + 1)) c (clip k c d (s (j + 1))) (hspos j) (hstep j) hc
        (le_clip _ _ _ _)
      rwa [hdiff] at this
    have hupp : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range L,
        (pairMeasure n).real (Ioc (s j) (s (j + 1)) ×ˢ Ioc c (clip k c d (s j))) / X n ^ 2)
        atTop (𝓝 (∑ j ∈ Finset.range L, 4 * (h * (clip k c d (s j) - c)))) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      have := tendsto_rect (s j) (s (j + 1)) c (clip k c d (s j)) (hspos j) (hstep j) hc
        (le_clip _ _ _ _)
      rwa [hdiff] at this
    rw [← Finset.mul_sum] at hlow hupp
    filter_upwards [hlow.eventually_const_lt (sub_lt_self _ (half_pos hε)),
      hupp.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε)), eventually_gt_atTop 0]
      with n h1 h2 hn
    have hst := staircase (pairMeasure n) k c d hk hc.le hcd s hs (hs0 ▸ ha) L (by
      rw [hs0, hsL]
      exact pairMeasure_ne_top (measurableSet_Ioc.prod measurableSet_Ioc) hbox hn)
    rw [hs0, hsL] at hst
    have hX : 0 ≤ X n ^ 2 := sq_nonneg _
    have h3 := div_le_div_of_nonneg_right hst.1 hX
    have h4 := div_le_div_of_nonneg_right hst.2 hX
    rw [Finset.sum_div] at h3 h4
    constructor <;> linarith [hvol.1, hvol.2]
  rw [tendsto_order]
  constructor
  · intro x hx
    filter_upwards [main _ (sub_pos.2 hx)] with n hn; linarith [hn.1]
  · intro x hx
    filter_upwards [main _ (sub_pos.2 hx)] with n hn; linarith [hn.2]

/-! ### Finite unions of intervals -/

/-- A finite union of half-open intervals is a finite disjoint union of such intervals. -/
theorem exists_disjoint_intervals (S : Finset (ℝ × ℝ)) (hS : ∀ I ∈ S, 0 < I.1) :
    ∃ P : Finset (Set ℝ), (P : Set (Set ℝ)).PairwiseDisjoint (fun s => s) ∧
      (∀ s ∈ P, ∃ u v, 0 < u ∧ u ≤ v ∧ s = Ioc u v) ∧
      (⋃ I ∈ S, Ioc I.1 I.2) = ⋃ s ∈ P, s := by
  classical
  have hC := IsSetSemiring.Ioc (α := ℝ)
  have hJ : ((S.image fun I => Ioc I.1 (max I.1 I.2) : Finset (Set ℝ)) : Set (Set ℝ)) ⊆
      {s : Set ℝ | ∃ u v, u ≤ v ∧ s = Ioc u v} := by
    intro s hs
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hs
    obtain ⟨I, -, rfl⟩ := hs
    exact ⟨_, _, le_max_left _ _, rfl⟩
  have hW : (⋃ I ∈ S, Ioc I.1 I.2) =
      ⋃₀ ((S.image fun I => Ioc I.1 (max I.1 I.2) : Finset (Set ℝ)) : Set (Set ℝ)) := by
    ext x
    simp only [mem_iUnion, exists_prop, Finset.coe_image, sUnion_image, Finset.mem_coe,
      Set.mem_Ioc, le_max_iff]
    constructor
    · rintro ⟨I, h, h1, h2⟩; exact ⟨I, h, h1, Or.inr h2⟩
    · rintro ⟨I, h, h1, h2 | h2⟩
      · exact absurd h1 (not_lt.2 h2)
      · exact ⟨I, h, h1, h2⟩
  obtain ⟨K, -, h2, h3, h4, h5, h6⟩ := hC.disjointOfUnion_props hJ
  refine ⟨(S.image fun I => Ioc I.1 (max I.1 I.2)).biUnion K, ?_, ?_, ?_⟩
  · rw [Finset.coe_biUnion]; exact h3
  · intro s hs
    obtain ⟨J, hJ1, hJ2⟩ := Finset.mem_biUnion.1 hs
    obtain ⟨u, v, huv, rfl⟩ := h2 J hJ1 hJ2
    refine ⟨u, v, ?_, huv, rfl⟩
    have hne : u < v := by
      rcases huv.lt_or_eq with h | h
      · exact h
      · subst h; exact absurd (by simpa using hJ2) (h5 J hJ1)
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hJ1
    have hsub : Ioc u v ⊆ Ioc I.1 (max I.1 I.2) :=
      (subset_sUnion_of_mem (Finset.mem_coe.2 hJ2)).trans (h4 _ hJ1)
    exact (hS I hI).trans_le ((Ioc_subset_Ioc_iff hne).1 hsub).2
  · rw [hW, h6]
    ext x
    simp only [mem_sUnion, mem_iUnion, Finset.mem_biUnion, Finset.mem_coe, exists_prop]

/-- The prime count as a measure on the line. -/
noncomputable def lineMeasure (n : ℕ) : Measure ℝ :=
  (Measure.count.restrict {p : ℕ | p.Prime}).map fun p : ℕ => (p : ℝ) / √n

theorem lineMeasure_real {S : Set ℝ} (hS : MeasurableSet S) (n : ℕ) :
    (lineMeasure n).real S = (bandPrimes S n).ncard := by
  have hf : Measurable fun x : ℕ => (x : ℝ) / √n := measurable_of_countable _
  rw [Measure.real, lineMeasure, Measure.map_apply hf hS,
    Measure.restrict_apply (MeasurableSet.of_discrete), Measure.count_apply
      (MeasurableSet.of_discrete), Set.ncard]
  have : (fun x : ℕ => (x : ℝ) / √n) ⁻¹' S ∩ {p : ℕ | p.Prime} = bandPrimes S n := by
    ext x; simp only [bandPrimes, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]; tauto
  rw [this]
  by_cases h : (bandPrimes S n).encard = ⊤
  · rw [h]; rfl
  · lift (bandPrimes S n).encard to ℕ using h with k
    simp

theorem lineMeasure_ne_top {S : Set ℝ} (hSm : MeasurableSet S) {M : ℝ}
    (hS : S ⊆ Iic M) {n : ℕ} (hn : 0 < n) : lineMeasure n S ≠ ⊤ := by
  have hf : Measurable fun x : ℕ => (x : ℝ) / √n := measurable_of_countable _
  rw [lineMeasure, Measure.map_apply hf hSm, Measure.restrict_apply MeasurableSet.of_discrete]
  refine (Measure.count_apply_lt_top.2 ((bandPrimes_finite hS hn).subset ?_)).ne
  rintro x ⟨h1, h2⟩; exact ⟨h2, h1⟩

theorem tendsto_band_line (S : Finset (ℝ × ℝ)) (hS : ∀ I ∈ S, 0 < I.1) :
    Tendsto (fun n : ℕ => ((bandPrimes (⋃ I ∈ S, Ioc I.1 I.2) n).ncard : ℝ) / X n) atTop
      (𝓝 (2 * volume.real (⋃ I ∈ S, Ioc I.1 I.2))) := by
  classical
  obtain ⟨P, h1, h2, h3⟩ := exists_disjoint_intervals S hS
  rw [h3]
  have hm : ∀ s ∈ P, MeasurableSet s := by
    intro s hs; obtain ⟨u, v, -, -, rfl⟩ := h2 s hs; exact measurableSet_Ioc
  rw [measureReal_biUnion_finset h1 hm (by
    intro s hs; obtain ⟨u, v, -, -, rfl⟩ := h2 s hs; exact measure_Ioc_lt_top.ne), Finset.mul_sum]
  have : Tendsto (fun n : ℕ => ∑ s ∈ P, (lineMeasure n).real s / X n) atTop
      (𝓝 (∑ s ∈ P, 2 * volume.real s)) := by
    refine tendsto_finsetSum _ fun s hs => ?_
    obtain ⟨u, v, hu, huv, rfl⟩ := h2 s hs
    rw [Real.volume_real_Ioc_of_le huv]
    exact (card_bandPrimes u v hu huv).congr fun n => by rw [lineMeasure_real measurableSet_Ioc]
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← lineMeasure_real (Finset.measurableSet_biUnion P hm), ← Finset.sum_div,
    measureReal_biUnion_finset h1 hm ?_]
  intro s hs; obtain ⟨u, v, -, -, rfl⟩ := h2 s hs
  exact lineMeasure_ne_top measurableSet_Ioc (fun x hx => hx.2) hn

/-- The region under the hyperbola in `W × W`. -/
def hyp (k : ℝ) (W : Set ℝ) : Set (ℝ × ℝ) := {x | x.1 ∈ W ∧ x.2 ∈ W ∧ k * x.1 * x.2 ≤ 1}

theorem tendsto_band_pairs (S : Finset (ℝ × ℝ)) (hS : ∀ I ∈ S, 0 < I.1) (k : ℝ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((pairSet (hyp k (⋃ I ∈ S, Ioc I.1 I.2)) n).ncard : ℝ) / X n ^ 2) atTop
      (𝓝 (4 * volume.real (hyp k (⋃ I ∈ S, Ioc I.1 I.2)))) := by
  classical
  obtain ⟨P, h1, h2, h3⟩ := exists_disjoint_intervals S hS
  rw [h3]
  let T : Set ℝ × Set ℝ → Set (ℝ × ℝ) := fun s => {x | x.1 ∈ s.1 ∧ x.2 ∈ s.2 ∧ k * x.1 * x.2 ≤ 1}
  have hU : hyp k (⋃ s ∈ P, s) = ⋃ s ∈ P ×ˢ P, T s := by
    ext x
    simp only [hyp, T, Set.mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨⟨s, hs, h⟩, ⟨t, ht, h'⟩, h''⟩; exact ⟨s, t, ⟨hs, ht⟩, h, h', h''⟩
    · rintro ⟨s, t, ⟨hs, ht⟩, h, h', h''⟩; exact ⟨⟨s, hs, h⟩, ⟨t, ht, h'⟩, h''⟩
  have hT : ∀ s ∈ P ×ˢ P, ∃ u v w z, 0 < u ∧ u ≤ v ∧ 0 < w ∧ w ≤ z ∧ T s = region k u v w z := by
    rintro ⟨s, t⟩ hs
    obtain ⟨hs1, hs2⟩ := Finset.mem_product.1 hs
    obtain ⟨u, v, hu, huv, rfl⟩ := h2 s hs1
    obtain ⟨w, z, hw, hwz, rfl⟩ := h2 t hs2
    exact ⟨u, v, w, z, hu, huv, hw, hwz, rfl⟩
  have hd : ((P ×ˢ P : Finset (Set ℝ × Set ℝ)) : Set (Set ℝ × Set ℝ)).PairwiseDisjoint T := by
    rintro ⟨s, t⟩ hs ⟨s', t'⟩ hs' hne
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hs hs'
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨a1, a2, -⟩ ⟨b1, b2, -⟩
    apply hne
    have e1 : s = s' := by
      by_contra h; exact Set.disjoint_left.1 (h1 hs.1 hs'.1 h) a1 b1
    have e2 : t = t' := by
      by_contra h; exact Set.disjoint_left.1 (h1 hs.2 hs'.2 h) a2 b2
    rw [e1, e2]
  have hm : ∀ s ∈ P ×ˢ P, MeasurableSet (T s) := by
    intro s hs; obtain ⟨u, v, w, z, -, -, -, -, h⟩ := hT s hs
    rw [h]; exact measurableSet_region _ _ _ _ _
  rw [hU, measureReal_biUnion_finset hd hm (by
    intro s hs; obtain ⟨u, v, w, z, -, -, -, -, h⟩ := hT s hs
    rw [h]
    refine measure_ne_top_of_subset (region_box k u v w z) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), Finset.mul_sum]
  have : Tendsto (fun n : ℕ => ∑ s ∈ P ×ˢ P, (pairMeasure n).real (T s) / X n ^ 2) atTop
      (𝓝 (∑ s ∈ P ×ˢ P, 4 * volume.real (T s))) := by
    refine tendsto_finsetSum _ fun s hs => ?_
    obtain ⟨u, v, w, z, hu, huv, hw, hwz, h⟩ := hT s hs
    rw [h]
    exact tendsto_region k u v w z hk hu huv hw hwz
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← pairMeasure_real (Finset.measurableSet_biUnion _ hm), ← Finset.sum_div,
    measureReal_biUnion_finset hd hm ?_]
  intro s hs; obtain ⟨u, v, w, z, -, -, -, -, h⟩ := hT s hs
  rw [h]
  exact pairMeasure_ne_top (measurableSet_region _ _ _ _ _) (region_subset _ _ _ _ _) hn

end Erdos425.Aux
