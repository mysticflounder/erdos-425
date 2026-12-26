import Erdos425.Band

/-! # Erdős 425: closed forms for the areas and numerical tools (proof.md, Section 6) -/

open Filter MeasureTheory Set
open scoped Topology

namespace Erdos425.Aux

/-- The box lies below the hyperbola. -/
theorem area_box {k a b c d : ℝ} (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hcd : c ≤ d) (h : k * b * d ≤ 1) :
    volume.real (region k a b c d) = (b - a) * (d - c) := by
  have : region k a b c d = Ioc a b ×ˢ Ioc c d := by
    refine Subset.antisymm (region_box _ _ _ _ _) fun x hx => ⟨hx.1, hx.2, h.trans' ?_⟩
    have h1 := hx.1; have h2 := hx.2
    have h3 : 0 < x.2 := hc.trans h2.1
    have h4 : 0 < b := ha.trans_le hab
    have := h1.2; have := h2.2
    gcongr
  rw [this, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc_of_le hab,
    Real.volume_real_Ioc_of_le hcd]

/-- The box lies above the hyperbola. -/
theorem area_empty {k a b c d : ℝ} (hk : 0 < k) (ha : 0 < a) (hc : 0 < c)
    (h : 1 ≤ k * a * c) : volume.real (region k a b c d) = 0 := by
  have : region k a b c d = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => absurd hx.2.2 (not_le.2 (h.trans_lt ?_))
    have h1 := hx.1.1; have h2 := hx.2.1.1
    gcongr
  rw [this]; simp

/-- The area under the hyperbola, over an interval on which the hyperbola is in `[c, d]`. -/
theorem area_curve {k a b c d : ℝ} (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (h1 : 1 ≤ k * a * d) (h2 : k * b * c ≤ 1) :
    volume.real (region k a b c d) = Real.log (b / a) / k - c * (b - a) := by
  have hb : 0 < b := ha.trans_le hab
  have hsec : ∀ x ∈ Ioc a b, volume (Prod.mk x ⁻¹' region k a b c d) =
      ENNReal.ofReal (k⁻¹ * x⁻¹ - c) := by
    intro x hx
    have hx0 : 0 < x := ha.trans hx.1
    have : Prod.mk x ⁻¹' region k a b c d = Ioc c (k⁻¹ * x⁻¹) := by
      ext t
      have e : k⁻¹ * x⁻¹ = 1 / (k * x) := by rw [one_div, mul_inv]
      simp only [region, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc, e]
      rw [le_div_iff₀ (by positivity)]
      constructor
      · rintro ⟨-, h, h'⟩; exact ⟨h.1, by linarith⟩
      · rintro ⟨h, h'⟩
        refine ⟨hx, ⟨h, ?_⟩, by linarith⟩
        have h3 : t * (k * a) ≤ d * (k * a) := by
          calc t * (k * a) ≤ t * (k * x) := by
                have := hx.1.le; have := hc.trans h; gcongr
            _ ≤ 1 := h'
            _ ≤ _ := by linarith
        exact le_of_mul_le_mul_right h3 (by positivity)
    rw [this, Real.volume_Ioc]
  have hsec' : ∀ x ∉ Ioc a b, volume (Prod.mk x ⁻¹' region k a b c d) = 0 := by
    intro x hx
    have : Prod.mk x ⁻¹' region k a b c d = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hx ht.1
    rw [this]; simp
  have hint : IntervalIntegrable (fun x : ℝ => k⁻¹ * x⁻¹ - c) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    refine ((continuousOn_const.mul (continuousOn_inv₀.mono ?_)).sub continuousOn_const)
    intro x hx; exact (ha.trans_le hx.1).ne'
  have hnn : ∀ x ∈ Ioc a b, 0 ≤ k⁻¹ * x⁻¹ - c := by
    intro x hx
    have hx0 : 0 < x := ha.trans hx.1
    rw [sub_nonneg, ← mul_inv, le_inv_comm₀ hc (by positivity), ← one_div, le_div_iff₀ hc]
    calc k * x * c ≤ k * b * c := by have := hx.2; gcongr
      _ ≤ 1 := h2
  have hval : ∫ x in a..b, (k⁻¹ * x⁻¹ - c) = Real.log (b / a) / k - c * (b - a) := by
    rw [intervalIntegral.integral_sub _ intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb,
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      refine (continuousOn_const.mul (continuousOn_inv₀.mono ?_))
      intro x hx; exact (ha.trans_le hx.1).ne'
  have hval' : ∫ x in a..b, (k⁻¹ * x⁻¹ - c) = ∫ x in Ioc a b, (k⁻¹ * x⁻¹ - c) :=
    intervalIntegral.integral_of_le hab
  have hnn' : 0 ≤ ∫ x in Ioc a b, (k⁻¹ * x⁻¹ - c) := setIntegral_nonneg measurableSet_Ioc hnn
  have hlin : ∫⁻ x, volume (Prod.mk x ⁻¹' region k a b c d) =
      ∫⁻ x in Ioc a b, ENNReal.ofReal (k⁻¹ * x⁻¹ - c) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ioc a b
    · rw [Set.indicator_of_mem hx, hsec x hx]
    · rw [Set.indicator_of_notMem hx, hsec' x hx]
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_apply (measurableSet_region _ _ _ _ _),
    hlin, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hint)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hnn)),
    ENNReal.toReal_ofReal hnn', ← hval', hval]

theorem region_ne_top (k a b c d : ℝ) : volume (region k a b c d) ≠ ⊤ := by
  refine measure_ne_top_of_subset (region_box k a b c d) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- The hyperbola enters the box from above and leaves it on the right. -/
theorem area_hyp {k a b c d : ℝ} (hk : 0 < k) (ha : 0 < a) (hc : 0 < c)
    (hcd : c ≤ d) (h1 : k * a * d ≤ 1) (h2 : 1 ≤ k * b * d) (h3 : k * b * c ≤ 1) :
    volume.real (region k a b c d) =
      (1 / (k * d) - a) * (d - c) + Real.log (k * b * d) / k - c * (b - 1 / (k * d)) := by
  have hd : 0 < d := hc.trans_le hcd
  have hkd : 0 < k * d := by positivity
  set e := 1 / (k * d) with he
  have he0 : 0 < e := by positivity
  have hae : a ≤ e := by rw [he, le_div_iff₀ hkd]; linarith
  have heb : e ≤ b := by rw [he, div_le_iff₀ hkd]; linarith
  have hed : k * e * d = 1 := by rw [he]; field_simp
  have hU : region k a b c d = region k a e c d ∪ region k e b c d := by
    ext x
    simp only [region, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨h, h'⟩, h''⟩
      rcases le_or_gt x.1 e with hx | hx
      · exact Or.inl ⟨⟨h, hx⟩, h''⟩
      · exact Or.inr ⟨⟨hx, h'⟩, h''⟩
    · rintro (⟨⟨h, h'⟩, h''⟩ | ⟨⟨h, h'⟩, h''⟩)
      · exact ⟨⟨h, h'.trans heb⟩, h''⟩
      · exact ⟨⟨hae.trans_lt h, h'⟩, h''⟩
  have hdis : Disjoint (region k a e c d) (region k e b c d) := by
    rw [Set.disjoint_left]
    rintro x ⟨h, -⟩ ⟨h', -⟩
    exact absurd h.2 (not_le.2 h'.1)
  rw [hU, measureReal_union hdis (measurableSet_region _ _ _ _ _) (region_ne_top _ _ _ _ _)
    (region_ne_top _ _ _ _ _), area_box hk ha hae hc hcd hed.le,
    area_curve hk he0 heb hc hed.ge h3]
  have : b / e = k * b * d := by rw [he]; field_simp
  rw [this]; ring

/-- The hyperbola enters the box from above and leaves it below. -/
theorem area_hyp' {k a b c d : ℝ} (hk : 0 < k) (ha : 0 < a) (hc : 0 < c)
    (hcd : c ≤ d) (h1 : k * a * d ≤ 1) (h3 : 1 ≤ k * b * c) :
    volume.real (region k a b c d) =
      (1 / (k * d) - a) * (d - c) + Real.log (d / c) / k - c * (1 / (k * c) - 1 / (k * d)) := by
  have hkc : 0 < k * c := by positivity
  have e1 : k * (1 / (k * c)) * c = 1 := by field_simp
  have e2 : k * (1 / (k * c)) * d = d / c := by field_simp
  have hU : region k a b c d = region k a (1 / (k * c)) c d := by
    ext x
    simp only [region, Set.mem_ofPred_eq, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨h, -⟩, h', h''⟩
      refine ⟨⟨h, ?_⟩, h', h''⟩
      rw [le_div_iff₀ hkc]
      have hx : 0 < x.1 := ha.trans h
      calc x.1 * (k * c) = k * x.1 * c := by ring
        _ ≤ k * x.1 * x.2 := by have := h'.1; gcongr
        _ ≤ 1 := h''
    · rintro ⟨⟨h, h0⟩, h', h''⟩
      refine ⟨⟨h, h0.trans ?_⟩, h', h''⟩
      rw [div_le_iff₀ hkc]; linarith
  rw [hU, area_hyp hk ha hc hcd h1 (by rw [e2, le_div_iff₀ hc]; linarith) e1.le, e2]

theorem region_swap (k a b c d : ℝ) :
    volume.real (region k c d a b) = volume.real (region k a b c d) := by
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).measureReal_preimage
      (measurableSet_region k c d a b).nullMeasurableSet
  rw [← Measure.volume_eq_prod] at h
  rw [← h]
  congr 1
  ext x
  simp only [region, Set.mem_preimage, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
  rw [show k * x.2 * x.1 = k * x.1 * x.2 by ring]
  tauto

/-- The area for a set made of two windows, the upper one above the hyperbola. -/
theorem area_two {k a b c d : ℝ} (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc1 : 1 ≤ k * c * c) :
    volume.real (hyp k (Ioc a b ∪ Ioc c d)) =
      volume.real (region k a b a b) + 2 * volume.real (region k a b c d) := by
  have hc : 0 < c := by linarith
  have hU : hyp k (Ioc a b ∪ Ioc c d) =
      (region k a b a b ∪ region k a b c d) ∪ (region k c d a b ∪ region k c d c d) := by
    ext x
    simp only [hyp, region, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hd : ∀ x, x ∈ Ioc a b → x ∈ Ioc c d → False := fun x h h' =>
    absurd (h.2.trans hbc) (not_le.2 h'.1)
  have m := measurableSet_region
  have t := region_ne_top
  rw [hU, measureReal_union (by
      rw [Set.disjoint_left]
      rintro x (h | h) (h' | h') <;> exact hd _ h.1 h'.1) ((m _ _ _ _ _).union (m _ _ _ _ _))
      (measure_union_ne_top (t _ _ _ _ _) (t _ _ _ _ _))
      (measure_union_ne_top (t _ _ _ _ _) (t _ _ _ _ _)),
    measureReal_union (by
      rw [Set.disjoint_left]; rintro x h h'; exact hd _ h.2.1 h'.2.1) (m _ _ _ _ _)
      (t _ _ _ _ _) (t _ _ _ _ _),
    measureReal_union (by
      rw [Set.disjoint_left]; rintro x h h'; exact hd _ h.2.1 h'.2.1) (m _ _ _ _ _)
      (t _ _ _ _ _) (t _ _ _ _ _),
    area_empty hk hc hc hc1, region_swap k a b c d]
  ring

theorem volume_two {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    volume.real (Ioc a b ∪ Ioc c d) = (b - a) + (d - c) := by
  rw [measureReal_union (by
      rw [Set.disjoint_left]; rintro x h h'; exact absurd (h.2.trans hbc) (not_le.2 h'.1))
      measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne,
    Real.volume_real_Ioc_of_le hab, Real.volume_real_Ioc_of_le hcd]

/-- Bounds for `√2 x / √y` from rational bounds for `x`. -/
theorem coeff_bounds {x y lo hi g g' : ℝ} (hy : 0 < y) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hlo0 : 0 ≤ lo) (hg : 0 ≤ g) (hg' : 0 ≤ g') (h1 : g ^ 2 * y ≤ 2 * lo ^ 2)
    (h2 : 2 * hi ^ 2 ≤ g' ^ 2 * y) : g ≤ √2 * x / √y ∧ √2 * x / √y ≤ g' := by
  have hx0 : 0 ≤ x := hlo0.trans hlo
  have hsy : 0 < √y := Real.sqrt_pos.2 hy
  have h2' : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hy' : √y ^ 2 = y := Real.sq_sqrt hy.le
  constructor
  · rw [le_div_iff₀ hsy]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, hy', h2']
    exact h1.trans (by gcongr)
  · rw [div_le_iff₀ hsy]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, hy', h2']
    exact le_trans (by gcongr) h2

/-- The artanh series bounds for the logarithm. -/
theorem log_bounds {x z lo hi : ℝ} (n : ℕ) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hx : (1 + z) / (1 - z) = x)
    (h1 : lo ≤ 2 * ∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * i + 1))
    (h2 : 2 * (∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * i + 1)) +
      2 * (z ^ (2 * n + 1) / (1 - z ^ 2)) ≤ hi) : lo ≤ Real.log x ∧ Real.log x ≤ hi := by
  have a1 := Real.sum_range_le_log_div hz0 hz1 n
  have a2 := Real.log_div_le_sum_range_add hz0 hz1 n
  rw [hx] at a1 a2
  constructor <;> linarith

theorem log_two_bounds : (0.693147180559945309417 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ 0.693147180559945309418 := by
  refine log_bounds (z := 1 / 3) 22 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
  norm_num [Finset.sum_range_succ]

theorem log_three_bounds : (1.098612288668109691394 : ℝ) ≤ Real.log 3 ∧
    Real.log 3 ≤ 1.098612288668109691397 := by
  have h : (0.405465108108164381977 : ℝ) ≤ Real.log (3 / 2) ∧
      Real.log (3 / 2) ≤ 0.405465108108164381979 := by
    refine log_bounds (z := 1 / 5) 16 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ <;>
    norm_num [Finset.sum_range_succ]
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  have := log_two_bounds
  constructor <;> linarith [h.1, h.2, this.1, this.2]

end Erdos425.Aux
