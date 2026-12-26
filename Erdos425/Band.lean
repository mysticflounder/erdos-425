import Erdos425.Design
import Erdos425.Averaging
import Erdos425.Realisation
import Erdos425.Counts

/-! # Erdős 425: the general band principle (proof.md, Section 5, proof of Theorem 2) -/

open Filter MeasureTheory Set
open scoped Topology

namespace Erdos425.Aux

theorem hyp_iff {n : ℕ} (hn : 0 < n) (k p q : ℕ) :
    (k : ℝ) * ((p : ℝ) / √n) * ((q : ℝ) / √n) ≤ 1 ↔ k * p * q ≤ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
  have e : (k : ℝ) * ((p : ℝ) / √n) * ((q : ℝ) / √n) = (k * p * q : ℕ) / n := by
    have : (k : ℝ) * ((p : ℝ) / √n) * ((q : ℝ) / √n) = k * p * q / (√(n : ℝ) * √n) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [this, hs]; push_cast; rfl
  rw [e, div_le_one hn', Nat.cast_le]

theorem tendsto_X : Tendsto X atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ => 2 * (Real.log (√(n : ℝ)) / √(n : ℝ))) atTop (𝓝 0) := by
    simpa using (h1.comp tendsto_sqrt_nat).const_mul 2
  have h3 : Tendsto (fun n : ℕ => 2 * (Real.log (√(n : ℝ)) / √(n : ℝ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h2, ?_⟩
    filter_upwards [tendsto_sqrt_nat.eventually_gt_atTop 1] with n hn
    have := Real.log_pos hn
    exact Set.mem_Ioi.2 (by positivity)
  refine h3.inv_tendsto_nhdsGT_zero.congr fun n => ?_
  simp only [Pi.inv_apply, X]
  rw [Real.log_sqrt (Nat.cast_nonneg n), ← mul_div_assoc, inv_div]
  congr 1; ring

theorem X_rpow {n : ℕ} (hn : 1 < n) :
    X n ^ (3 / 2 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * Real.log n ^ (-(3 / 2) : ℝ) := by
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rw [X, Real.div_rpow (Real.sqrt_nonneg _) hl.le, Real.rpow_neg hl.le, div_eq_mul_inv,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

/-- The pairs `{p, p'} ⊆ B` with `k p p' ≤ n`. -/
def goodPairs (B : Finset ℕ) (n k : ℕ) : Finset (Sym2 ℕ) :=
  ((B ×ˢ B).filter fun x => x.1 ≠ x.2 ∧ k * x.1 * x.2 ≤ n).image fun x => s(x.1, x.2)

theorem goodPairs_spec {B : Finset ℕ} {n k : ℕ} {e : Sym2 ℕ} (he : e ∈ goodPairs B n k) :
    (¬ e.IsDiag ∧ ∀ p ∈ e, p ∈ B) ∧ k * e.mul ≤ n := by
  simp only [goodPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at he
  obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hne, hn⟩, rfl⟩ := he
  refine ⟨⟨by simpa using hne, ?_⟩, ?_⟩
  · intro p hp
    rcases Sym2.mem_iff.1 hp with rfl | rfl <;> assumption
  · rw [Sym2.mul_mk, ← mul_assoc]; exact hn

theorem card_goodPairs {W : Set ℝ} {B : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hB : (B : Set ℕ) = bandPrimes W n) (k : ℕ) :
    (pairSet (hyp k W) n).ncard ≤ 2 * (goodPairs B n k).card + B.card := by
  have hmem : ∀ p, p ∈ B ↔ p.Prime ∧ (p : ℝ) / √n ∈ W := by
    intro p; rw [← Finset.mem_coe, hB]; rfl
  have h1 : pairSet (hyp k W) n = (((B ×ˢ B).filter fun x => k * x.1 * x.2 ≤ n : Finset (ℕ × ℕ)) :
      Set (ℕ × ℕ)) := by
    ext x
    simp only [pairSet, hyp, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, hmem,
      hyp_iff hn]
    tauto
  rw [h1, Set.ncard_coe_finset]
  have h2 : ((B ×ˢ B).filter fun x => k * x.1 * x.2 ≤ n) ⊆
      ((B ×ˢ B).filter fun x => x.1 ≠ x.2 ∧ k * x.1 * x.2 ≤ n) ∪ B.image fun p => (p, p) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image] at hx ⊢
    by_cases h : x.1 = x.2
    · exact Or.inr ⟨x.1, hx.1.1, by ext <;> simp [h]⟩
    · exact Or.inl ⟨hx.1, h, hx.2⟩
  refine (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans ?_)
  refine add_le_add ?_ Finset.card_image_le
  refine Finset.card_le_mul_card_image _ 2 ?_
  intro e _
  induction e using Sym2.ind with | _ a b =>
  refine (Finset.card_le_card (t := {(a, b), (b, a)}) ?_).trans Finset.card_le_two
  intro x hx
  simp only [Finset.mem_filter] at hx
  have := Sym2.eq_iff.1 hx.2
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  exact this

/-- The coloured graph on the primes of one band, with `E` its edges under the hyperbola. -/
structure BandData (n m : ℕ) (B : Finset ℕ) where
  Γ : SimpleGraph ℕ
  χ : Sym2 ℕ → Fin m
  π : Fin m → ℕ
  E : Finset (Sym2 ℕ)
  hΓ : ∀ p p', Γ.Adj p p' → p ∈ B ∧ p' ∈ B
  hMC : ∀ x y, x ≠ y → ∀ z w,
      Γ.Adj x z → Γ.Adj y z → χ s(x, z) = χ s(y, z) →
      Γ.Adj x w → Γ.Adj y w → χ s(x, w) = χ s(y, w) → z = w
  hπ : Function.Injective π
  hπK : ∀ c, π c ∈ Finset.Icc 1 m
  hE : ∀ e ∈ E, e ∈ Γ.edgeSet
  hEn : ∀ e ∈ E, π (χ e) * e.mul ≤ n

/-- The empty choice. -/
def BandData.empty (n m : ℕ) (hm : 1 ≤ m) (B : Finset ℕ) : BandData n m B where
  Γ := ⊥
  χ := fun _ => ⟨0, hm⟩
  π := fun c => c + 1
  E := ∅
  hΓ := by simp
  hMC := by simp
  hπ := fun a b h => Fin.ext (Nat.succ_injective h)
  hπK := fun c => Finset.mem_Icc.2 ⟨Nat.succ_pos _, c.2⟩
  hE := by simp
  hEn := by simp

/-- One prime `q` gives a coloured graph with many good edges. -/
theorem exists_bandData (n m q : ℕ) (B : Finset ℕ) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hm : m ∈ Finset.Icc 1 3) (hqB : q ^ 2 ≤ m * B.card) :
    ∃ D : BandData n m B,
      (((q ^ 2 - 1) / m : ℕ) : ℝ) * ((q : ℝ) - 2 * m + 1) / 2 / m *
        (∑ k ∈ Finset.Icc 1 m, ((goodPairs B n k).card : ℝ)) / (B.card.choose 2) ≤
        (D.E.card : ℝ) := by
  classical
  have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
  obtain ⟨Γ, χ, hMC, hcard⟩ := exists_design q m hq hq5 hm
  have hT : Fintype.card (Fin ((q ^ 2 - 1) / m)) ≤ B.card := by
    rw [Fintype.card_fin]
    apply Nat.div_le_of_le_mul
    omega
  obtain ⟨σ, π, hσ, hσB, hπ, hπK, hav⟩ := averaging Γ m hm1 χ B hT (goodPairs B n)
    (fun k e he => (goodPairs_spec he).1)
  have hσ' : Function.Injective (Sym2.map σ) := Sym2.map.injective hσ
  let χ' : Sym2 ℕ → Fin m := Function.extend (Sym2.map σ) χ fun _ => ⟨0, hm1⟩
  have hχ' : ∀ e, χ' (e.map σ) = χ e := fun e => hσ'.extend_apply _ _ _
  have hχ'' : ∀ a b, χ' s(σ a, σ b) = χ s(a, b) := fun a b => hχ' s(a, b)
  let E₀ : Finset (Sym2 (Fin ((q ^ 2 - 1) / m))) :=
    Γ.edgeFinset.filter fun e => e.map σ ∈ goodPairs B n (π (χ e))
  let f : Fin ((q ^ 2 - 1) / m) ↪ ℕ := ⟨σ, hσ⟩
  refine ⟨{ Γ := Γ.map f, χ := χ', π := π, E := E₀.image (Sym2.map σ), hΓ := ?_, hMC := ?_,
            hπ := hπ, hπK := hπK, hE := ?_, hEn := ?_ }, ?_⟩
  · intro p p' h
    rw [SimpleGraph.map_adj] at h
    obtain ⟨u, v, -, rfl, rfl⟩ := h
    exact ⟨hσB u, hσB v⟩
  · intro x y hxy z w h1 h2 h3 h4 h5 h6
    rw [SimpleGraph.map_adj] at h1 h2 h4 h5
    simp only [f, Function.Embedding.coeFn_mk] at h1 h2 h4 h5
    obtain ⟨x, z, a1, rfl, rfl⟩ := h1
    obtain ⟨y, z', a2, rfl, hz⟩ := h2
    obtain ⟨x', w, a3, hx, rfl⟩ := h4
    obtain ⟨y', w', a4, hy, hw⟩ := h5
    obtain rfl := hσ hz
    obtain rfl := hσ hx
    obtain rfl := hσ hy
    obtain rfl := hσ hw
    rw [hχ'', hχ''] at h3 h6
    rw [hMC _ _ (fun h => hxy (by rw [h])) _ _ a1 a2 h3 a3 a4 h6]
  · intro e he
    obtain ⟨e, he', rfl⟩ := Finset.mem_image.1 he
    have h1 := SimpleGraph.mem_edgeFinset.1 (Finset.mem_filter.1 he').1
    clear he he'
    induction e using Sym2.ind with | _ a b =>
    exact (SimpleGraph.map_adj _ _ _ _).2 ⟨a, b, h1, rfl, rfl⟩
  · intro e he
    obtain ⟨e, he', rfl⟩ := Finset.mem_image.1 he
    rw [hχ']
    exact (goodPairs_spec (Finset.mem_filter.1 he').2).2
  · have hE : {e | e ∈ Γ.edgeSet ∧ e.map σ ∈ goodPairs B n (π (χ e))}.ncard =
        (E₀.image (Sym2.map σ)).card := by
      rw [Finset.card_image_of_injective _ hσ', ← Set.ncard_coe_finset]
      congr 1
      ext e; simp [E₀]
    rw [hE] at hav
    refine le_trans ?_ hav
    gcongr

/-- The elementary inequality behind the edge count. -/
theorem design_bound (m q N t η Y Z : ℝ) (hm : 1 ≤ m) (hm3 : m ≤ 3) (hη : 0 < η) (hη1 : η < 1)
    (hN : 1 < N) (ht : q ^ 2 / m - 2 ≤ t) (hY2 : Y ^ 2 = m * N) (hY : 0 < Y)
    (hq1 : (1 - η) * Y ≤ q) (hq6 : 6 ≤ q) (hqη : 11 ≤ η * q) (hZ : 0 ≤ Z) :
    (1 - 5 * η) * (Z / Y) ≤ t * (q - 2 * m + 1) / 2 / m * Z / (N * (N - 1) / 2) := by
  have hm0 : 0 < m := by linarith
  have hq0 : 0 < q := by linarith
  have hN0 : 0 < N := by linarith
  have h1 : (1 - η) * q ^ 2 / m ≤ t := by
    refine le_trans ?_ ht
    rw [div_sub' hm0.ne', div_le_div_iff_of_pos_right hm0]
    nlinarith
  have h2 : (1 - η) * q ≤ q - 2 * m + 1 := by linarith
  have h1η : 0 < 1 - η := by linarith
  have h3 : (1 - 5 * η) * (Y ^ 3 / m) ≤ t * (q - 2 * m + 1) := by
    calc (1 - 5 * η) * (Y ^ 3 / m) ≤ (1 - η) ^ 5 * (Y ^ 3 / m) := by
          gcongr
          have := one_add_mul_le_pow (a := -η) (by linarith) 5
          calc 1 - 5 * η = 1 + ((5 : ℕ) : ℝ) * -η := by push_cast; ring
            _ ≤ (1 + -η) ^ 5 := this
            _ = _ := by ring
      _ = (1 - η) ^ 2 * (((1 - η) * Y) ^ 3 / m) := by ring
      _ ≤ (1 - η) ^ 2 * (q ^ 3 / m) := by gcongr
      _ = (1 - η) * q ^ 2 / m * ((1 - η) * q) := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  have ht0 : 0 ≤ t * (q - 2 * m + 1) :=
    mul_nonneg (le_trans (by positivity) h1) (le_trans (by positivity) h2)
  calc (1 - 5 * η) * (Z / Y) = (1 - 5 * η) * (Y ^ 3 / m) * (Z * m / (Y ^ 2) ^ 2) := by
        field_simp
    _ ≤ t * (q - 2 * m + 1) * (Z * m / (Y ^ 2) ^ 2) := by gcongr
    _ = t * (q - 2 * m + 1) / 2 / m * Z / (N * N / 2) := by rw [hY2]; field_simp
    _ ≤ _ := by
        have : 0 < N * (N - 1) / 2 := by
          have : 0 < N - 1 := by linarith
          positivity
        gcongr
        linarith

/-- The value of the band coefficient. -/
noncomputable def coeff (W : Set ℝ) (m : ℕ) : ℝ :=
  √2 * (∑ k ∈ Finset.Icc 1 m, volume.real (hyp k W)) / √(m * volume.real W)

/-- One band. -/
theorem one_band (S : Finset (ℝ × ℝ)) (hS : ∀ I ∈ S, 0 < I.1) (m : ℕ)
    (hm : m ∈ Finset.Icc 1 3) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℕ, (B : Set ℕ) = bandPrimes (⋃ I ∈ S, Ioc I.1 I.2) n →
      ∃ D : BandData n m B,
        (coeff (⋃ I ∈ S, Ioc I.1 I.2) m - ε) * X n ^ (3 / 2 : ℝ) ≤ (D.E.card : ℝ) := by
  set W := ⋃ I ∈ S, Ioc I.1 I.2 with hW
  have hm' := Finset.mem_Icc.1 hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm'.1
  have hm3 : (m : ℝ) ≤ 3 := by exact_mod_cast hm'.2
  set G := coeff W m with hG
  rcases le_or_gt G ε with hGε | hGε
  · filter_upwards [tendsto_X.eventually_ge_atTop 0] with n hX B _
    refine ⟨BandData.empty n m hm'.1 B, ?_⟩
    have : ((BandData.empty n m hm'.1 B).E.card : ℝ) = 0 := by simp [BandData.empty]
    rw [this]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hX _)
  have hG0 : 0 < G := hε.trans hGε
  have hM : 0 < volume.real W := by
    rcases (measureReal_nonneg (μ := volume) (s := W)).eq_or_lt with h | h
    · rw [hG, coeff, ← h] at hG0; simp at hG0
    · exact h
  set M := volume.real W
  -- the main quantity
  let N : ℕ → ℝ := fun n => ((bandPrimes W n).ncard : ℝ)
  let Pk : ℕ → ℕ → ℝ := fun k n => ((pairSet (hyp k W) n).ncard : ℝ)
  have hN : Tendsto (fun n => N n / X n) atTop (𝓝 (2 * M)) := tendsto_band_line S hS
  have hNtop : Tendsto N atTop atTop := by
    refine (hN.pos_mul_atTop (by positivity) tendsto_X).congr' ?_
    filter_upwards [tendsto_X.eventually_gt_atTop 0] with n hn
    field_simp
  have hYtop : Tendsto (fun n => √(m * N n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hNtop.const_mul_atTop (by linarith))
  have hQ : Tendsto (fun n => (∑ k ∈ Finset.Icc 1 m, (Pk k n / X n ^ 2 - N n / X n * (X n)⁻¹) / 2) /
      √(m * (N n / X n))) atTop (𝓝 G) := by
    have h1 : Tendsto (fun n => (∑ k ∈ Finset.Icc 1 m,
        (Pk k n / X n ^ 2 - N n / X n * (X n)⁻¹) / 2)) atTop
        (𝓝 (∑ k ∈ Finset.Icc 1 m, (4 * volume.real (hyp k W) - 2 * M * 0) / 2)) := by
      refine tendsto_finsetSum _ fun k hk => ?_
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
      exact ((tendsto_band_pairs S hS k hk0).sub
        (hN.mul tendsto_X.inv_tendsto_atTop)).div_const 2
    have h2 := h1.div ((hN.const_mul (m : ℝ)).sqrt) (by positivity)
    convert h2 using 2
    rw [hG, coeff, mul_left_comm, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : ∑ k ∈ Finset.Icc 1 m, (4 * volume.real (hyp k W) - 2 * M * 0) / 2 =
        2 * ∑ k ∈ Finset.Icc 1 m, volume.real (hyp k W) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h3 : 0 < √(m * M) := by positivity
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (∑ k ∈ Finset.Icc 1 m, volume.real (hyp k W)) * √(m * M) * h2
  -- the parameter `η`
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ 5 * η * G ≤ ε / 2 := by
    refine ⟨min (1 / 2) (ε / (10 * G)), by positivity,
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    calc 5 * min (1 / 2) (ε / (10 * G)) * G ≤ 5 * (ε / (10 * G)) * G := by
          gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp; norm_num
  have hη5 : 0 ≤ 1 - 5 * η := by
    have : 5 * η * G < 1 * G := by linarith
    have := lt_of_mul_lt_mul_right this hG0.le
    linarith
  filter_upwards [hQ.eventually_const_lt (sub_lt_self G (half_pos hε)), eventually_gt_atTop 0,
    tendsto_X.eventually_gt_atTop 0, hNtop.eventually_gt_atTop 1,
    hYtop.eventually (Nat.eventually_exists_prime_mem_Ioc_sub hη),
    hYtop.eventually_ge_atTop (6 / (1 - η)), hYtop.eventually_ge_atTop (11 / η / (1 - η))]
    with n hQn hn hX hN1 hq hY6 hY11 B hB
  obtain ⟨q, hqp, hq1, hq2⟩ := hq
  have hBN : (B.card : ℝ) = N n := by simp only [N]; rw [← hB, Set.ncard_coe_finset]
  set Y := √(m * N n) with hYdef
  have hN0 : 0 < N n := by linarith
  have hY0 : 0 < Y := by positivity
  have hY2 : Y ^ 2 = m * N n := Real.sq_sqrt (by positivity)
  have h1η : 0 < 1 - η := by linarith
  have hq6 : (6 : ℝ) ≤ q := by
    rw [div_le_iff₀ h1η] at hY6; linarith
  have hq11 : 11 ≤ η * q := by
    rw [div_le_iff₀ h1η, div_le_iff₀ hη] at hY11
    nlinarith
  have hq6' : 6 ≤ q := by exact_mod_cast hq6
  have hqB : q ^ 2 ≤ m * B.card := by
    have : (q : ℝ) ^ 2 ≤ m * B.card := by
      rw [hBN, ← hY2]; gcongr
    exact_mod_cast this
  obtain ⟨D, hD⟩ := exists_bandData n m q B hqp (by omega) hm hqB
  refine ⟨D, le_trans ?_ hD⟩
  have ht : (q : ℝ) ^ 2 / m - 2 ≤ (((q ^ 2 - 1) / m : ℕ) : ℝ) := by
    have h1 : q ^ 2 - 1 < m * ((q ^ 2 - 1) / m + 1) := Nat.lt_mul_div_succ _ (by omega)
    have h2 : q ^ 2 ≤ m * ((q ^ 2 - 1) / m + 1) := by omega
    have h3 : (q : ℝ) ^ 2 ≤ m * ((((q ^ 2 - 1) / m : ℕ) : ℝ) + 1) := by exact_mod_cast h2
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    nlinarith
  have hZ : 0 ≤ ∑ k ∈ Finset.Icc 1 m, ((goodPairs B n k).card : ℝ) := by positivity
  have hdb := design_bound m q (N n) _ η Y _ hm1 hm3 hη hη1 hN1 ht hY2 hY0 hq1.le hq6 hq11 hZ
  rw [Nat.cast_choose_two, hBN]
  refine le_trans ?_ hdb
  -- comparison with the limit
  have hXr : 0 < X n ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hX _
  have hXs : X n ^ (3 / 2 : ℝ) = X n ^ 2 / √(X n) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hX]; norm_num
  have hZ1 : (∑ k ∈ Finset.Icc 1 m, (Pk k n / X n ^ 2 - N n / X n * (X n)⁻¹) / 2) * X n ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 m, ((goodPairs B n k).card : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : Pk k n ≤ 2 * ((goodPairs B n k).card : ℝ) + N n := by
      rw [← hBN]
      have := card_goodPairs hn hB k
      simp only [Pk]
      exact_mod_cast this
    have h2 : (Pk k n / X n ^ 2 - N n / X n * (X n)⁻¹) / 2 * X n ^ 2 = (Pk k n - N n) / 2 := by
      field_simp
    rw [h2]; linarith
  have hYX : √(m * (N n / X n)) = Y / √(X n) := by
    rw [← mul_div_assoc, Real.sqrt_div' _ hX.le]
  rw [hYX] at hQn
  have hsX : 0 < √(X n) := Real.sqrt_pos.2 hX
  have h5 : (G - ε / 2) * X n ^ (3 / 2 : ℝ) ≤
      (∑ k ∈ Finset.Icc 1 m, ((goodPairs B n k).card : ℝ)) / Y := by
    refine (mul_le_mul_of_nonneg_right hQn.le hXr.le).trans ?_
    rw [hXs, le_div_iff₀ hY0]
    refine le_trans (le_of_eq ?_) hZ1
    field_simp
  calc (G - ε) * X n ^ (3 / 2 : ℝ) ≤ (1 - 5 * η) * ((G - ε / 2) * X n ^ (3 / 2 : ℝ)) := by
        rw [← mul_assoc]
        gcongr
        nlinarith
    _ ≤ _ := by gcongr

/-- proof.md, Theorem 2, in the form "there is an admissible set". -/
theorem band_principle {ι : Type*} [Fintype ι] (S : ι → Finset (ℝ × ℝ))
    (hS : ∀ i, ∀ I ∈ S i, 0 < I.1)
    (hdisj : Pairwise fun i j => Disjoint (⋃ I ∈ S i, Ioc I.1 I.2) (⋃ I ∈ S j, Ioc I.1 I.2))
    (m : ι → ℕ) (hm : ∀ i, m i ∈ Finset.Icc 1 3) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ A ⊆ Finset.Icc 1 n,
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a < b → c < d → a * b = c * d → a = c ∧ b = d) ∧
      (Nat.primeCounting n : ℝ) + ((∑ i, coeff (⋃ I ∈ S i, Ioc I.1 I.2) (m i)) - δ) *
        ((n : ℝ) ^ (3 / 4 : ℝ) * Real.log n ^ (-(3 / 2) : ℝ)) ≤ (A.card : ℝ) := by
  classical
  let W : ι → Set ℝ := fun i => ⋃ I ∈ S i, Ioc I.1 I.2
  let ε := δ / (2 * (Fintype.card ι + 1))
  have hε : 0 < ε := by positivity
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ i, ∀ B : Finset ℕ, (B : Set ℕ) = bandPrimes (W i) n →
      ∃ D : BandData n (m i) B, (coeff (W i) (m i) - ε) * X n ^ (3 / 2 : ℝ) ≤ (D.E.card : ℝ) :=
    eventually_all.2 fun i => one_band (S i) (hS i) (m i) (hm i) ε hε
  -- the removed primes are negligible
  have h2 : Tendsto (fun n => ∑ i, ((bandPrimes (W i) n).ncard : ℝ) / X n * (√(X n))⁻¹) atTop
      (𝓝 0) := by
    have : Tendsto (fun n => ∑ i, ((bandPrimes (W i) n).ncard : ℝ) / X n * (√(X n))⁻¹) atTop
        (𝓝 (∑ i, 2 * volume.real (W i) * 0)) := by
      refine tendsto_finsetSum _ fun i _ => (tendsto_band_line (S i) (hS i)).mul ?_
      exact (Real.tendsto_sqrt_atTop.comp tendsto_X).inv_tendsto_atTop
    simpa using this
  -- band primes exceed 3, and are finite in number
  have hbd : ∀ i, ∃ lo > 0, W i ⊆ Ioi lo := by
    intro i
    rcases (S i).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [W, h]⟩
    · refine ⟨(S i).inf' h Prod.fst, (Finset.lt_inf'_iff h).2 (hS i), ?_⟩
      intro x hx
      simp only [W, mem_iUnion, exists_prop] at hx
      obtain ⟨I, hI, hx⟩ := hx
      exact (Finset.inf'_le Prod.fst hI).trans_lt hx.1
  have hbd' : ∀ i, ∃ M, W i ⊆ Iic M := by
    intro i
    obtain ⟨M, hM⟩ := ((S i).image Prod.snd).bddAbove
    refine ⟨M, ?_⟩
    intro x hx
    simp only [W, mem_iUnion, exists_prop] at hx
    obtain ⟨I, hI, hx⟩ := hx
    exact hx.2.trans (hM (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hI)))
  choose lo hlo hlo' using hbd
  choose M hM using hbd'
  have h3 : ∀ᶠ n : ℕ in atTop, ∀ i, 3 ≤ lo i * √(n : ℝ) :=
    eventually_all.2 fun i => (tendsto_sqrt_nat.const_mul_atTop (hlo i)).eventually_ge_atTop 3
  filter_upwards [h1, h2.eventually_lt_const (half_pos hδ), h3, eventually_gt_atTop 1,
    tendsto_X.eventually_gt_atTop 0] with n h1 h2 h3 hn hX
  have hn0 : 0 < n := by omega
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  let B : ι → Finset ℕ := fun i => (bandPrimes_finite (hM i) hn0).toFinset
  have hBc : ∀ i, (B i : Set ℕ) = bandPrimes (W i) n := fun i => Set.Finite.coe_toFinset _
  have hBm : ∀ i p, p ∈ B i ↔ p.Prime ∧ (p : ℝ) / √n ∈ W i := by
    intro i p; rw [← Finset.mem_coe, hBc]; rfl
  choose D hD using fun i => h1 i (B i) (hBc i)
  have hreal := realisation_spec n B
    (by
      intro i p hp
      obtain ⟨hp, hpW⟩ := (hBm i p).1 hp
      refine ⟨hp, ?_⟩
      have h4 := (lt_div_iff₀ hs).1 (hlo' i hpW)
      have h5 : (3 : ℝ) < (p : ℝ) := (h3 i).trans_lt h4
      exact_mod_cast h5)
    (by
      intro i j hij
      rw [Finset.disjoint_left]
      intro p hp hp'
      exact Set.disjoint_left.1 (hdisj hij) ((hBm i p).1 hp).2 ((hBm j p).1 hp').2)
    m hm (fun i => (D i).Γ) (fun i => (D i).hΓ) (fun i => (D i).χ) (fun i => (D i).hMC)
    (fun i => (D i).π) (fun i => (D i).hπ) (fun i => (D i).hπK) (fun i => (D i).E)
    (fun i => (D i).hE) (fun i => (D i).hEn) _ rfl
  obtain ⟨hA1, hA2, hA3⟩ := hreal
  refine ⟨_, hA1, hA2, ?_⟩
  rw [← X_rpow hn]
  have hXr : 0 < X n ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hX _
  have hXs : X n ^ (3 / 2 : ℝ) = X n * √(X n) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hX.le (by norm_num)]; norm_num
  have e1 : (∑ i, ((B i ∩ Finset.Icc 1 n).card : ℝ)) ≤ δ / 2 * X n ^ (3 / 2 : ℝ) := by
    have hsX : 0 < √(X n) := Real.sqrt_pos.2 hX
    calc (∑ i, ((B i ∩ Finset.Icc 1 n).card : ℝ)) ≤ ∑ i, ((bandPrimes (W i) n).ncard : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← hBc i, Set.ncard_coe_finset]
          exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      _ = (∑ i, ((bandPrimes (W i) n).ncard : ℝ) / X n * (√(X n))⁻¹) * X n ^ (3 / 2 : ℝ) := by
          rw [Finset.sum_mul, hXs]
          exact Finset.sum_congr rfl fun i _ => by field_simp
      _ ≤ _ := by gcongr
  have e2 : ((∑ i, coeff (W i) (m i)) - δ / 2) * X n ^ (3 / 2 : ℝ) ≤
      ∑ i, ((D i).E.card : ℝ) := by
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => hD i)
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
    gcongr
    have : (Fintype.card ι : ℝ) * ε = δ / 2 * (Fintype.card ι / (Fintype.card ι + 1)) := by
      simp only [ε]; field_simp
    rw [this]
    have h5 : (Fintype.card ι : ℝ) / (Fintype.card ι + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  have e3 := congrArg (Nat.cast (R := ℝ)) hA3
  push_cast at e3
  have e4 : ((∑ i, coeff (W i) (m i)) - δ) * X n ^ (3 / 2 : ℝ) =
      ((∑ i, coeff (W i) (m i)) - δ / 2) * X n ^ (3 / 2 : ℝ) - δ / 2 * X n ^ (3 / 2 : ℝ) := by ring
  change (Nat.primeCounting n : ℝ) + ((∑ i, coeff (W i) (m i)) - δ) * X n ^ (3 / 2 : ℝ) ≤ _
  rw [e4]
  linarith

end Erdos425.Aux
