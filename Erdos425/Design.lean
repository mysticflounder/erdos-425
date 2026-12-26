import Erdos425.Bose

/-! # Erdős 425: coloured designs (proof.md, Section 3, Lemma 2) -/

namespace Erdos425.Aux

/-- Coloured designs, with property (MC) written out. -/
theorem exists_design (q m : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hm : m ∈ Finset.Icc 1 3) :
    ∃ (Γ : SimpleGraph (Fin ((q ^ 2 - 1) / m))) (χ : Sym2 (Fin ((q ^ 2 - 1) / m)) → Fin m),
      (∀ x y, x ≠ y → ∀ z w,
        Γ.Adj x z → Γ.Adj y z → χ s(x, z) = χ s(y, z) →
        Γ.Adj x w → Γ.Adj y w → χ s(x, w) = χ s(y, w) → z = w) ∧
        (((q ^ 2 - 1) / m : ℕ) : ℝ) * ((q : ℝ) - 2 * m + 1) / 2 ≤ (Γ.edgeSet.ncard : ℝ) := by
  classical
  obtain ⟨D, hDc, hD⟩ := bose q hq
  rw [Finset.mem_Icc] at hm
  have hQ : 24 ≤ q ^ 2 - 1 := by
    have : 25 ≤ q ^ 2 := by nlinarith
    omega
  have hdvd : m ∣ q ^ 2 - 1 := by
    have h2 : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h | h
      · omega
      · exact h
    have h3 : q % 3 ≠ 0 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 (Nat.dvd_of_mod_eq_zero h)
      omega
    obtain ⟨h1, h4⟩ := hm
    have hq1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq.pos
    interval_cases m
    · exact one_dvd _
    · apply (Nat.modEq_iff_dvd' hq1).1
      simp [Nat.ModEq, Nat.pow_mod, h2]
    · apply (Nat.modEq_iff_dvd' hq1).1
      have : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases this with h | h <;> simp [Nat.ModEq, Nat.pow_mod, h]
  generalize hQdef : q ^ 2 - 1 = Q at *
  generalize hNdef : Q / m = N at *
  have hNm : N * m = Q := by rw [← hNdef]; exact Nat.div_mul_cancel hdvd
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hNm; omega
    · exact h
  have : NeZero Q := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have hNm0 : (m : ZMod Q) * (N : ZMod Q) = 0 := by
    rw [← Nat.cast_mul, mul_comm, hNm, ZMod.natCast_self]
  -- the transversal: `(z, c) ↦ z + c N` is a bijection
  have hφinj : ∀ (z w : Fin N) (c d : Fin m),
      ((z : ℕ) : ZMod Q) + (c : ℕ) * N = (w : ℕ) + (d : ℕ) * N → z = w := by
    intro z w c d h
    have hlt : ∀ (z : Fin N) (c : Fin m), (z : ℕ) + c * N < Q := by
      intro z c
      have h1 := z.2
      have h2 : ((c : ℕ) + 1) * N ≤ m * N := Nat.mul_le_mul_right _ c.2
      nlinarith
    have h' : (((z : ℕ) + c * N : ℕ) : ZMod Q) = ((w + d * N : ℕ) : ZMod Q) := by
      push_cast; exact h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at h'
    have := congrArg (· % N) h'
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.2, Nat.mod_eq_of_lt w.2] at this
    exact Fin.ext this
  have hφsurj : ∀ g : ZMod Q, ∃ (z : Fin N) (c : Fin m), g = ((z : ℕ) : ZMod Q) + (c : ℕ) * N := by
    intro g
    refine ⟨⟨g.val % N, Nat.mod_lt _ hN⟩, ⟨g.val / N, ?_⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hN, mul_comm, hNm]; exact ZMod.val_lt g
    · have : ((g.val % N + g.val / N * N : ℕ) : ZMod Q) = g := by
        rw [mul_comm, Nat.mod_add_div]; exact ZMod.natCast_zmod_val g
      rw [Nat.cast_add, Nat.cast_mul] at this
      exact this.symm
  let S : Sym2 (Fin N) → ℕ := Sym2.lift ⟨fun x z => (x : ℕ) + z, fun x z => add_comm _ _⟩
  let g : ℕ → Fin m := fun s =>
    if h : ∃ c : Fin m, (s : ZMod Q) + (c : ℕ) * N ∈ D then h.choose else 0
  have hg : ∀ s : ℕ, (∃ c : Fin m, (s : ZMod Q) + (c : ℕ) * N ∈ D) →
      (s : ZMod Q) + (g s : ℕ) * N ∈ D := by
    intro s h
    simp only [g, h, dite_true]
    exact h.choose_spec
  let Γ : SimpleGraph (Fin N) :=
    { Adj := fun x z => x ≠ z ∧ ∃ c : Fin m, (((x : ℕ) + z : ℕ) : ZMod Q) + (c : ℕ) * N ∈ D
      symm := ⟨fun x z h => ⟨h.1.symm, by rw [add_comm (z : ℕ)]; exact h.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hΓ : ∀ x z, Γ.Adj x z ↔
      x ≠ z ∧ ∃ c : Fin m, (((x : ℕ) + z : ℕ) : ZMod Q) + (c : ℕ) * N ∈ D := fun _ _ => Iff.rfl
  refine ⟨Γ, fun e => g (S e), ?_, ?_⟩
  · intro x y hxy z w h1 h2 h12 h3 h4 h34
    have a1 := hg _ h1.2
    have a2 := hg _ h2.2
    have a3 := hg _ h3.2
    have a4 := hg _ h4.2
    change g (x + z) = g (y + z) at h12
    change g (x + w) = g (y + w) at h34
    rw [← h12] at a2
    rw [← h34] at a4
    push_cast at a1 a2 a3 a4
    have hne : ((x : ℕ) : ZMod Q) ≠ (y : ℕ) := by
      intro h
      apply hxy
      refine hφinj x y 0 0 ?_
      rw [h]
    have := (hD _ a1 _ a2 _ a3 _ a4 (fun h => hne (by linear_combination h)) (by ring)).1
    exact hφinj z w (g (x + z)) (g (x + w)) (by linear_combination this)
  · -- degrees
    have hdeg : ∀ x : Fin N, q ≤ Γ.degree x + m := by
      intro x
      choose z c hzc using fun d : ZMod Q => hφsurj (d - (x : ℕ))
      have hZ : (D.image z).erase x ⊆ Γ.neighborFinset x := by
        intro w hw
        rw [Finset.mem_erase, Finset.mem_image] at hw
        obtain ⟨hwx, d, hd, rfl⟩ := hw
        rw [SimpleGraph.mem_neighborFinset, hΓ]
        refine ⟨hwx.symm, c d, ?_⟩
        have : (((x : ℕ) + z d : ℕ) : ZMod Q) + (c d : ℕ) * N = d := by
          push_cast; linear_combination -(hzc d)
        rw [this]; exact hd
      have hZc := Finset.card_le_card hZ
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hZc
      have hZe := Finset.pred_card_le_card_erase (s := D.image z) (a := x)
      -- rich elements
      let R := D.filter fun d => ∃ d' ∈ D, d ≠ d' ∧ z d = z d'
      have hR : R.card ≤ m - 1 := by
        have hR1 : ∀ d ∈ R, ∃ d', d' ∈ D ∧ d ≠ d' ∧ z d = z d' := fun d hd =>
          (Finset.mem_filter.1 hd).2
        choose! r hr using hR1
        have hRD : ∀ d ∈ R, d ∈ D := fun d hd => (Finset.mem_filter.1 hd).1
        have : R.card ≤ ((Finset.Ico 1 m).image fun j : ℕ => ((j : ZMod Q) * N)).card := by
          refine Finset.card_le_card_of_injOn (fun d => d - r d) ?_ ?_
          · intro d hd
            obtain ⟨hr1, hr2, hr3⟩ := hr d hd
            have e1 := hzc d
            have e2 := hzc (r d)
            rw [← hr3] at e2
            have e3 : d - r d = ((c d : ℕ) : ZMod Q) * N - (c (r d) : ℕ) * N := by
              linear_combination e1 - e2
            have hcc : (c d : ℕ) ≠ c (r d) := by
              intro h
              rw [h, sub_self] at e3
              exact hr2 (sub_eq_zero.1 e3)
            simp only [Finset.coe_image, Set.mem_image, Finset.coe_Ico, Set.mem_Ico]
            have l1 := (c d).2
            have l2 := (c (r d)).2
            rcases lt_or_gt_of_ne hcc with h | h
            · refine ⟨m + c d - c (r d), by omega, ?_⟩
              rw [Nat.cast_sub (by omega), e3]
              push_cast
              linear_combination hNm0
            · refine ⟨c d - c (r d), by omega, ?_⟩
              rw [Nat.cast_sub (by omega), e3]
              ring
          · intro d hd d' hd' h
            obtain ⟨a1, a2, -⟩ := hr d hd
            obtain ⟨b1, -, -⟩ := hr d' hd'
            exact (hD _ (hRD d hd) _ a1 _ (hRD d' hd') _ b1 a2 h).1
        refine this.trans (Finset.card_image_le.trans ?_)
        simp
      have hinj : (D \ R).card ≤ (D.image z).card := by
        refine Finset.card_le_card_of_injOn z ?_ ?_
        · intro d hd
          exact Finset.mem_coe.2 (Finset.mem_image_of_mem z (Finset.mem_sdiff.1 hd).1)
        · intro d hd d' hd' h
          by_contra hne
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hd
          exact h2 (Finset.mem_filter.2 ⟨h1, d', (Finset.mem_sdiff.1 hd').1, hne, h⟩)
      have := Finset.le_card_sdiff R D
      omega
    have hsum := Γ.sum_degrees_eq_twice_card_edges
    have hE : Γ.edgeSet.ncard = Γ.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset]
    have hs : N * q ≤ 2 * Γ.edgeFinset.card + N * m := by
      rw [← hsum]
      have := Finset.sum_le_sum (s := Finset.univ) fun x (_ : x ∈ Finset.univ) => hdeg x
      simpa [Finset.sum_add_distrib] using this
    rw [hE]
    have hs' : (N : ℝ) * q ≤ 2 * Γ.edgeFinset.card + N * m := by exact_mod_cast hs
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
    have hN' : (0 : ℝ) ≤ N := by positivity
    nlinarith

end Erdos425.Aux
