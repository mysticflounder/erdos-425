import Mathlib

/-! # Erdős 425: Bose's relative difference set (proof.md, Section 2, Lemma 1) -/

namespace Erdos425.Aux

/-- Two sums `θ + s`, `θ + t` with `θ ∉ F_q` determine their product uniquely. -/
theorem shift_product {k K : Type*} [Field k] [Field K] [Algebra k K] (θ : K)
    (hθ : θ ∉ Set.range (algebraMap k K)) (s s' t t' : k) (hs : s ≠ s')
    (h : (θ + algebraMap k K s) * (θ + algebraMap k K t') =
      (θ + algebraMap k K t) * (θ + algebraMap k K s')) : s = t ∧ s' = t' := by
  have h1 : θ * algebraMap k K (s + t' - t - s') = algebraMap k K (t * s' - s * t') := by
    simp only [map_add, map_sub, map_mul]
    linear_combination h
  have h2 : s + t' - t - s' = 0 := by
    by_contra hne
    apply hθ
    refine ⟨(t * s' - s * t') / (s + t' - t - s'), ?_⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero (algebraMap k K)).2 hne), h1]
  have h3 : t * s' - s * t' = 0 := by
    have : algebraMap k K (t * s' - s * t') = 0 := by rw [← h1, h2]; simp
    exact (map_eq_zero (algebraMap k K)).1 this
  have h4 : (s - s') * (s - t) = 0 := by linear_combination h3 + s * h2
  have h5 : s = t := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd (sub_eq_zero.1 h) hs
    · exact sub_eq_zero.1 h
  exact ⟨h5, by linear_combination -h2 + h5⟩

/-- Bose's relative difference set. -/
theorem bose (q : ℕ) (hq : q.Prime) :
    ∃ D : Finset (ZMod (q ^ 2 - 1)), D.card = q ∧
      ∀ d₁ ∈ D, ∀ d₁' ∈ D, ∀ d₂ ∈ D, ∀ d₂' ∈ D,
        d₁ ≠ d₁' → d₁ - d₁' = d₂ - d₂' → d₁ = d₂ ∧ d₁' = d₂' := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let K := GaloisField q 2
  have hK : Nat.card K = q ^ 2 := GaloisField.card q 2 (by norm_num)
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact pow_ne_zero _ hq.ne_zero)
  have hU : Nat.card Kˣ = q ^ 2 - 1 := by rw [Nat.card_units, hK]
  obtain ⟨θ, hθ⟩ : ∃ θ : K, θ ∉ Set.range (algebraMap (ZMod q) K) := by
    by_contra hcon
    push Not at hcon
    have := Nat.card_le_card_of_surjective (algebraMap (ZMod q) K) hcon
    rw [hK, Nat.card_zmod] at this
    nlinarith [hq.two_le]
  have hne : ∀ s : ZMod q, θ + algebraMap (ZMod q) K s ≠ 0 := by
    intro s hs
    exact hθ ⟨-s, by rw [map_neg]; linear_combination -hs⟩
  let e : Multiplicative (ZMod (q ^ 2 - 1)) ≃* Kˣ := hU ▸ zmodCyclicMulEquiv inferInstance
  let f : ZMod q → ZMod (q ^ 2 - 1) := fun s =>
    Multiplicative.toAdd (e.symm (Units.mk0 _ (hne s)))
  have hf : ∀ s, ((e (Multiplicative.ofAdd (f s)) : Kˣ) : K) = θ + algebraMap (ZMod q) K s := by
    intro s; simp [f]
  have hinj : Function.Injective f := by
    intro s t h
    have := hf s
    rw [h, hf t] at this
    simpa using this.symm
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨s, rfl⟩ _ ⟨s', rfl⟩ _ ⟨t, rfl⟩ _ ⟨t', rfl⟩ hss h
    have h1 : f s + f t' = f t + f s' := by linear_combination h
    have h2 := congrArg (fun z => ((e (Multiplicative.ofAdd z) : Kˣ) : K)) h1
    simp only [ofAdd_add, map_mul, Units.val_mul, hf] at h2
    obtain ⟨a, b⟩ := shift_product θ hθ s s' t t' (fun h => hss (by rw [h])) h2
    exact ⟨by rw [a], by rw [b]⟩

end Erdos425.Aux
