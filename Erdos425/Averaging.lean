import Mathlib

/-! # Erdős 425: averaging over injections and colour maps (proof.md, Section 5, Lemma 4) -/

namespace Erdos425.Aux

open Finset

/-- The number of permutations sending a given pair to a given pair, times the number of pairs,
is the number of permutations. -/
theorem card_perm_pair {α : Type*} [Fintype α] [DecidableEq α] (e f : Sym2 α)
    (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag) :
    #{τ : Equiv.Perm α | e.map τ = f} * (Fintype.card α).choose 2 =
      Fintype.card (Equiv.Perm α) := by
  have key : ∀ f' : Sym2 α, ¬ f'.IsDiag →
      #{τ : Equiv.Perm α | e.map τ = f'} = #{τ : Equiv.Perm α | e.map τ = f} := by
    intro f' hf'
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm α, f'.map ρ = f := by
      induction f' using Sym2.ind with | _ a b =>
      induction f using Sym2.ind with | _ c d =>
      rw [Sym2.mk_isDiag_iff] at hf hf'
      refine ⟨(Equiv.swap (Equiv.swap a c b) d) * Equiv.swap a c, ?_⟩
      have h1 : Equiv.swap a c b ≠ c := by
        intro h
        have : Equiv.swap a c b = Equiv.swap a c a := by rw [h, Equiv.swap_apply_left]
        exact hf' ((Equiv.swap a c).injective this).symm
      simp only [Sym2.map_mk, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne h1.symm hf]
    refine Finset.card_bij (fun τ _ => ρ * τ) ?_ ?_ ?_
    · intro τ hτ
      simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      rw [Equiv.Perm.coe_mul, ← Sym2.map_map, hτ, hρ]
    · intro a _ b _ h
      exact mul_left_cancel h
    · intro τ hτ
      simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      refine ⟨ρ⁻¹ * τ, ?_, by simp⟩
      rw [Equiv.Perm.coe_mul, ← Sym2.map_map, hτ, ← hρ, Sym2.map_map, ← Equiv.Perm.coe_mul]
      simp
  have hsum : ∑ f' ∈ univ.filter (fun f' : Sym2 α => ¬ f'.IsDiag),
      #{τ : Equiv.Perm α | e.map τ = f'} = Fintype.card (Equiv.Perm α) := by
    rw [← Finset.card_univ]
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro τ _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rwa [Sym2.isDiag_map τ.injective]
  rw [Finset.sum_congr rfl (fun f' hf' => key f' (mem_filter.1 hf').2), Finset.sum_const,
    smul_eq_mul, ← Fintype.card_subtype, Sym2.card_subtype_not_diag] at hsum
  rw [mul_comm]; exact hsum

/-- Averaging over the cyclic shifts of the colours. -/
theorem sum_shift (m : ℕ) [NeZero m] (c : Fin m) (f : ℕ → ℕ) :
    ∑ j : Fin m, f ((c + j : Fin m) + 1) = ∑ k ∈ Finset.Icc 1 m, f k := by
  rw [show ∑ j : Fin m, f ((c + j : Fin m) + 1) = ∑ j : Fin m, f ((j : ℕ) + 1) from
    Equiv.sum_comp (Equiv.addLeft c) (fun j : Fin m => f ((j : ℕ) + 1)),
    Fin.sum_univ_eq_sum_range (fun j => f (j + 1)) m, Finset.range_eq_Ico,
    Finset.sum_Ico_add' f 0 m 1]
  rfl

theorem averaging {T : Type*} [Fintype T] (Γ : SimpleGraph T) (m : ℕ) (hm : 1 ≤ m)
    (χ : Sym2 T → Fin m) (B : Finset ℕ) (hTB : Fintype.card T ≤ B.card)
    (P : ℕ → Finset (Sym2 ℕ)) (hP : ∀ k, ∀ e ∈ P k, ¬ e.IsDiag ∧ ∀ p ∈ e, p ∈ B) :
    ∃ (σ : T → ℕ) (π : Fin m → ℕ),
      Function.Injective σ ∧ (∀ t, σ t ∈ B) ∧
      Function.Injective π ∧ (∀ c, π c ∈ Finset.Icc 1 m) ∧
      (Γ.edgeSet.ncard : ℝ) / m * (∑ k ∈ Finset.Icc 1 m, ((P k).card : ℝ)) / (B.card.choose 2) ≤
        ({e | e ∈ Γ.edgeSet ∧ e.map σ ∈ P (π (χ e))}.ncard : ℝ) := by
  classical
  have : NeZero m := ⟨by omega⟩
  obtain ⟨σ₀⟩ : Nonempty (T ↪ B) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using hTB
  let E : Finset (Sym2 T) := Γ.edgeFinset
  let cnt : Equiv.Perm B × Fin m → ℕ := fun x =>
    #{e ∈ E | (e.map (fun t => ((x.1 (σ₀ t) : B) : ℕ))) ∈ P ((χ e + x.2 : Fin m) + 1)}
  let N := Fintype.card (Equiv.Perm B)
  -- the total count
  have htot : (∑ x, cnt x) * B.card.choose 2 = #E * (∑ k ∈ Finset.Icc 1 m, #(P k)) * N := by
    have h1 : ∑ x, cnt x = ∑ e ∈ E, ∑ k ∈ Finset.Icc 1 m,
        #{τ : Equiv.Perm B | (e.map (fun t => ((τ (σ₀ t) : B) : ℕ))) ∈ P k} := by
      simp only [cnt, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact sum_shift m (χ e) (fun k => ∑ τ : Equiv.Perm B,
        if (e.map (fun t => ((τ (σ₀ t) : B) : ℕ))) ∈ P k then 1 else 0)
    have h2 : ∀ e ∈ E, ∀ k,
        #{τ : Equiv.Perm B | (e.map (fun t => ((τ (σ₀ t) : B) : ℕ))) ∈ P k} * B.card.choose 2 =
          #(P k) * N := by
      intro e he k
      have he' : ¬ (e.map σ₀).IsDiag := by
        rw [Sym2.isDiag_map σ₀.injective]
        exact Γ.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he)
      have h3 : #{τ : Equiv.Perm B | (e.map (fun t => ((τ (σ₀ t) : B) : ℕ))) ∈ P k} =
          ∑ f ∈ univ.filter (fun f : Sym2 B => f.map Subtype.val ∈ P k),
            #{τ : Equiv.Perm B | (e.map σ₀).map τ = f} := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun τ : Equiv.Perm B => (e.map σ₀).map τ)
          (t := univ.filter (fun f : Sym2 B => f.map Subtype.val ∈ P k))]
        · refine Finset.sum_congr rfl fun f hf => ?_
          congr 1
          ext τ
          simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp] at hf ⊢
          rintro rfl
          simpa [Sym2.map_map, Function.comp_def] using hf
        · intro τ hτ
          simpa [Sym2.map_map, Function.comp_def] using hτ
      have h4 : #(univ.filter (fun f : Sym2 B => f.map Subtype.val ∈ P k)) = #(P k) := by
        refine Finset.card_bij (fun f _ => f.map Subtype.val) ?_ ?_ ?_
        · intro f hf; exact (mem_filter.1 hf).2
        · intro f _ g _ h; exact Sym2.map.injective Subtype.val_injective h
        · intro f hf
          have hfB := (hP k f hf).2
          induction f using Sym2.ind with | _ a b =>
          refine ⟨s(⟨a, hfB a (by simp)⟩, ⟨b, hfB b (by simp)⟩), ?_, ?_⟩
          · simpa using hf
          · simp
      rw [h3, Finset.sum_mul, Finset.sum_congr rfl, Finset.sum_const, h4, smul_eq_mul]
      intro f hf
      have hf' : ¬ f.IsDiag := by
        have := (hP k _ (mem_filter.1 hf).2).1
        rwa [Sym2.isDiag_map Subtype.val_injective] at this
      have := card_perm_pair (e.map σ₀) f he' hf'
      rwa [Fintype.card_coe] at this
    rw [h1, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun e he => by
      rw [Finset.sum_mul, Finset.sum_congr rfl (fun k _ => h2 e he k), ← Finset.sum_mul])]
    rw [Finset.sum_const, smul_eq_mul, mul_assoc]
  have hNpos : 0 < N := Fintype.card_pos
  -- a pair at least as good as the average
  have hex : ∃ x, (#E : ℝ) / m * (∑ k ∈ Finset.Icc 1 m, ((P k).card : ℝ)) / (B.card.choose 2) ≤
      cnt x := by
    rcases Nat.eq_zero_or_pos (B.card.choose 2) with h0 | h0
    · refine ⟨(1, 0), ?_⟩
      rw [h0]; simp
    · by_contra hcon
      push Not at hcon
      have hlt := Finset.sum_lt_sum_of_nonempty (s := univ)
        ⟨((1, 0) : Equiv.Perm B × Fin m), mem_univ _⟩ (fun x _ => hcon x)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        at hlt
      have htot' : (∑ x, (cnt x : ℝ)) * (B.card.choose 2 : ℝ) =
          #E * (∑ k ∈ Finset.Icc 1 m, (#(P k) : ℝ)) * N := by exact_mod_cast htot
      have h0' : (0 : ℝ) < (B.card.choose 2 : ℝ) := by exact_mod_cast h0
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have := mul_lt_mul_of_pos_right hlt h0'
      rw [htot'] at this
      refine absurd this (not_lt.2 (le_of_eq ?_))
      push_cast
      field_simp
      simp only [N]
      ring
  obtain ⟨⟨τ, j⟩, hx⟩ := hex
  refine ⟨fun t => ((τ (σ₀ t) : B) : ℕ), fun c => ((c + j : Fin m) : ℕ) + 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t h
    exact σ₀.injective (τ.injective (Subtype.val_injective h))
  · intro t; exact (τ (σ₀ t)).2
  · intro c d h
    exact add_right_cancel (Fin.ext (Nat.succ_injective h))
  · intro c
    exact Finset.mem_Icc.2 ⟨Nat.succ_pos _, (c + j).2⟩
  · have hE : Γ.edgeSet.ncard = #E := by
      rw [Set.ncard_eq_toFinset_card']; rfl
    have hS : {e | e ∈ Γ.edgeSet ∧ e.map (fun t => ((τ (σ₀ t) : B) : ℕ)) ∈
        P (((χ e + j : Fin m) : ℕ) + 1)}.ncard = cnt (τ, j) := by
      simp only [cnt]
      rw [← Set.ncard_coe_finset]
      congr 1
      ext e
      simp [E]
    rw [hE, hS]; exact hx

end Erdos425.Aux
