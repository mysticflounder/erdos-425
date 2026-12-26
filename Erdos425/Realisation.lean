import Mathlib

/-! # Erdős 425: the integer realisation (proof.md, Section 4, Lemma 3) -/

namespace Erdos425.Aux

open Finset

/-- Property (MS) for the multipliers `1, 2, 3`. -/
theorem mult_split {k₁ k₂ k₃ k₄ : ℕ} (h₁ : k₁ ∈ Icc 1 3) (h₂ : k₂ ∈ Icc 1 3) (h₃ : k₃ ∈ Icc 1 3)
    (h₄ : k₄ ∈ Icc 1 3) (h : k₁ * k₂ = k₃ * k₄) :
    (k₁ = k₃ ∧ k₂ = k₄) ∨ (k₁ = k₄ ∧ k₂ = k₃) := by
  have key : ∀ k₁ ∈ Icc 1 3, ∀ k₂ ∈ Icc 1 3, ∀ k₃ ∈ Icc 1 3, ∀ k₄ ∈ Icc 1 3,
    k₁ * k₂ = k₃ * k₄ → (k₁ = k₃ ∧ k₂ = k₄) ∨ (k₁ = k₄ ∧ k₂ = k₃) := by decide
  exact key _ h₁ _ h₂ _ h₃ _ h₄ h

/-- `R p q k` abstracts "`{p, q}` is an edge of some band graph and its multiplier is `k`". -/
structure Rel (R : ℕ → ℕ → ℕ → Prop) (U : Set ℕ) : Prop where
  symm : ∀ {p q k}, R p q k → R q p k
  func : ∀ {p q k k'}, R p q k → R p q k' → k = k'
  mem : ∀ {p q k}, R p q k → p ∈ U
  mult : ∀ {p q k}, R p q k → k ∈ Icc 1 3
  mc : ∀ {x y z w k l}, x ≠ y → R x z k → R y z k → R x w l → R y w l → z = w
  prime : ∀ {p}, p ∈ U → p.Prime
  gt : ∀ {p}, p ∈ U → 3 < p

variable {R : ℕ → ℕ → ℕ → Prop} {U : Set ℕ}

theorem pair_eq {a b c d : ℕ} (h : ({a, b} : Multiset ℕ) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Multiset ℕ) := by rw [← h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · simp only [Multiset.insert_eq_cons, Multiset.cons_inj_right, Multiset.singleton_inj] at h
    exact Or.inl ⟨rfl, h⟩
  · rw [Multiset.pair_comm c a] at h
    simp only [Multiset.insert_eq_cons, Multiset.cons_inj_right, Multiset.singleton_inj] at h
    exact Or.inr ⟨rfl, h⟩

theorem pair_to_sym {p q p' q' : ℕ} (h : ({p, q} : Multiset ℕ) = {p', q'}) :
    s(p, q) = s(p', q') := Sym2.eq_iff.2 (pair_eq h)

theorem pair_add (p q r s : ℕ) : ({p, q} + {r, s} : Multiset ℕ) = {p, q, r, s} := by
  simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

/-- Pairs of edges `{p,q}, {r,s}` and `{p,r}, {q,s}`. -/
theorem core₀ (hR : Rel R U) {p q r s k₁ k₂ k₃ k₄ : ℕ}
    (h₁ : R p q k₁) (h₂ : R r s k₂) (h₃ : R p r k₃) (h₄ : R q s k₄) (hk : k₁ * k₂ = k₃ * k₄) :
    q = r ∨ p = s := by
  rcases mult_split (hR.mult h₁) (hR.mult h₂) (hR.mult h₃) (hR.mult h₄) hk with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases h : q = r
    · exact Or.inl h
    · exact Or.inr (hR.mc h (hR.symm h₁) (hR.symm h₃) h₄ h₂)
  · by_cases h : p = s
    · exact Or.inr h
    · exact Or.inl (hR.mc h h₁ (hR.symm h₄) h₃ (hR.symm h₂))

/-- The conclusion of the matching argument. -/
def Same (p q r s p' q' r' s' : ℕ) : Prop :=
  (s(p, q) = s(p', q') ∧ s(r, s) = s(r', s')) ∨ (s(p, q) = s(r', s') ∧ s(r, s) = s(p', q'))

theorem core₁ (hR : Rel R U) {p q r s q' r' s' k₁ k₂ k₃ k₄ : ℕ}
    (h₁ : R p q k₁) (h₂ : R r s k₂) (h₃ : R p q' k₃) (h₄ : R r' s' k₄) (hk : k₁ * k₂ = k₃ * k₄)
    (hm : ({q, r, s} : Multiset ℕ) = {q', r', s'}) : Same p q r s p q' r' s' := by
  by_cases hq : q = q'
  · subst hq
    left
    simp only [Multiset.insert_eq_cons, Multiset.cons_inj_right] at hm
    exact ⟨rfl, pair_to_sym hm⟩
  · have key : ∀ {r' s'}, R r' s' k₄ → ({q, r, s} : Multiset ℕ) = {q', r', s'} → q = r' →
        Same p q r s p q' r' s' := by
      intro r' s' h₄ hm hqr
      subst hqr
      rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.insert_eq_cons q',
        Multiset.insert_eq_cons q, Multiset.cons_swap q' q, Multiset.cons_inj_right] at hm
      have hm' := pair_eq hm
      rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases core₀ hR h₁ h₂ h₃ h₄ hk with h | h
        · exact absurd h hq
        · subst h; right; exact ⟨Sym2.eq_swap, Sym2.eq_swap⟩
      · rcases core₀ hR h₁ (hR.symm h₂) h₃ h₄ hk with h | h
        · exact absurd h hq
        · subst h; right; exact ⟨Sym2.eq_swap, rfl⟩
    have hqm : q ∈ ({q', r', s'} : Multiset ℕ) := by rw [← hm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hqm
    rcases hqm with h | h | h
    · exact absurd h hq
    · exact key h₄ hm h
    · have := key (hR.symm h₄) (by rw [hm]; congr 1; exact Multiset.pair_comm _ _) h
      unfold Same at this ⊢
      rwa [Sym2.eq_swap (a := s') (b := r')] at this

theorem core (hR : Rel R U) {p q r s p' q' r' s' k₁ k₂ k₃ k₄ : ℕ}
    (h₁ : R p q k₁) (h₂ : R r s k₂) (h₃ : R p' q' k₃) (h₄ : R r' s' k₄) (hk : k₁ * k₂ = k₃ * k₄)
    (hm : ({p, q} + {r, s} : Multiset ℕ) = {p', q'} + {r', s'}) : Same p q r s p' q' r' s' := by
  have hm1 : (p ::ₘ {q, r, s} : Multiset ℕ) = {p', q', r', s'} := by
    rw [pair_add, pair_add] at hm; exact hm
  have hpm : p ∈ ({p', q', r', s'} : Multiset ℕ) := by rw [← hm1]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hpm
  rcases hpm with rfl | rfl | rfl | rfl
  · exact core₁ hR h₁ h₂ h₃ h₄ hk ((Multiset.cons_inj_right p).1 hm1)
  · have := core₁ hR h₁ h₂ (hR.symm h₃) h₄ hk (by
      apply (Multiset.cons_inj_right p).1
      rw [hm1]; exact Multiset.cons_swap _ _ _)
    unfold Same at this ⊢
    rwa [Sym2.eq_swap (a := p) (b := p')] at this
  · have := core₁ hR h₁ h₂ h₄ h₃ (by rw [hk, mul_comm]) (by
      apply (Multiset.cons_inj_right p).1
      rw [hm1]
      have : ({p', q'} + {p, s'} : Multiset ℕ) = {p, s'} + {p', q'} := add_comm _ _
      rw [pair_add, pair_add] at this
      exact this)
    unfold Same at this ⊢
    exact this.symm
  · have := core₁ hR h₁ h₂ (hR.symm h₄) h₃ (by rw [hk, mul_comm]) (by
      apply (Multiset.cons_inj_right p).1
      rw [hm1]
      have : ({p', q'} + {r', p} : Multiset ℕ) = {p, r'} + {p', q'} := by
        rw [add_comm, Multiset.pair_comm]
      rw [pair_add, pair_add] at this
      exact this)
    unfold Same at this ⊢
    rw [Sym2.eq_swap (a := p) (b := r')] at this
    exact this.symm

open Classical in
/-- The multiset of prime factors that lie in the bands. -/
noncomputable def bandPart (U : Set ℕ) (a : ℕ) : Multiset ℕ :=
  (a.primeFactorsList : Multiset ℕ).filter (· ∈ U)

theorem bandPart_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bandPart U (a * b) = bandPart U a + bandPart U b := by
  classical
  rw [bandPart, bandPart, bandPart, ← Multiset.filter_add, Multiset.coe_add]
  congr 1
  exact Multiset.coe_eq_coe.2 (Nat.perm_primeFactorsList_mul ha hb)

theorem bandPart_prime_mem {p : ℕ} (hp : p.Prime) (h : p ∈ U) : bandPart U p = {p} := by
  classical
  rw [bandPart, Nat.primeFactorsList_prime hp]
  simp [Multiset.filter_singleton, h]

theorem bandPart_prime_notMem {p : ℕ} (hp : p.Prime) (h : p ∉ U) : bandPart U p = 0 := by
  classical
  rw [bandPart, Nat.primeFactorsList_prime hp]
  simp [Multiset.filter_singleton, h]

theorem bandPart_mult (hR : Rel R U) {k : ℕ} (hk : k ∈ Icc 1 3) : bandPart U k = 0 := by
  classical
  rw [bandPart, Multiset.filter_eq_nil]
  intro p hp hpU
  have h1 := Nat.le_of_mem_primeFactorsList (Multiset.mem_coe.1 hp)
  have h2 := hR.gt hpU
  rw [mem_Icc] at hk
  omega

theorem bandPart_edge (hR : Rel R U) {p q k : ℕ} (h : R p q k) :
    bandPart U (k * (p * q)) = {p, q} := by
  have hp := hR.mem h
  have hq := hR.mem (hR.symm h)
  have hk := hR.mult h
  have hk0 : k ≠ 0 := by rw [mem_Icc] at hk; omega
  have hp0 := (hR.prime hp).ne_zero
  have hq0 := (hR.prime hq).ne_zero
  rw [bandPart_mul hk0 (mul_ne_zero hp0 hq0), bandPart_mul hp0 hq0, bandPart_mult hR hk,
    bandPart_prime_mem (hR.prime hp) hp, bandPart_prime_mem (hR.prime hq) hq, zero_add]
  rfl

theorem edge_pos (hR : Rel R U) {p q k : ℕ} (h : R p q k) : 0 < k * (p * q) := by
  have hk := hR.mult h
  rw [mem_Icc] at hk
  exact Nat.mul_pos hk.1 (Nat.mul_pos (hR.prime (hR.mem h)).pos (hR.prime (hR.mem (hR.symm h))).pos)

/-- The band part determines an edge element. -/
theorem edge_eq (hR : Rel R U) {p q k p' q' k' : ℕ} (h : R p q k) (h' : R p' q' k')
    (he : s(p, q) = s(p', q')) : k = k' ∧ k * (p * q) = k' * (p' * q') := by
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := hR.func h h'; subst this; exact ⟨rfl, rfl⟩
  · have := hR.func h (hR.symm h'); subst this; exact ⟨rfl, by ring⟩

/-- An element of the set: a prime outside the bands, or an edge element. -/
def IsElt (R : ℕ → ℕ → ℕ → Prop) (U : Set ℕ) (a : ℕ) : Prop :=
  (a.Prime ∧ a ∉ U) ∨ ∃ p q k, R p q k ∧ a = k * (p * q)

theorem edge_prime (hR : Rel R U) {a b c d : ℕ} (ha : ∃ p q k, R p q k ∧ a = k * (p * q))
    (hb : b.Prime ∧ b ∉ U) (hc : ∃ p q k, R p q k ∧ c = k * (p * q)) (hd : d.Prime ∧ d ∉ U)
    (h : a * b = c * d) : a = c ∧ b = d := by
  obtain ⟨p, q, k, hr, rfl⟩ := ha
  obtain ⟨p', q', k', hr', rfl⟩ := hc
  have hv := congrArg (bandPart U) h
  rw [bandPart_mul (edge_pos hR hr).ne' hb.1.ne_zero,
    bandPart_mul (edge_pos hR hr').ne' hd.1.ne_zero, bandPart_edge hR hr, bandPart_edge hR hr',
    bandPart_prime_notMem hb.1 hb.2, bandPart_prime_notMem hd.1 hd.2, add_zero, add_zero] at hv
  have := (edge_eq hR hr hr' (pair_to_sym hv)).2
  refine ⟨this, ?_⟩
  rw [this] at h
  exact Nat.eq_of_mul_eq_mul_left (edge_pos hR hr') h

theorem elt_products (hR : Rel R U) {a b c d : ℕ} (ha : IsElt R U a) (hb : IsElt R U b)
    (hc : IsElt R U c) (hd : IsElt R U d) (h : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hcard : ∀ x, IsElt R U x → x ≠ 0 := by
    rintro x (⟨h, -⟩ | ⟨p, q, k, hr, rfl⟩)
    · exact h.ne_zero
    · exact (edge_pos hR hr).ne'
  have hv := congrArg (bandPart U) h
  rw [bandPart_mul (hcard a ha) (hcard b hb), bandPart_mul (hcard c hc) (hcard d hd)] at hv
  have h2 : ∀ x, (∃ p q k, R p q k ∧ x = k * (p * q)) → (bandPart U x).card = 2 := by
    rintro x ⟨p, q, k, hr, rfl⟩
    rw [bandPart_edge hR hr]; rfl
  have h0 : ∀ x, (x.Prime ∧ x ∉ U) → (bandPart U x).card = 0 := by
    rintro x ⟨hx, hxU⟩
    rw [bandPart_prime_notMem hx hxU]; rfl
  have hvc := congrArg Multiset.card hv
  rw [Multiset.card_add, Multiset.card_add] at hvc
  have hcase : ∀ x, IsElt R U x → ((x.Prime ∧ x ∉ U) ∧ (bandPart U x).card = 0) ∨
      ((∃ p q k, R p q k ∧ x = k * (p * q)) ∧ (bandPart U x).card = 2) := by
    rintro x (h | h)
    · exact Or.inl ⟨h, h0 x h⟩
    · exact Or.inr ⟨h, h2 x h⟩
  rcases hcase a ha with ⟨ha, ca⟩ | ⟨ha, ca⟩ <;> rcases hcase b hb with ⟨hb, cb⟩ | ⟨hb, cb⟩ <;>
    rcases hcase c hc with ⟨hc, cc⟩ | ⟨hc, cc⟩ <;> rcases hcase d hd with ⟨hd, cd⟩ | ⟨hd, cd⟩ <;>
    rw [ca, cb, cc, cd] at hvc <;>
    first
    | (exfalso; omega)
    | clear hvc
  · -- four primes
    have hac : a ∣ c * d := ⟨b, h.symm⟩
    rcases (Nat.Prime.dvd_mul ha.1).1 hac with h' | h'
    · have := (Nat.prime_dvd_prime_iff_eq ha.1 hc.1).1 h'
      subst this
      exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left ha.1.pos h⟩
    · have := (Nat.prime_dvd_prime_iff_eq ha.1 hd.1).1 h'
      subst this
      exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left ha.1.pos (by rw [h, mul_comm])⟩
  · obtain ⟨h1, h2⟩ := edge_prime hR hb ha hd hc (by rw [mul_comm, h, mul_comm])
    exact Or.inl ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := edge_prime hR hb ha hc hd (by rw [mul_comm, h])
    exact Or.inr ⟨h2, h1⟩
  · exact Or.inr (edge_prime hR ha hb hd hc (by rw [h, mul_comm]))
  · exact Or.inl (edge_prime hR ha hb hc hd h)
  · obtain ⟨p, q, k₁, r1, rfl⟩ := ha
    obtain ⟨r, s, k₂, r2, rfl⟩ := hb
    obtain ⟨p', q', k₃, r3, rfl⟩ := hc
    obtain ⟨r', s', k₄, r4, rfl⟩ := hd
    rw [bandPart_edge hR r1, bandPart_edge hR r2, bandPart_edge hR r3, bandPart_edge hR r4] at hv
    have hprod := congrArg Multiset.prod hv
    simp only [Multiset.prod_add, Multiset.insert_eq_cons, Multiset.prod_cons,
      Multiset.prod_singleton] at hprod
    have hpos : 0 < p' * q' * (r' * s') := by
      have := fun {x y k} (h : R x y k) => (hR.prime (hR.mem h)).pos
      exact Nat.mul_pos (Nat.mul_pos (this r3) (this (hR.symm r3)))
        (Nat.mul_pos (this r4) (this (hR.symm r4)))
    have hk : k₁ * k₂ = k₃ * k₄ := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc k₁ * k₂ * (p' * q' * (r' * s')) = k₁ * k₂ * (p * q * (r * s)) := by rw [hprod]
        _ = k₁ * (p * q) * (k₂ * (r * s)) := by ring
        _ = _ := by rw [h]; ring
    rcases core hR r1 r2 r3 r4 hk hv with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨(edge_eq hR r1 r3 e1).2, (edge_eq hR r2 r4 e2).2⟩
    · exact Or.inr ⟨(edge_eq hR r1 r4 e1).2, (edge_eq hR r2 r3 e2).2⟩

open Classical in
theorem realisation_spec {ι : Type*} [Fintype ι] (n : ℕ) (B : ι → Finset ℕ)
    (hB : ∀ i, ∀ p ∈ B i, p.Prime ∧ 3 < p) (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (m : ι → ℕ) (hm : ∀ i, m i ∈ Finset.Icc 1 3)
    (Γ : ι → SimpleGraph ℕ) (hΓ : ∀ i p p', (Γ i).Adj p p' → p ∈ B i ∧ p' ∈ B i)
    (χ : ∀ i, Sym2 ℕ → Fin (m i))
    (hMC : ∀ i, ∀ x y, x ≠ y → ∀ z w,
      (Γ i).Adj x z → (Γ i).Adj y z → χ i s(x, z) = χ i s(y, z) →
      (Γ i).Adj x w → (Γ i).Adj y w → χ i s(x, w) = χ i s(y, w) → z = w)
    (π : ∀ i, Fin (m i) → ℕ) (hπ : ∀ i, Function.Injective (π i))
    (hπK : ∀ i c, π i c ∈ Finset.Icc 1 (m i))
    (E : ι → Finset (Sym2 ℕ)) (hE : ∀ i, ∀ e ∈ E i, e ∈ (Γ i).edgeSet)
    (hEn : ∀ i, ∀ e ∈ E i, π i (χ i e) * e.mul ≤ n)
    (A : Finset ℕ) (hA : A = ((Finset.Icc 1 n).filter fun p => p.Prime ∧ ∀ i, p ∉ B i) ∪
      Finset.univ.biUnion fun i => (E i).image fun e => π i (χ i e) * e.mul) :
    A ⊆ Finset.Icc 1 n ∧
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a < b → c < d → a * b = c * d → a = c ∧ b = d) ∧
    A.card + ∑ i, (B i ∩ Finset.Icc 1 n).card = Nat.primeCounting n + ∑ i, (E i).card := by
  let R : ℕ → ℕ → ℕ → Prop := fun p q k => ∃ i, (Γ i).Adj p q ∧ k = π i (χ i s(p, q))
  let U : Set ℕ := {p | ∃ i, p ∈ B i}
  have huniq : ∀ {i j p}, p ∈ B i → p ∈ B j → i = j := by
    intro i j p hi hj
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj hne) hi hj
  have hR : Rel R U :=
    { symm := by
        rintro p q k ⟨i, h, rfl⟩
        exact ⟨i, h.symm, by rw [Sym2.eq_swap]⟩
      func := by
        rintro p q k k' ⟨i, h, rfl⟩ ⟨j, h', rfl⟩
        obtain rfl := huniq (hΓ i _ _ h).1 (hΓ j _ _ h').1
        rfl
      mem := by
        rintro p q k ⟨i, h, rfl⟩
        exact ⟨i, (hΓ i _ _ h).1⟩
      mult := by
        rintro p q k ⟨i, h, rfl⟩
        have h1 := hπK i (χ i s(p, q))
        have h2 := hm i
        rw [mem_Icc] at h1 h2 ⊢
        omega
      mc := by
        rintro x y z w k l hxy ⟨i, h1, e1⟩ ⟨j, h2, e2⟩ ⟨i', h3, e3⟩ ⟨j', h4, e4⟩
        obtain rfl := huniq (hΓ i _ _ h1).2 (hΓ j _ _ h2).2
        obtain rfl := huniq (hΓ i _ _ h1).1 (hΓ i' _ _ h3).1
        obtain rfl := huniq (hΓ i _ _ h2).1 (hΓ j' _ _ h4).1
        exact hMC i x y hxy z w h1 h2 (hπ i (e1.symm.trans e2)) h3 h4 (hπ i (e3.symm.trans e4))
      prime := by rintro p ⟨i, h⟩; exact (hB i p h).1
      gt := by rintro p ⟨i, h⟩; exact (hB i p h).2 }
  have hedge : ∀ i, ∀ e ∈ E i, ∃ p q, e = s(p, q) ∧ (Γ i).Adj p q ∧
      R p q (π i (χ i e)) ∧ π i (χ i e) * e.mul = π i (χ i e) * (p * q) := by
    intro i e he
    have h1 := hE i e he
    induction e using Sym2.ind with | _ p q =>
    exact ⟨p, q, rfl, h1, ⟨i, h1, rfl⟩, rfl⟩
  have hmem : ∀ a ∈ A, IsElt R U a := by
    intro a ha
    rw [hA] at ha
    simp only [mem_union, mem_filter, mem_biUnion, mem_univ, true_and, mem_image] at ha
    rcases ha with ⟨-, hp, hU⟩ | ⟨i, e, he, rfl⟩
    · exact Or.inl ⟨hp, fun ⟨i, hi⟩ => hU i hi⟩
    · obtain ⟨p, q, -, -, hr, h⟩ := hedge i e he
      exact Or.inr ⟨p, q, _, hr, h⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have hpos : 0 < a := by
      rcases hmem a ha with ⟨h, -⟩ | ⟨p, q, k, hr, rfl⟩
      · exact h.pos
      · exact edge_pos hR hr
    rw [hA] at ha
    simp only [mem_union, mem_filter, mem_biUnion, mem_univ, true_and, mem_image] at ha
    rcases ha with ⟨h, -⟩ | ⟨i, e, he, rfl⟩
    · exact h
    · exact mem_Icc.2 ⟨hpos, hEn i e he⟩
  · intro a ha b hb c hc d hd hab hcd h
    rcases elt_products hR (hmem a ha) (hmem b hb) (hmem c hc) (hmem d hd) h with h | ⟨h1, h2⟩
    · exact h
    · omega
  · have hd1 : Disjoint ((Finset.Icc 1 n).filter fun p => p.Prime ∧ ∀ i, p ∉ B i)
        (Finset.univ.biUnion fun i => (E i).image fun e => π i (χ i e) * e.mul) := by
      rw [Finset.disjoint_left]
      intro a ha ha'
      simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_image] at ha ha'
      obtain ⟨-, hp, hU⟩ := ha
      obtain ⟨i, e, he, rfl⟩ := ha'
      obtain ⟨p, q, -, -, hr, h⟩ := hedge i e he
      have h1 := bandPart_prime_notMem (U := U) hp (fun ⟨i, hi⟩ => hU i hi)
      rw [h, bandPart_edge hR hr] at h1
      exact absurd (congrArg Multiset.card h1) (by simp)
    have hedgeinj : ∀ i, ∀ e ∈ E i, ∀ j, ∀ f ∈ E j,
        π i (χ i e) * e.mul = π j (χ j f) * f.mul → i = j ∧ e = f := by
      intro i e he j f hf h
      obtain ⟨p, q, e1, a1, hr, h1⟩ := hedge i e he
      obtain ⟨p', q', e2, a2, hr', h2⟩ := hedge j f hf
      have hv := congrArg (bandPart U) h
      rw [h1, h2, bandPart_edge hR hr, bandPart_edge hR hr'] at hv
      have hs := pair_to_sym hv
      refine ⟨?_, by rw [e1, e2, hs]⟩
      have : p ∈ B j := by
        rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hΓ j _ _ a2).1
        · exact (hΓ j _ _ a2).2
      exact huniq (hΓ i _ _ a1).1 this
    have hc2 : (Finset.univ.biUnion fun i => (E i).image fun e => π i (χ i e) * e.mul).card =
        ∑ i, (E i).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injOn ?_
        intro e he f hf h
        exact (hedgeinj i e he i f hf h).2
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a ha ha'
        simp only [mem_image] at ha ha'
        obtain ⟨e, he, rfl⟩ := ha
        obtain ⟨f, hf, h⟩ := ha'
        exact hij (hedgeinj j f hf i e he h).1.symm
    have hc3 : ((Finset.Icc 1 n).filter fun p => p.Prime ∧ ∀ i, p ∉ B i).card +
        ∑ i, (B i ∩ Finset.Icc 1 n).card = Nat.primeCounting n := by
      have h1 : Nat.primeCounting n = ((Finset.Icc 1 n).filter Nat.Prime).card := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
        congr 1
        ext p
        simp only [mem_filter, mem_range, mem_Icc]
        constructor
        · rintro ⟨h, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩
        · rintro ⟨h, hp⟩; exact ⟨by omega, hp⟩
      have h2 : (Finset.univ.biUnion fun i => B i ∩ Finset.Icc 1 n).card =
          ∑ i, (B i ∩ Finset.Icc 1 n).card := by
        rw [Finset.card_biUnion]
        intro i _ j _ hij
        exact (hdisj hij).mono inter_subset_left inter_subset_left
      rw [← h2, h1, ← Finset.card_union_of_disjoint]
      · congr 1
        ext p
        simp only [mem_union, mem_filter, mem_biUnion, mem_univ, true_and, mem_inter]
        constructor
        · rintro (⟨h, hp, -⟩ | ⟨i, hi, h⟩)
          · exact ⟨h, hp⟩
          · exact ⟨h, (hB i p hi).1⟩
        · rintro ⟨h, hp⟩
          by_cases hU : ∃ i, p ∈ B i
          · obtain ⟨i, hi⟩ := hU
            exact Or.inr ⟨i, hi, h⟩
          · push Not at hU
            exact Or.inl ⟨h, hp, hU⟩
      · rw [Finset.disjoint_left]
        intro p hp hp'
        simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_inter] at hp hp'
        obtain ⟨i, hi, -⟩ := hp'
        exact hp.2.2 i hi
    rw [hA, Finset.card_union_of_disjoint hd1, hc2, ← hc3]
    ring

end Erdos425.Aux
