module

public import Conway99.InvolutionOrbits

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

theorem two_dvd_sum_symm {n : ℕ} (f : Fin n → Fin n → ℤ) (hf : ∀ a b, f a b = f b a)
    (hd : ∀ a, f a a = 0) : (2 : ℤ) ∣ ∑ a, ∑ b, f a b := by
  have h1 : ∀ a b, f a b = (if a < b then f a b else 0) + (if b < a then f b a else 0) := by
    intro a b
    by_cases h₁ : a < b
    · have h₂ : ¬ b < a := fun h => lt_asymm h₁ h
      simp [h₁, h₂]
    · by_cases h₂ : b < a
      · simp [h₁, h₂, hf a b]
      · have h3 : a = b := le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)
        subst h3
        simp [hd]
  have h2 : ∑ a, ∑ b, f a b =
      ∑ a, ∑ b, (if a < b then f a b else 0) + ∑ a, ∑ b, (if b < a then f b a else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h1 a b
  have h3 : ∑ a, ∑ b, (if b < a then f b a else 0) = ∑ a, ∑ b, (if a < b then f a b else 0) :=
    Finset.sum_comm
  rw [h2, h3]
  exact ⟨_, (two_mul _).symm⟩

section SignedSum

variable {S : Fin 49 → Fin 49 → ℤ}

theorem SignedData.sum_sq_row (h : SignedData S) (a : Fin 49) : ∑ b, S a b ^ 2 = 12 - S a a := by
  have h1 := h.quad a a
  simp only [↓reduceIte] at h1
  have h2 : ∑ c, S a c * S c a = ∑ b, S a b ^ 2 :=
    Finset.sum_congr rfl fun c _ => by rw [h.symm c a]; ring
  linarith

theorem SignedData.sum_rows_sq (h : SignedData S) :
    ∑ a, (∑ b, S a b) ^ 2 + ∑ a, ∑ b, S a b = 588 := by
  have h1 : ∑ a, ∑ b, (∑ c, S a c * S c b + S a b) = 588 := by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h.quad a b]
    simp [Finset.sum_ite_eq]
  have h2 : ∑ a, ∑ b, ∑ c, S a c * S c b = ∑ c, (∑ b, S c b) ^ 2 := by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_mul_sum, sq]
    congr 1
    exact Finset.sum_congr rfl fun a _ => h.symm a c
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib, Finset.sum_add_distrib, h2] at h1
  exact h1

theorem SignedData.row_sum_eq (h : SignedData S) (a : Fin 49) :
    ∑ b, S a b = 12 - S a a - 2 * ∑ b, (if S a b = -1 then 1 else 0 : ℤ) := by
  have h1 : ∀ b, S a b = S a b ^ 2 - 2 * (if S a b = -1 then 1 else 0 : ℤ) := by
    intro b
    rcases h.entry a b with h2 | h2 | h2 <;> simp [h2]
  rw [Finset.mul_sum, ← h.sum_sq_row a, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => h1 b

theorem SignedData.row_sq_mod (h : SignedData S) (a : Fin 49) :
    (8 : ℤ) ∣ (∑ b, S a b) ^ 2 -
      (if S a a = -1 then 1 else 4 * ∑ b, (if S a b = -1 then 1 else 0 : ℤ)) := by
  rw [h.row_sum_eq a]
  generalize ∑ b, (if S a b = -1 then 1 else 0 : ℤ) = m
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m <;> rcases h.diag a with h2 | h2 <;>
    simp only [h2, ↓reduceIte, show ¬ ((0 : ℤ) = -1) by norm_num]
  · exact ⟨18 - 13 * k + 2 * k ^ 2, by ring⟩
  · exact ⟨21 - 13 * k + 2 * k ^ 2, by ring⟩
  · exact ⟨12 - 11 * k + 2 * k ^ 2, by ring⟩
  · exact ⟨15 - 11 * k + 2 * k ^ 2, by ring⟩

theorem SignedData.sum_neg_diag (h : SignedData S) : ∑ a, -S a a = 7 := by
  have h1 : ∀ a, -S a a = (if S a a = -1 then 1 else 0 : ℤ) := by
    intro a
    rcases h.diag a with h2 | h2 <;> simp [h2]
  rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.sum_filter, Finset.sum_const, h.card_diag]
  rfl

theorem SignedData.inner_mul (h : SignedData S) (b a : Fin 49) (hb : S b b = -1) :
    -S a a * S b a = if a = b then -1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp [hb]
  · rcases h.diag a with h2 | h2
    · simp [h2, hab]
    · simp [hab, h.special b a (Ne.symm hab) hb h2]

theorem SignedData.inner_gram (h : SignedData S) (b c : Fin 49) (hb : S b b = -1) :
    ∑ a, (1 + S a a) * (S b a * S a c) = if b = c then 12 else 0 := by
  have h1 := h.quad b c
  have h2 : ∑ a, -S a a * (S b a * S a c) = -S b c := by
    rw [Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, h.inner_mul b a hb]]
    simp [Finset.sum_ite_eq']
  have h3 : ∑ a, (1 + S a a) * (S b a * S a c) =
      ∑ a, S b a * S a c - ∑ a, -S a a * (S b a * S a c) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h4 : ∑ c_1, S b c_1 * S c_1 c = ∑ a, S b a * S a c := rfl
  rw [h3, h2]
  split_ifs at h1 ⊢ with hbc
  · subst hbc
    rw [hb] at h1
    linarith
  · have h5 := h.special b c (Ne.symm (Ne.symm hbc)) hb
    linarith

theorem SignedData.sum_mod_eight (h : SignedData S)
    (hcol : ∀ a, S a a = 0 → ∑ b, -S b b * S a b ^ 2 = 2) :
    (∑ a, ∑ b, S a b) % 8 = 1 := by
  set m : Fin 49 → Fin 49 → ℤ := fun a b => if S a b = -1 then 1 else 0 with hm
  set μ : Fin 49 → ℤ := fun a => ∑ b, -S b b * m a b with hμ
  have hrow : ∀ a, S a a = 0 → ∑ b, -S b b * S a b = 2 - 2 * μ a := by
    intro a ha
    have h1 : ∀ b, -S b b * S a b = -S b b * S a b ^ 2 - 2 * (-S b b * m a b) := by
      intro b
      rcases h.entry a b with h2 | h2 | h2 <;> simp [hm, h2]
      ring
    rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_sub_distrib, ← Finset.mul_sum, hcol a ha]
  have hsq : ∑ a, (1 + S a a) * (∑ b, -S b b * S a b) ^ 2 = 84 := by
    have h1 : ∀ a, (∑ b, -S b b * S a b) ^ 2 =
        ∑ b, ∑ c, -S b b * -S c c * (S b a * S a c) := by
      intro a
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [h.symm a b]
      ring
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
    have h2 : ∀ b c, ∑ a, (1 + S a a) * (-S b b * -S c c * (S b a * S a c)) =
        -S b b * (if b = c then 12 else 0) := by
      intro b c
      have h3 : ∀ a, (1 + S a a) * (-S b b * -S c c * (S b a * S a c)) =
          (-S b b * -S c c) * ((1 + S a a) * (S b a * S a c)) := fun a => by ring
      rw [Finset.sum_congr rfl fun a _ => h3 a, ← Finset.mul_sum]
      rcases h.diag b with hb | hb
      · simp [hb]
      · rw [h.inner_gram b c hb]
        split_ifs with hbc
        · subst hbc
          rw [hb]
          ring
        · ring
    simp only [h2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_mul, h.sum_neg_diag]
    norm_num
  have hdiag : ∑ a, (1 + S a a) = 42 := by
    have h1 := h.sum_neg_diag
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_neg_distrib] at h1
    push_cast
    linarith
  have hsq2 : ∑ a, (1 + S a a) * (1 - μ a) ^ 2 = 21 := by
    have h1 : ∀ a, (1 + S a a) * (∑ b, -S b b * S a b) ^ 2 = 4 * ((1 + S a a) * (1 - μ a) ^ 2) := by
      intro a
      rcases h.diag a with ha | ha
      · rw [hrow a ha, ha]
        ring
      · rw [ha]
        ring
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.mul_sum] at hsq
    linarith
  have hodd : (2 : ℤ) ∣ ∑ a, (1 + S a a) * μ a - 1 := by
    have h1 : (2 : ℤ) ∣ ∑ a, ((1 + S a a) * (1 - μ a) ^ 2 - (1 + S a a) * (1 + μ a)) := by
      refine Finset.dvd_sum fun a _ => ?_
      obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (μ a) <;> rw [hk]
      · exact ⟨(1 + S a a) * (2 * k ^ 2 - 3 * k), by ring⟩
      · exact ⟨(1 + S a a) * (2 * k ^ 2 - k - 1), by ring⟩
    rw [Finset.sum_sub_distrib, hsq2] at h1
    have h2 : ∑ a, (1 + S a a) * (1 + μ a) = 42 + ∑ a, (1 + S a a) * μ a := by
      rw [← hdiag, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h2] at h1
    obtain ⟨t, ht⟩ := h1
    exact ⟨-t - 11, by linarith⟩
  have hsplit : ∑ a, (1 + S a a) * ∑ b, m a b =
      ∑ a, ∑ b, (1 + S a a) * (1 + S b b) * m a b + ∑ a, (1 + S a a) * μ a := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hμ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have heven : (2 : ℤ) ∣ ∑ a, ∑ b, (1 + S a a) * (1 + S b b) * m a b := by
    refine two_dvd_sum_symm _ (fun a b => ?_) (fun a => ?_)
    · simp only [hm, h.symm a b]
      ring
    · rcases h.diag a with ha | ha <;> simp [hm, ha]
  have hf : ∀ a, (if S a a = -1 then 1 else 4 * ∑ b, m a b) = -S a a + 4 * ((1 + S a a) * ∑ b, m a b) := by
    intro a
    rcases h.diag a with ha | ha <;> simp [ha]
  have hmod : (8 : ℤ) ∣ ∑ a, (∑ b, S a b) ^ 2 - ∑ a, (if S a a = -1 then 1 else 4 * ∑ b, m a b) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun a _ => h.row_sq_mod a
  rw [Finset.sum_congr rfl fun a _ => hf a, Finset.sum_add_distrib, h.sum_neg_diag, ← Finset.mul_sum,
    hsplit] at hmod
  have htot := h.sum_rows_sq
  obtain ⟨p, hp⟩ := heven
  obtain ⟨q, hq⟩ := hodd
  obtain ⟨t, ht⟩ := hmod
  omega

theorem InvolutionData.signed_column {P X : Fin 49 → Fin 49 → ℕ} {r : Fin 49 → ℕ}
    (h : InvolutionData P X r) (a : Fin 49) (ha : (P a a : ℤ) - X a a = 0) :
    ∑ b, -((P b b : ℤ) - X b b) * ((P a b : ℤ) - X a b) ^ 2 = 2 := by
  have hra : r a = 0 := by
    have := h.diagP a
    have := h.diagX a
    omega
  have hzero : ∀ b, r b = 1 → P a b * X a b = 0 := by
    intro b hb
    have h1 := h.quadX b b
    rw [h.diagX b, hb] at h1
    have h2 : ∑ c, (P b c * X c b + X b c * P c b) = 0 := by omega
    have h3 := (Finset.sum_eq_zero_iff.mp h2) a (Finset.mem_univ a)
    rw [h.symmP b a, h.symmX b a] at h3
    have h4 : P a b * X a b ≤ P a b * X a b + X a b * P a b := Nat.le_add_right _ _
    omega
  have hterm : ∀ b, -((P b b : ℤ) - X b b) * ((P a b : ℤ) - X a b) ^ 2 =
      ((r b * P b a + r b * X b a : ℕ) : ℤ) := by
    intro b
    have h1 := h.diagP b
    have h2 := h.diagX b
    have h3 := h.ler b
    rw [h1, h2, h.symmP b a, h.symmX b a]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with h4 | h4
    · simp [h4]
    · have h5 := hzero b h4
      have h6 := h.leP a b
      have h7 := h.leX a b
      rw [h4]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h6 with h8 | h8 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h7 with h9 | h9 <;> simp_all
  rw [Finset.sum_congr rfl fun b _ => hterm b]
  have h1 := h.cross a
  rw [hra, add_zero] at h1
  rw [← Nat.cast_sum, h1]
  rfl

theorem InvolutionData.signed_sum_mod {P X : Fin 49 → Fin 49 → ℕ} {r : Fin 49 → ℕ}
    (h : InvolutionData P X r) : (∑ a, ∑ b, ((P a b : ℤ) - X a b)) % 8 = 1 :=
  h.signedData.sum_mod_eight fun a ha => h.signed_column a ha

end SignedSum

end Conway99
