module

public import Conway99.GramSort
public import Conway99.NineOrbits
public import Conway99.NineSpec

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace NineGram

open GramSearch

structure OrbitData (R : Fin 11 → Fin 11 → ℕ) : Prop where
  symm : ∀ s t, R s t = R t s
  row : ∀ s, ∑ t, R s t = 14
  quad : ∀ s t, ∑ k, R s k * R t k + R s t = if s = t then 30 else 18
  diag : ∀ s, R s s = 0 ∨ R s s = 2
  trace : ∑ s, R s s = 16

def Rm (R : Fin 11 → Fin 11 → ℕ) : Matrix (Fin 11) (Fin 11) ℤ := fun s t => (R s t : ℤ)

def Jm : Matrix (Fin 11) (Fin 11) ℤ := fun _ _ => 1

def gram (R : Fin 11 → Fin 11 → ℕ) : Matrix (Fin 11) (Fin 11) ℤ :=
  (3 : ℤ) • (1 : Matrix (Fin 11) (Fin 11) ℤ) + Jm - Rm R

def τ9 (R : Fin 11 → Fin 11 → ℕ) (s : Fin 11) : ℕ := if R s s = 0 then 0 else 1

section Products

variable {R : Fin 11 → Fin 11 → ℕ}

theorem gram_apply (R : Fin 11 → Fin 11 → ℕ) (s t : Fin 11) :
    gram R s t = (if s = t then 3 else 0) + 1 - (R s t : ℤ) := by
  simp only [gram, Rm, Jm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_one, mul_ite, mul_zero]

theorem OrbitData.RR (h : OrbitData R) :
    Rm R * Rm R = (12 : ℤ) • (1 : Matrix (Fin 11) (Fin 11) ℤ) + (18 : ℤ) • Jm - Rm R := by
  ext s t
  have hq : (∑ k, (R s k : ℤ) * (R t k : ℤ)) + (R s t : ℤ) = if s = t then 30 else 18 := by
    have := h.quad s t
    split_ifs at this ⊢ <;> exact_mod_cast this
  have hs : ∀ k, (R s k : ℤ) * (R k t : ℤ) = (R s k : ℤ) * (R t k : ℤ) := fun k => by
    rw [h.symm k t]
  simp only [Matrix.mul_apply, Rm, Jm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun k _ => hs k]
  split_ifs at hq ⊢ <;> linarith

theorem OrbitData.row_int (h : OrbitData R) (t : Fin 11) : ∑ s, (R t s : ℤ) = 14 := by
  have := h.row t
  exact_mod_cast this

theorem OrbitData.RJ (h : OrbitData R) : Rm R * Jm = (14 : ℤ) • Jm := by
  ext s t
  simp only [Matrix.mul_apply, Rm, Jm, mul_one, Matrix.smul_apply, smul_eq_mul]
  exact h.row_int s

theorem OrbitData.JR (h : OrbitData R) : Jm * Rm R = (14 : ℤ) • Jm := by
  ext s t
  simp only [Matrix.mul_apply, Rm, Jm, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul]
  have := h.row_int t
  rw [Finset.sum_congr rfl fun k _ => by rw [h.symm t k]] at this
  exact this

theorem JJ : Jm * Jm = (11 : ℤ) • Jm := by
  ext s t
  simp [Matrix.mul_apply, Jm]

theorem OrbitData.gram_mul (h : OrbitData R) : gram R * gram R = (7 : ℤ) • gram R := by
  unfold gram
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
    Matrix.mul_one, h.RR, h.RJ, h.JR, JJ]
  module

theorem OrbitData.gram_symm (h : OrbitData R) : (gram R).IsSymm := by
  refine Matrix.IsSymm.ext fun s t => ?_
  rw [gram_apply, gram_apply, h.symm t s]
  simp only [eq_comm]

theorem OrbitData.gram_sum (h : OrbitData R) (t : Fin 11) : ∑ s, gram R s t = 0 := by
  have e : ∀ s, gram R s t = (if s = t then 3 else 0) + (1 - (R t s : ℤ)) := fun s => by
    rw [gram_apply, h.symm s t]
    ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    h.row_int]
  simp

theorem OrbitData.gram_trace (h : OrbitData R) : (gram R).trace = 4 * 7 := by
  have hz : ∑ s, (R s s : ℤ) = 16 := by
    have := h.trace
    exact_mod_cast this
  have e : ∀ s, gram R s s = 4 - (R s s : ℤ) := fun s => by
    rw [gram_apply]
    simp only [↓reduceIte]
    ring
  change ∑ s, gram R s s = 4 * 7
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, hz]
  simp

theorem OrbitData.le_five (h : OrbitData R) (s t : Fin 11) : R s t ≤ 5 := by
  have hq := h.quad s s
  simp only [↓reduceIte] at hq
  have hle : R s t * R s t ≤ ∑ k, R s k * R s k :=
    Finset.single_le_sum (f := fun k => R s k * R s k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)
  nlinarith

theorem OrbitData.card_zero (h : OrbitData R) :
    (Finset.univ.filter fun s => R s s = 0).card = 3 := by
  have e : ∀ s, R s s + 2 * (if R s s = 0 then 1 else 0) = 2 := fun s => by
    rcases h.diag s with hd | hd <;> simp [hd]
  have e2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ => e s
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, h.trace] at e2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e2
  omega

theorem nine_false (hsearch : dfs spec9 11 0 init = false) (h : OrbitData R) : False := by
  have hlt1 : (Finset.univ.filter fun s => τ9 R s < 1).card = 3 := by
    rw [← h.card_zero]
    refine congrArg Finset.card (Finset.filter_congr fun s _ => ?_)
    unfold τ9
    split_ifs with h0 <;> simp [h0]
  obtain ⟨G, hG⟩ := exists_model (N := 11) spec9 rfl (gram R) (τ9 R) 2 (by decide) h.gram_symm
    h.gram_mul h.gram_trace
    (fun s => by
      rw [gram_apply]
      rcases h.diag s with hd | hd <;> simp [spec9, τ9, hd])
    (fun s t hst => by
      change gram R s t ∈ (List.range 6).map fun r : ℕ => 1 - (r : ℤ)
      rw [List.mem_map]
      refine ⟨R s t, List.mem_range.mpr ?_, ?_⟩
      · have := h.le_five s t
        omega
      · rw [gram_apply]
        simp only [hst, ↓reduceIte]
        ring)
    h.gram_sum
    (fun t => by
      refine Finset.sum_eq_zero fun s _ => ?_
      change (0 : ℤ) * _ = 0
      rw [zero_mul])
    (by decide)
    (fun s => by
      unfold τ9
      split_ifs <;> omega)
    (by decide)
    (fun τ hτ => by
      have hR : ∀ τ, τ < 2 → (Finset.univ.filter fun i : Fin 11 => spec9.typ i < τ).card =
          [0, 3].getD τ 0 := by decide
      rw [hR τ hτ]
      interval_cases τ
      · simp
      · exact hlt1)
    (fun τ τ' v hlt => ite_eq_right hlt) (by decide) (by decide)
  exact not_model spec9 hsearch G hG

end Products

end NineGram

end Conway99
