module

public import Conway99.InvolutionOrbits
public import Conway99.SecondNeighborhood

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Matrix

def signedRat (S : Fin 49 → Fin 49 → ℤ) : Matrix (Fin 49) (Fin 49) ℚ :=
  Matrix.of fun a b => (S a b : ℚ)

theorem SignedData.sq_rat {S : Fin 49 → Fin 49 → ℤ} (h : SignedData S) :
    signedRat S * signedRat S = (12 : ℚ) • 1 - signedRat S := by
  ext a b
  have h1 := h.quad a b
  rw [Matrix.mul_apply]
  simp only [signedRat, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have h2 : ((∑ c, S a c * S c b + S a b : ℤ) : ℚ) = ((if a = b then 12 else 0 : ℤ) : ℚ) := by
    rw [h1]
  push_cast at h2
  split_ifs at h2 ⊢ <;> linarith

theorem SignedData.trace_rat {S : Fin 49 → Fin 49 → ℤ} (h : SignedData S) :
    (signedRat S).trace = -7 := by
  have h1 : ∀ a, (S a a : ℚ) = -(if S a a = -1 then 1 else 0) := by
    intro a
    rcases h.diag a with h2 | h2 <;> simp [h2]
  simp only [Matrix.trace, Matrix.diag, signedRat, Matrix.of_apply]
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_neg_distrib]
  have h3 := h.card_diag
  rw [Finset.card_filter] at h3
  have h4 : ((∑ a, if S a a = -1 then 1 else 0 : ℕ) : ℚ) = 7 := by rw [h3]; norm_num
  push_cast at h4
  rw [h4]

def signedEigenvalue : Fin 2 → ℚ := ![3, -4]

def signedProjector (S : Fin 49 → Fin 49 → ℤ) : Fin 2 → Matrix (Fin 49) (Fin 49) ℚ :=
  ![(1 / 7 : ℚ) • signedRat S + (4 / 7 : ℚ) • 1, (3 / 7 : ℚ) • 1 - (1 / 7 : ℚ) • signedRat S]

theorem SignedData.finrank_eigenspace {S : Fin 49 → Fin 49 → ℤ} (h : SignedData S) :
    Module.finrank ℚ (Module.End.eigenspace (signedRat S).mulVecLin 3) = 27 ∧
      Module.finrank ℚ (Module.End.eigenspace (signedRat S).mulVecLin (-4)) = 22 := by
  have hsq := h.sq_rat
  have htr := h.trace_rat
  have key := finrank_eigenspace_of_projectors (signedRat S) (signedProjector S) signedEigenvalue
    ?_ ?_ ?_ ?_
  · have h0 := key 0
    have h1 := key 1
    simp only [signedProjector, signedEigenvalue, Matrix.cons_val, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, htr,
      smul_eq_mul] at h0 h1
    constructor
    · have : (Module.finrank ℚ (Module.End.eigenspace (signedRat S).mulVecLin 3) : ℚ) = 27 := by
        rw [show (27 : ℚ) = 1 / 7 * -7 + 4 / 7 * ((49 : ℕ) : ℚ) by norm_num]
        convert h0 using 1
        rfl
      exact_mod_cast this
    · have : (Module.finrank ℚ (Module.End.eigenspace (signedRat S).mulVecLin (-4)) : ℚ) = 22 := by
        rw [show (22 : ℚ) = 3 / 7 * ((49 : ℕ) : ℚ) - 1 / 7 * -7 by norm_num]
        convert h1 using 1
        rfl
      exact_mod_cast this
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [signedEigenvalue] at hab)
  · rw [Fin.sum_univ_two]
    simp only [signedProjector, Matrix.cons_val]
    module
  · intro j
    fin_cases j <;>
      simp only [signedProjector, signedEigenvalue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
        Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hsq] <;>
      module
  · intro j
    fin_cases j <;>
      simp only [signedProjector, signedEigenvalue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
        Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hsq] <;>
      module

end Conway99
