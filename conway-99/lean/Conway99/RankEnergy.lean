module

public import Conway99.ContactRange
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

lemma trace_bound {U : Type*} [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]
    (B : LinearMap.BilinForm ℚ U) (s : LinearMap.IsSymm B)
    (p : ∀ v, v ≠ 0 → 0 < B v v) (T : Module.End ℚ U) (c : ℚ)
    (t : ∀ v, B v (T v) ≤ c * B v v) :
    LinearMap.trace ℚ _ T ≤ c * Module.finrank ℚ U := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis s
  have f (i : Fin (Module.finrank ℚ U)) :
      B (b i) (T (b i)) = b.repr (T (b i)) i * B (b i) (b i) := by
    have r := congrArg (B (b i)) (b.sum_repr (T (b i)))
    rw [map_sum, sum_eq_single i] at r
    · rw [← r, map_smul, smul_eq_mul]
    · intro j _ n
      have g : B (b i) (b j) = 0 := hb n.symm
      rw [map_smul,g,smul_zero]
    · simp
  have d (i : Fin (Module.finrank ℚ U)) (_ : i ∈ univ) :
      LinearMap.toMatrix b b T i i ≤ c := by
    rw [LinearMap.toMatrix_apply]
    apply le_of_mul_le_mul_right _ (p (b i) (b.ne_zero i))
    rw [← f]
    exact t (b i)
  rw [LinearMap.trace_eq_matrix_trace ℚ b]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm c,
    Matrix.trace, Matrix.diag_apply] using sum_le_sum d

omit [DecidableEq V] in
lemma symmetric_trace (s : X.IsSymm) : 0 ≤ (X * X).trace := by
  simpa only [s.eq] using trace_squares_nonneg X

lemma shift_bound (h : G.IsSRGWith 99 14 1 2) (p : X.IsSymm) (e : loads V X = 0) :
    (shift G X * shift G X).trace ≤ 49 * (X * X).trace := by
  let A := G.adjMatrix ℚ + (1/2 : ℚ) • (1 : Matrix V V ℚ)
  have s : Aᵀ = A := by
    simp only [A,transpose_add,TriangleForest.adjMatrix_transpose, transpose_smul,transpose_one]
  have z : X * onesMatrix V = 0 := by
    ext i j
    rw [loads_ones,e,Pi.zero_apply, Matrix.zero_apply]
  have sq : A * A = (49/4 : ℚ) • (1 : Matrix V V ℚ) + (2 : ℚ) • onesMatrix V := by
    unfold A
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, adjMatrix_sq_rat h]
    module
  let Y := A * X
  have u : Yᵀ = X * A := by unfold Y; rw [transpose_mul,s,p.eq]
  have d : shift G X = Y + Yᵀ := by
    rw [u,shift_apply]
    unfold Y A
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    module
  have t : (Yᵀ * Y).trace = 49/4 * (X * X).trace := by
    change (Yᵀ * (A * X)).trace = _
    rw [u, ← Matrix.mul_assoc, Matrix.mul_assoc X A A, sq, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one, Matrix.mul_smul,z,smul_zero,add_zero, Matrix.smul_mul, trace_smul,smul_eq_mul]
  have n := trace_squares_nonneg (Y - Yᵀ)
  rw [transpose_sub,transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub,
    trace_sub, trace_sub,trace_mul_comm Y Yᵀ] at n
  rw [d, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add,
    trace_mul_comm Y Yᵀ]
  linarith

lemma projected_bound (h : G.IsSRGWith 99 14 1 2) (p : X.IsSymm) :
    (signProjection G X * signProjection G X).trace ≤ (X * X).trace := by
  have t : Opposed G (signProjection G X) := (sign_proj h).map_mem _
  have n := symmetric_trace (p.sub t.symm)
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
    sign_test h t, trace_mul_comm (signProjection G X) X] at n
  rw [sign_test h t]
  linarith

lemma reduced_energy (h : G.IsSRGWith 99 14 1 2) (p : X ∈ LinearMap.range (reduced G)) :
    (X * reduced G (reduced G X)).trace ≤ 49 * (X * X).trace := by
  obtain ⟨Y,rfl⟩ := p
  have s := reduced_signs h Y
  have e : loads V (reduced G Y) = 0 := by
    rw [← reduced_factor h Y]
    exact reduced_center h ((sign_proj h).map_mem _)
  rw [← reduced_adjoint h s (reduced_signs h (reduced G Y)), reduced_centered h s e]
  exact (projected_bound h (shift_symm s.symm)).trans (shift_bound h s.symm e)

lemma reduced_ceiling (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.trace ℚ _ ((reduced G).comp (reduced G)) ≤
      49 * Module.finrank ℚ (LinearMap.range (reduced G)) := by
  let R := LinearMap.range (reduced G)
  let T := (reduced G).rangeRestrict
  let B : LinearMap.BilinForm ℚ R := (pairing R).comp R.subtype
  have s : LinearMap.IsSymm B := ⟨fun X Y => trace_mul_comm X.val Y.val⟩
  have p (v : R) (n : v ≠ 0) : 0 < B v v := by
    have q : Opposed G v.val := by
      obtain ⟨W,t⟩ := v.property
      rw [← t]
      exact reduced_signs h W
    change 0 < (v.val * v.val).trace
    refine lt_of_le_of_ne (symmetric_trace q.symm) fun g => n ?_
    apply Subtype.ext
    apply eq_zero_of_trace_squares
    rw [q.symm.eq]
    exact g.symm
  have t : (reduced G).comp (reduced G) = ((reduced G).comp R.subtype).comp T := rfl
  rw [t, LinearMap.trace_comp_comm']
  exact trace_bound B s p _ 49 (fun v => reduced_energy h v.property)

theorem contact_rank (h : G.IsSRGWith 99 14 1 2) :
    446 ≤ Module.finrank ℚ (LinearMap.range (reduced G)) := by
  have q := (reduced_trace h).trans (reduced_ceiling h)
  by_contra! e
  have d : (Module.finrank ℚ (LinearMap.range (reduced G)) : ℚ) ≤ 445 := by
    exact_mod_cast Nat.le_of_lt_succ e
  linarith

theorem balanced_contact_bound (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) ≤ 953 := by
  have r := reduced_rank h
  have t := contact_rank h
  omega

end Conway99.Correspondence
