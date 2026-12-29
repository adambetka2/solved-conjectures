module

public import Conway99.CrossingFrame
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Matrix

variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]

variable {U : T → Matrix ι (Fin 2) ℚ} {C : Matrix ι ι ℚ} {s : Finset T} {L : T}

lemma rationalQuarter_transpose : rationalQuarterᵀ = -rationalQuarter := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rationalQuarter]

lemma rationalQuarter_square : rationalQuarter * rationalQuarter = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rationalQuarter,Matrix.mul_apply,Fin.sum_univ_two]

lemma skew_plane (N : Matrix (Fin 2) (Fin 2) ℚ) (e : Nᵀ = -N) :
    N = (-(N 1 0)) • rationalQuarter := by
  have f (i j : Fin 2) : N j i = -N i j := congrArg (fun K => K i j) e
  have a := f 0 0
  have b := f 1 1
  have c := f 0 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rationalQuarter] <;> linarith

omit [Fintype ι] [DecidableEq ι] in
lemma planeForm_transpose (P : Matrix ι (Fin 2) ℚ) : (planeForm P)ᵀ = -planeForm P := by
  rw [planeForm,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,
    rationalQuarter_transpose,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] [DecidableEq T] in
lemma combination_transpose (U : T → Matrix ι (Fin 2) ℚ) (t : T → ℚ) :
    (combination U t)ᵀ = -combination U t := by
  rw [combination,Matrix.transpose_sum,← sum_neg_distrib]
  refine sum_congr rfl fun L _ => ?_
  rw [Matrix.transpose_smul,planeForm_transpose,smul_neg]

omit [Fintype ι] [DecidableEq ι] in
lemma combination_update (U : T → Matrix ι (Fin 2) ℚ) (t : T → ℚ) (L : T) (r : ℚ) :
    combination U (Function.update t L r) = combination U t + (r - t L) • planeForm (U L) := by
  have e (M : T) : Function.update t L r M • planeForm (U M) =
      t M • planeForm (U M) + (if M = L then (r - t L) • planeForm (U L) else 0) := by
    by_cases w : M = L
    · subst w
      rw [Function.update_self,ite_eq_left rfl,← add_smul]
      congr 1
      ring
    rw [Function.update_of_ne w,ite_eq_right w,add_zero]
  simp only [combination,e,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

noncomputable def gain (C : Matrix ι ι ℚ) (P : Matrix ι (Fin 2) ℚ) : ℚ := (Pᵀ * (C⁻¹ * P)) 1 0

lemma inverse_skew (k : Cᵀ = -C) (d : C.det ≠ 0) : (C⁻¹)ᵀ = -C⁻¹ := by
  rw [Matrix.transpose_nonsing_inv,k]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d)]

lemma gain_scalar (k : Cᵀ = -C) (d : C.det ≠ 0) (P : Matrix ι (Fin 2) ℚ) :
    rationalQuarter * (Pᵀ * (C⁻¹ * P)) = gain C P • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  have e : (Pᵀ * (C⁻¹ * P))ᵀ = -(Pᵀ * (C⁻¹ * P)) := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,inverse_skew k d,
      Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  rw [skew_plane _ e,Matrix.mul_smul,rationalQuarter_square,smul_neg,neg_smul,neg_neg]
  rfl

lemma update_action (k : Cᵀ = -C) (d : C.det ≠ 0) (P : Matrix ι (Fin 2) ℚ) (r : ℚ) :
    (C + r • planeForm P) * (C⁻¹ * P) = (1 + r * gain C P) • P := by
  have a : planeForm P * (C⁻¹ * P) = gain C P • P := by
    rw [planeForm,Matrix.mul_assoc,Matrix.mul_assoc,gain_scalar k d,Matrix.mul_smul,Matrix.mul_one]
  rw [Matrix.add_mul,Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr d),
    Matrix.smul_mul,a,smul_smul,add_smul,one_smul]

lemma update_det (k : Cᵀ = -C) (d : C.det ≠ 0) (P : Matrix ι (Fin 2) ℚ) (r : ℚ) :
    (C + r • planeForm P).det = C.det * (1 + r * gain C P) ^ 2 := by
  have a : C + r • planeForm P = C + P * (r • (rationalQuarter * Pᵀ)) := by
    rw [planeForm,Matrix.mul_smul,Matrix.mul_assoc]
  have b : (1 : Matrix (Fin 2) (Fin 2) ℚ) + r • (rationalQuarter * Pᵀ) * C⁻¹ * P =
      (1 + r * gain C P) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,gain_scalar k d,
      smul_smul,add_smul,one_smul]
  rw [a,Matrix.det_add_mul _ _ (isUnit_iff_ne_zero.mpr d),b,Matrix.det_smul,Matrix.det_one,
    Fintype.card_fin,mul_one]

def orientation (s : Finset T) (L : T) : ℚ := if L ∈ s then -1 else 1

def sheet (U : T → Matrix ι (Fin 2) ℚ) (s : Finset T) : Matrix ι ι ℚ :=
  combination U (orientation s)

noncomputable def signedRatio (U : T → Matrix ι (Fin 2) ℚ) (s : Finset T) (L : T) : ℚ :=
  1 - 2 * gain (sheet U s) (U L)

noncomputable def contribution (U : T → Matrix ι (Fin 2) ℚ) (s : Finset T) (L : T) (x : ι → ℚ) : ι → ℚ :=
  ((sheet U s)⁻¹ * U L) *ᵥ ((rationalQuarter * (U L)ᵀ) *ᵥ x)

omit [Fintype T] in
lemma orientation_insert (s : Finset T) (L : T) :
    orientation (insert L s) = Function.update (orientation s) L (-1) := by
  funext M
  by_cases w : M = L
  · subst w
    rw [Function.update_self,orientation,ite_eq_left (mem_insert_self _ _)]
  rw [Function.update_of_ne w,orientation,orientation]
  exact if_congr (by rw [mem_insert,or_iff_right w]) rfl rfl

omit [Fintype ι] [DecidableEq ι] in
lemma sheet_transpose (U : T → Matrix ι (Fin 2) ℚ) (s : Finset T) :
    (sheet U s)ᵀ = -sheet U s :=
  combination_transpose U (orientation s)

omit [Fintype ι] [DecidableEq ι] in
lemma sheet_insert (U : T → Matrix ι (Fin 2) ℚ) (e : L ∉ s) :
    sheet U (insert L s) = sheet U s + (-2 : ℚ) • planeForm (U L) := by
  rw [sheet,orientation_insert,combination_update,orientation,ite_eq_right e]
  norm_num
  rfl

variable (regular : ∀ s : Finset T, (sheet U s).det ≠ 0)

include regular

lemma flip_det (e : L ∉ s) :
    (sheet U (insert L s)).det = (sheet U s).det * signedRatio U s L ^ 2 := by
  rw [sheet_insert U e,update_det (sheet_transpose U s) (regular s),signedRatio]
  ring

lemma ratio_nonzero (e : L ∉ s) : signedRatio U s L ≠ 0 := by
  intro z
  apply regular (insert L s)
  rw [flip_det regular e,z]
  ring

lemma flip_response (e : L ∉ s) :
    (sheet U (insert L s))⁻¹ * U L = (signedRatio U s L)⁻¹ • ((sheet U s)⁻¹ * U L) := by
  have a : sheet U (insert L s) * ((sheet U s)⁻¹ * U L) = signedRatio U s L • U L := by
    rw [sheet_insert U e,update_action (sheet_transpose U s) (regular s),signedRatio]
    congr 1
    ring
  have b := congrArg (fun N => (sheet U (insert L s))⁻¹ * N) a
  simp only [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (regular (insert L s))),
    Matrix.mul_smul] at b
  rw [b,smul_smul,inv_mul_cancel₀ (ratio_nonzero regular e),one_smul]

lemma crossing_kernel (e : L ∉ s) (n : signedRatio U s L < 0) :
    ∃ r : ℚ, IsCrossing U L (Function.update (orientation s) L r) ∧
      combination U (Function.update (orientation s) L r) * ((sheet U s)⁻¹ * U L) = 0 := by
  have g : 1 / 2 < gain (sheet U s) (U L) := by
    unfold signedRatio at n
    linarith
  have p : 0 < gain (sheet U s) (U L) := by linarith
  have i : 0 < (gain (sheet U s) (U L))⁻¹ := inv_pos.mpr p
  have m : (gain (sheet U s) (U L))⁻¹ * gain (sheet U s) (U L) = 1 := inv_mul_cancel₀ p.ne'
  have u : (gain (sheet U s) (U L))⁻¹ < 2 := by nlinarith
  have k : combination U (Function.update (orientation s) L (1 - (gain (sheet U s) (U L))⁻¹)) =
      sheet U s + (-(gain (sheet U s) (U L))⁻¹) • planeForm (U L) := by
    rw [combination_update,orientation,ite_eq_right e]
    congr 2
    ring
  have z : 1 + -(gain (sheet U s) (U L))⁻¹ * gain (sheet U s) (U L) = 0 := by
    rw [neg_mul,m]
    ring
  refine ⟨1 - (gain (sheet U s) (U L))⁻¹, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro M w
    rw [Function.update_of_ne w,orientation]
    split
    · exact Or.inr rfl
    exact Or.inl rfl
  · rw [Function.update_self]
    linarith
  · rw [Function.update_self]
    linarith
  · rw [k,update_det (sheet_transpose U s) (regular s),z]
    ring
  rw [k, update_action (sheet_transpose U s) (regular s), z, zero_smul]

lemma weights_exist : ∃ q : Finset T → ℚ, (∀ s, 0 < q s) ∧
    ∀ s, q s ^ 2 * (sheet U ∅).det = (sheet U s).det := by
  have step (s : Finset T) : ∃ q : ℚ, 0 < q ∧ q ^ 2 * (sheet U ∅).det = (sheet U s).det := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by ring⟩
    | @insert L s e ih =>
      obtain ⟨q,p,f⟩ := ih
      refine ⟨|signedRatio U s L| * q,mul_pos (abs_pos.mpr (ratio_nonzero regular e)) p,?_⟩
      rw [flip_det regular e,← f,mul_pow,sq_abs]
      ring
  choose q p f using step
  exact ⟨q,p,f⟩

omit regular in
lemma resolution (d : (sheet U s).det ≠ 0) (x : ι → ℚ) :
    x = ∑ L, orientation s L • contribution U s L x := by
  have a : (sheet U s)⁻¹ *ᵥ (sheet U s *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d),Matrix.one_mulVec]
  have b : sheet U s *ᵥ x = ∑ L, orientation s L • (planeForm (U L) *ᵥ x) := by
    rw [sheet,combination,Matrix.sum_mulVec]
    exact sum_congr rfl fun L _ => Matrix.smul_mulVec _ _ _
  conv_lhs => rw [← a,b,Matrix.mulVec_sum]
  refine sum_congr rfl fun L _ => ?_
  rw [Matrix.mulVec_smul,contribution,planeForm,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_assoc,Matrix.mul_assoc]

section Weights

variable {q : Finset T → ℚ} (positive : ∀ s, 0 < q s)
  (square : ∀ s, q s ^ 2 * (sheet U ∅).det = (sheet U s).det)

include positive square

lemma weight_flip (e : L ∉ s) : q (insert L s) = |signedRatio U s L| * q s := by
  apply (sq_eq_sq₀ (positive _).le (mul_nonneg (abs_nonneg _) (positive _).le)).mp
  apply mul_right_cancel₀ (regular ∅)
  rw [square,flip_det regular e,← square s,mul_pow,sq_abs]
  ring

lemma pair_member (e : L ∉ s) (x : ι → ℚ) :
    q s • contribution U s L x - q (insert L s) • contribution U (insert L s) L x ∈
      Submodule.span ℚ (crossingKernels U) := by
  have a : contribution U (insert L s) L x = (signedRatio U s L)⁻¹ • contribution U s L x := by
    rw [contribution,flip_response regular e,Matrix.smul_mulVec]
    rfl
  rw [a,weight_flip regular positive square e,smul_smul]
  rcases lt_or_gt_of_ne (ratio_nonzero regular e) with n | p
  · obtain ⟨r, hr, hk⟩ := crossing_kernel regular e n
    have m : contribution U s L x ∈ Submodule.span ℚ (crossingKernels U) := by
      apply Submodule.subset_span
      exact ⟨L, _, hr, by rw [contribution, Matrix.mulVec_mulVec, hk, Matrix.zero_mulVec]⟩
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ m) (Submodule.smul_mem _ _ m)
  rw [abs_of_pos p,mul_right_comm,mul_inv_cancel₀ p.ne',one_mul,sub_self]
  exact Submodule.zero_mem _

end Weights

theorem kernels_span : Submodule.span ℚ (crossingKernels U) = ⊤ := by
  obtain ⟨q,positive,square⟩ := weights_exist regular
  rw [Submodule.eq_top_iff']
  intro x
  have total : 0 < ∑ s : Finset T, q s := sum_pos (fun s _ => positive s) univ_nonempty
  apply (Submodule.smul_mem_iff _ total.ne').mp
  have a : (∑ s : Finset T, q s) • x =
      ∑ L : T, ∑ s : Finset T, (q s * orientation s L) • contribution U s L x := by
    rw [sum_smul,sum_comm]
    refine sum_congr rfl fun s _ => ?_
    conv_lhs => rw [resolution (regular s) x]
    rw [smul_sum]
    exact sum_congr rfl fun L _ => smul_smul _ _ _
  rw [a]
  refine Submodule.sum_mem _ fun L _ => ?_
  have b : (univ : Finset (Finset T)) = (insert L (univ.erase L)).powerset := by
    rw [insert_erase (mem_univ L),powerset_univ]
  rw [b,sum_powerset_insert (notMem_erase L univ),← sum_add_distrib]
  refine Submodule.sum_mem _ fun s m => ?_
  have e : L ∉ s := fun w => notMem_erase L univ (mem_powerset.mp m w)
  have c : (q s * orientation s L) • contribution U s L x +
      (q (insert L s) * orientation (insert L s) L) • contribution U (insert L s) L x =
      q s • contribution U s L x - q (insert L s) • contribution U (insert L s) L x := by
    rw [orientation,orientation,ite_eq_right e,ite_eq_left (mem_insert_self L s),mul_one,mul_neg_one,
      neg_smul,sub_eq_add_neg]
  rw [c]
  exact pair_member regular positive square e x

end Conway99.Transport
