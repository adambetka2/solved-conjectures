module

public import Conway99.CrossingKernels
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Rat

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Matrix Finset

open Filter Topology

variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]

def planeSlot (i : ι) : Matrix (ι × Fin 2) (Fin 2) ℚ :=
  Matrix.of fun p k => if p = (i,k) then 1 else 0

def frameForm (D : Matrix ν (ι × Fin 2) ℚ) : Matrix ν ν ℚ :=
  ∑ i : ι, planeForm (D * planeSlot i)

omit [Fintype ν] in
lemma mul_planeSlot (D : Matrix ν (ι × Fin 2) ℚ) (i : ι) (x : ν) (k : Fin 2) :
    (D * planeSlot i) x k = D x (i,k) := by
  simp [Matrix.mul_apply, planeSlot]

lemma planeSlot_pair (i j : ι) :
    (planeSlot i)ᵀ * planeSlot j = if i = j then 1 else 0 := by
  ext a b
  rw [mul_planeSlot]
  by_cases q : i = j <;> simp [Matrix.one_apply, planeSlot, q, eq_comm]

omit [Fintype ν] in
lemma planeSlot_ext {D H : Matrix ν (ι × Fin 2) ℚ}
    (h : ∀ i, D * planeSlot i = H * planeSlot i) : D = H := by
  ext x ⟨i,k⟩
  simpa only [mul_planeSlot] using congrFun (congrFun (h i) x) k

omit [Fintype ι] [DecidableEq ι] in
lemma planeForm_restrict (Q : Matrix ν (ι × Fin 2) ℚ) (B : Matrix ν (Fin 2) ℚ) :
    Qᵀ * planeForm B * Q = planeForm (Qᵀ * B) := by
  rw [planeForm, planeForm, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]

lemma frame_restrict {D Q : Matrix ν (ι × Fin 2) ℚ} (hq : Qᵀ * D = 1) :
    Qᵀ * frameForm D * Q = frameForm (1 : Matrix (ι × Fin 2) (ι × Fin 2) ℚ) := by
  rw [frameForm, frameForm, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [planeForm_restrict, ← Matrix.mul_assoc, hq]

lemma frame_action (i : ι) :
    frameForm (1 : Matrix (ι × Fin 2) (ι × Fin 2) ℚ) * planeSlot i =
      planeSlot i * rationalQuarter := by
  rw [frameForm, Matrix.sum_mul, sum_eq_single_of_mem i (mem_univ _) ?_]
  · rw [Matrix.one_mul, planeForm, Matrix.mul_assoc, planeSlot_pair, ite_eq_left rfl,
      Matrix.mul_one]
  intro j _ n
  rw [Matrix.one_mul, planeForm, Matrix.mul_assoc, planeSlot_pair, ite_eq_right n,
    Matrix.mul_zero]

lemma frame_inverse (ι : Type*) [Fintype ι] [DecidableEq ι] :
    let J := frameForm (1 : Matrix (ι × Fin 2) (ι × Fin 2) ℚ)
    J * (-J) = 1 := by
  apply planeSlot_ext
  intro i
  rw [Matrix.mul_assoc, Matrix.neg_mul, frame_action, Matrix.mul_neg,
    ← Matrix.mul_assoc, frame_action, Matrix.mul_assoc, rationalQuarter_square,
    Matrix.mul_neg, Matrix.mul_one, neg_neg, Matrix.one_mul]

lemma frame_gain (i : ι) :
    gain (frameForm (1 : Matrix (ι × Fin 2) (ι × Fin 2) ℚ)) (planeSlot i) = 1 := by
  rw [gain, Matrix.inv_eq_right_inv (frame_inverse ι), Matrix.neg_mul, frame_action,
    Matrix.mul_neg, ← Matrix.mul_assoc, planeSlot_pair, ite_eq_left rfl, Matrix.one_mul]
  simp [rationalQuarter]

lemma gain_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℚ}
    (hk : K.det ≠ 0) (B : Matrix ι (Fin 2) ℚ) : ContinuousAt (fun A => gain A B) K := by
  have inv : ContinuousAt Inv.inv K := by
    refine continuousAt_matrix_inv K ?_
    simp only [show (Ring.inverse : ℚ → ℚ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hk
  have ev : Continuous (fun M : Matrix ι ι ℚ => (Bᵀ * (M * B)) 1 0) :=
    (continuous_const.matrix_mul (continuous_id.matrix_mul continuous_const)).matrix_elem _ _
  exact ev.continuousAt.comp inv

theorem frame_neighborhood {K : ℚ → Matrix (ι × Fin 2) (ι × Fin 2) ℚ}
    (hc : Continuous K) (h0 : K 0 = frameForm (1 : Matrix (ι × Fin 2) (ι × Fin 2) ℚ)) :
    ∀ᶠ t in 𝓝 (0 : ℚ), (K t).det ≠ 0 ∧ ∀ i : ι, 1 / 2 < gain (K t) (planeSlot i) := by
  have d : (K 0).det ≠ 0 := by
    rw [h0]
    exact Matrix.det_ne_zero_of_right_inverse (frame_inverse ι)
  refine (hc.matrix_det.continuousAt.eventually_ne d).and (eventually_all.mpr ?_)
  intro i
  have g : ContinuousAt (fun t => gain (K t) (planeSlot i)) 0 :=
    (gain_continuous d (planeSlot i)).comp hc.continuousAt
  exact g.eventually (lt_mem_nhds (by norm_num [h0, frame_gain]))

end Conway99.Transport
