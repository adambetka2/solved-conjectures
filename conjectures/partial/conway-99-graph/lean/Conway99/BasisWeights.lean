module

public import Conway99.PlaneFrame

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Matrix Finset

open Filter Topology

variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]
  {D Q : Matrix ν (ι × Fin 2) ℚ} {W : Matrix ν ν ℚ}

def weightedForm (D : Matrix ν (ι × Fin 2) ℚ) (R : Matrix ν ν ℚ) (t : ℚ) :=
  frameForm D + t • R

def planeChange (W : Matrix ν ν ℚ) (D : Matrix ν (ι × Fin 2) ℚ) (i : ι) (r : ℚ) :=
  W + (r - 1) • planeForm (D * planeSlot i)

noncomputable def frameResponse (Q : Matrix ν (ι × Fin 2) ℚ) (W : Matrix ν ν ℚ) :=
  Q * (Qᵀ * W * Q)⁻¹

def FrameCrosses (D Q : Matrix ν (ι × Fin 2) ℚ) (W : Matrix ν ν ℚ) : Prop :=
  let X := frameResponse Q W
  (Qᵀ * W * Q).det ≠ 0 ∧ LinearIndependent ℚ X.col ∧
  LinearMap.range X.mulVecLin = LinearMap.range Q.mulVecLin ∧
  ∀ i : ι, ∃ r : ℚ, -1 < r ∧ r < 1 ∧
    (Qᵀ * planeChange W D i r * Q).det = 0 ∧
    Qᵀ * planeChange W D i r * (X * planeSlot i) = 0 ∧
    planeChange W D i r * (X * planeSlot i) = (W * X - D) * planeSlot i

lemma frame_response_identity (d : (Qᵀ * W * Q).det ≠ 0) :
    Qᵀ * W * frameResponse Q W = 1 := by
  rw [frameResponse, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d)]

lemma frame_response_independent (d : (Qᵀ * W * Q).det ≠ 0) :
    LinearIndependent ℚ (frameResponse Q W).col := by
  apply Matrix.mulVec_injective_iff.mp
  intro v w h
  have E := congrArg (fun x => (Qᵀ * W) *ᵥ x) h
  simpa only [mulVec_mulVec, frame_response_identity d, one_mulVec] using E

lemma frame_response_range (d : (Qᵀ * W * Q).det ≠ 0) :
    LinearMap.range (frameResponse Q W).mulVecLin = LinearMap.range Q.mulVecLin := by
  let K := Qᵀ * W * Q
  have hr : Function.Surjective (K⁻¹).mulVecLin := by
    intro v
    exact ⟨K *ᵥ v, by rw [mulVecLin_apply, mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr d), one_mulVec]⟩
  rw [frameResponse, mulVecLin_mul,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hr)]

lemma frame_crosses (hq : Qᵀ * D = 1) (hw : Wᵀ = -W)
    (d : (Qᵀ * W * Q).det ≠ 0)
    (hg : ∀ i : ι, 1 / 2 < gain (Qᵀ * W * Q) (planeSlot i)) : FrameCrosses D Q W := by
  refine ⟨d, frame_response_independent d, frame_response_range d, fun i => ?_⟩
  let P := planeSlot i
  let K := Qᵀ * W * Q
  let g := gain K P
  let X := frameResponse Q W
  let r := 1 - g⁻¹
  have hgt : 1 / 2 < g := hg i
  have gp : 0 < g := by linarith
  have gl : g⁻¹ < 2 := by rw [inv_lt_iff_one_lt_mul₀ gp]; linarith
  have eq : (r - 1) * g = -1 := by
    rw [show r - 1 = -g⁻¹ from by unfold r; ring, neg_mul, inv_mul_cancel₀ gp.ne']
  have sk : Kᵀ = -K := by
    rw [show K = Qᵀ * W * Q from rfl, transpose_mul, transpose_mul, transpose_transpose, hw,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have z : Qᵀ * planeChange W D i r * Q = K + (r - 1) • planeForm P := by
    rw [planeChange, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      planeForm_restrict, ← Matrix.mul_assoc, hq, Matrix.one_mul]
  have a : (D * P)ᵀ * (X * P) = Pᵀ * (K⁻¹ * P) := by
    have dQ : Dᵀ * Q = 1 := by
      simpa only [transpose_mul, transpose_transpose, transpose_one] using congrArg transpose hq
    change (D * P)ᵀ * (Q * K⁻¹ * P) = _
    rw [transpose_mul, Matrix.mul_assoc Pᵀ, Matrix.mul_assoc Q, ← Matrix.mul_assoc Dᵀ,
      dQ, Matrix.one_mul]
  have u : planeChange W D i r * (X * P) = (W * X - D) * P := by
    change (W + (r - 1) • planeForm (D * P)) * (X * P) = _
    rw [Matrix.add_mul, Matrix.smul_mul, planeForm, Matrix.mul_assoc (D * P * rationalQuarter),
      a, Matrix.mul_assoc (D * P), gain_scalar sk d, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, eq, neg_one_smul, ← sub_eq_add_neg, Matrix.sub_mul, Matrix.mul_assoc]
  refine ⟨r, by unfold r; linarith, by unfold r; linarith [inv_pos.mpr gp], ?_, ?_, u⟩
  · rw [z, update_det sk d, eq]
    norm_num
  · change Qᵀ * planeChange W D i r * (X * P) = 0
    rw [Matrix.mul_assoc, u, ← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc,
      show Qᵀ * W * X = 1 from frame_response_identity d, hq, sub_self, Matrix.zero_mul]

theorem weighted_crossings (hq : Qᵀ * D = 1) {R : Matrix ν ν ℚ} (hr : Rᵀ = -R) :
    ∀ᶠ t in 𝓝 (0 : ℚ), FrameCrosses D Q (weightedForm D R t) := by
  let K (t : ℚ) := Qᵀ * weightedForm D R t * Q
  have hc : Continuous K :=
    (continuous_const.matrix_mul (continuous_const.add
      (continuous_id.smul continuous_const))).matrix_mul continuous_const
  have h0 : K 0 = frameForm (1 : Matrix (ι × Fin 2) (ι × Fin 2) ℚ) := by
    simp only [K, weightedForm, zero_smul, add_zero, frame_restrict hq]
  refine (frame_neighborhood hc h0).mono fun t ht => frame_crosses hq ?_ ht.1 ht.2
  rw [weightedForm, transpose_add, transpose_smul, hr, frameForm, transpose_sum]
  simp only [planeForm_transpose, sum_neg_distrib, smul_neg, neg_add]

end Conway99.Transport
