module

public import MembranePressure.Statement

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Filter Topology

namespace MembranePressure

def colNorm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2)

def col0 (ξ : Mat32) : Fin 3 → ℝ := fun i => ξ i 0

def col1 (ξ : Mat32) : Fin 3 → ℝ := fun i => ξ i 1

def matCol (F : Mat33) (j : Fin 3) : Fin 3 → ℝ := fun i => F i j

def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
  | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
  | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

def flatMat (γ : ℝ) : Mat32 :=
  Matrix.of fun i j => if i.val = j.val then γ else 0

def flatEmbeddingCLM (γ : ℝ) : (ℝ × ℝ) →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![γ * x.1, γ * x.2, 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp [mul_left_comm] }

def flatEmbedding (γ : ℝ) (x : ℝ × ℝ) : Vec3 :=
  flatEmbeddingCLM γ x

lemma gradMatrix_flatEmbedding (γ : ℝ) (x : ℝ × ℝ) :
    gradMatrix (flatEmbedding γ) x = flatMat γ := by
  ext i j
  have hf : fderiv ℝ (flatEmbedding γ) x = flatEmbeddingCLM γ :=
    (flatEmbeddingCLM γ).hasFDerivAt.fderiv
  fin_cases i <;> fin_cases j <;>
    simp [gradMatrix, hf, flatEmbeddingCLM, flatMat]

lemma colNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ colNorm v :=
  Real.sqrt_nonneg _

lemma colNorm_sq (v : Fin 3 → ℝ) :
    colNorm v ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma colNorm_smul (c : ℝ) (v : Fin 3 → ℝ) :
    colNorm (c • v) = |c| * colNorm v := by
  rw [colNorm, colNorm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma lagrange_identity (u v : Fin 3 → ℝ) :
    colNorm (cross3 u v) ^ 2 + dot3 u v ^ 2 = colNorm u ^ 2 * colNorm v ^ 2 := by
  rw [colNorm_sq, colNorm_sq, colNorm_sq]
  simp only [cross3, dot3]
  ring

lemma dot3_sq_le (u v : Fin 3 → ℝ) :
    dot3 u v ^ 2 ≤ colNorm u ^ 2 * colNorm v ^ 2 := by
  have h := lagrange_identity u v
  nlinarith [sq_nonneg (colNorm (cross3 u v))]

lemma abs_dot3_le (u v : Fin 3 → ℝ) :
    |dot3 u v| ≤ colNorm u * colNorm v := by
  have h := Real.sqrt_le_sqrt (dot3_sq_le u v)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (colNorm_nonneg u), Real.sqrt_sq (colNorm_nonneg v)] at h

lemma colNorm_cross3_le (u v : Fin 3 → ℝ) :
    colNorm (cross3 u v) ≤ colNorm u * colNorm v := by
  have h1 : colNorm (cross3 u v) ^ 2 ≤ (colNorm u * colNorm v) ^ 2 := by
    have h := lagrange_identity u v
    nlinarith [sq_nonneg (dot3 u v)]
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (colNorm_nonneg _),
    Real.sqrt_sq (mul_nonneg (colNorm_nonneg _) (colNorm_nonneg _))] at h2

lemma colNorm_add_le (u v : Fin 3 → ℝ) :
    colNorm (u + v) ≤ colNorm u + colNorm v := by
  have h1 : colNorm (u + v) ^ 2 ≤ (colNorm u + colNorm v) ^ 2 := by
    rw [colNorm_sq]
    have hcs : dot3 u v ≤ colNorm u * colNorm v := (le_abs_self _).trans (abs_dot3_le u v)
    have hu := colNorm_sq u
    have hv := colNorm_sq v
    simp only [Pi.add_apply, dot3] at *
    nlinarith
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (colNorm_nonneg _),
    Real.sqrt_sq (add_nonneg (colNorm_nonneg _) (colNorm_nonneg _))] at h2

lemma det_eq_dot3_cross3 (F : Mat33) :
    F.det = dot3 (matCol F 2) (cross3 (matCol F 0) (matCol F 1)) := by
  rw [Matrix.det_fin_three]
  simp only [dot3, cross3, matCol]
  ring

lemma det_withThirdCol (ξ : Mat32) (a : Fin 3 → ℝ) :
    (withThirdCol ξ a).det = dot3 a (cross3 (col0 ξ) (col1 ξ)) := by
  rw [det_eq_dot3_cross3]
  simp only [dot3, cross3, matCol, withThirdCol, col0, col1, Matrix.of_apply]

lemma abs_det_le_mul_colNorms (F : Mat33) :
    |F.det| ≤ colNorm (matCol F 0) * colNorm (matCol F 1) * colNorm (matCol F 2) := by
  rw [det_eq_dot3_cross3]
  calc
    |dot3 (matCol F 2) (cross3 (matCol F 0) (matCol F 1))|
        ≤ colNorm (matCol F 2) * colNorm (cross3 (matCol F 0) (matCol F 1)) := abs_dot3_le _ _
    _ ≤ colNorm (matCol F 2) * (colNorm (matCol F 0) * colNorm (matCol F 1)) :=
        mul_le_mul_of_nonneg_left (colNorm_cross3_le _ _) (colNorm_nonneg _)
    _ = colNorm (matCol F 0) * colNorm (matCol F 1) * colNorm (matCol F 2) := by ring

lemma abs_det_withThirdCol_le (ξ : Mat32) (a : Fin 3 → ℝ) :
    |(withThirdCol ξ a).det| ≤ colNorm (col0 ξ) * colNorm (col1 ξ) * colNorm a := by
  have h0 : matCol (withThirdCol ξ a) 0 = col0 ξ := rfl
  have h1 : matCol (withThirdCol ξ a) 1 = col1 ξ := rfl
  have h2 : matCol (withThirdCol ξ a) 2 = a := rfl
  have h := abs_det_le_mul_colNorms (withThirdCol ξ a)
  rwa [h0, h1, h2] at h

lemma frobenius_norm_sq_mat33 (F : Mat33) :
    ‖F‖ ^ 2 = colNorm (matCol F 0) ^ 2 + colNorm (matCol F 1) ^ 2 + colNorm (matCol F 2) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖F i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num
  simp only [Fin.sum_univ_three, colNorm_sq, matCol]
  ring

lemma frobenius_norm_sq_mat32 (ξ : Mat32) :
    ‖ξ‖ ^ 2 = colNorm (col0 ξ) ^ 2 + colNorm (col1 ξ) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 2, ‖ξ i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num
  simp only [Fin.sum_univ_three, colNorm_sq, col0, col1]
  ring

lemma frobenius_norm_withThirdCol_sq (ξ : Mat32) (a : Fin 3 → ℝ) :
    ‖withThirdCol ξ a‖ ^ 2 = ‖ξ‖ ^ 2 + colNorm a ^ 2 := by
  rw [frobenius_norm_sq_mat33, frobenius_norm_sq_mat32]
  have h0 : matCol (withThirdCol ξ a) 0 = col0 ξ := rfl
  have h1 : matCol (withThirdCol ξ a) 1 = col1 ξ := rfl
  have h2 : matCol (withThirdCol ξ a) 2 = a := rfl
  rw [h0, h1, h2]

lemma colNorm_mulVec_of_mem_so3 {R : Mat33} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : Fin 3 → ℝ) : colNorm (R.mulVec v) = colNorm v := by
  have horth : Rᵀ * R = 1 := by
    have h := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp h
  have hsq : colNorm (R.mulVec v) ^ 2 = colNorm v ^ 2 := by
    have hdot : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ v := by
      calc
        (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        _ = v ⬝ᵥ ((Rᵀ * R) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = v ⬝ᵥ v := by rw [horth, Matrix.one_mulVec]
    rw [colNorm_sq, colNorm_sq]
    simpa [dotProduct, Fin.sum_univ_three, sq] using hdot
  have h := congr_arg Real.sqrt hsq
  rwa [Real.sqrt_sq (colNorm_nonneg _), Real.sqrt_sq (colNorm_nonneg _)] at h

lemma frobenius_norm_mul_so3_left {R : Mat33} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F : Mat33) : ‖R * F‖ = ‖F‖ := by
  have hsq : ‖R * F‖ ^ 2 = ‖F‖ ^ 2 := by
    rw [frobenius_norm_sq_mat33, frobenius_norm_sq_mat33]
    have hcol : ∀ j : Fin 3, matCol (R * F) j = R.mulVec (matCol F j) := by
      intro j
      ext i
      simp [matCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    simp only [hcol, colNorm_mulVec_of_mem_so3 hR]
  have h := congr_arg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

lemma frobenius_norm_transpose (F : Mat33) : ‖Fᵀ‖ = ‖F‖ := by
  have hsq : ‖Fᵀ‖ ^ 2 = ‖F‖ ^ 2 := by
    rw [frobenius_norm_sq_mat33, frobenius_norm_sq_mat33]
    simp only [colNorm_sq, matCol, Matrix.transpose_apply]
    ring
  have h := congr_arg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

lemma frobenius_norm_mul_so3_right {Q : Mat33} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F : Mat33) : ‖F * Q‖ = ‖F‖ := by
  have hQt : Qᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff] at hQ ⊢
    refine ⟨?_, by simp [hQ.2]⟩
    have h1 : Qᵀ * Q = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ.1
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa [Matrix.transpose_transpose] using h1
  calc
    ‖F * Q‖ = ‖(F * Q)ᵀ‖ := (frobenius_norm_transpose _).symm
    _ = ‖Qᵀ * Fᵀ‖ := by rw [Matrix.transpose_mul]
    _ = ‖Fᵀ‖ := frobenius_norm_mul_so3_left hQt Fᵀ
    _ = ‖F‖ := frobenius_norm_transpose F

lemma mem_so3_of_unit_cols_det_one {F : Mat33} (hdet : F.det = 1)
    (h0 : colNorm (matCol F 0) = 1) (h1 : colNorm (matCol F 1) = 1)
    (h2 : colNorm (matCol F 2) = 1) : F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, hdet⟩
  rw [Matrix.mem_unitaryGroup_iff']
  have hlag := lagrange_identity (matCol F 0) (matCol F 1)
  have hcs := dot3_sq_le (matCol F 2) (cross3 (matCol F 0) (matCol F 1))
  have hdet' : dot3 (matCol F 2) (cross3 (matCol F 0) (matCol F 1)) = 1 := by
    rw [← det_eq_dot3_cross3, hdet]
  have hcross_sq : colNorm (cross3 (matCol F 0) (matCol F 1)) ^ 2 = 1 := by
    rw [h0, h1] at hlag
    rw [h2, hdet'] at hcs
    nlinarith [sq_nonneg (dot3 (matCol F 0) (matCol F 1))]
  have hdot01 : dot3 (matCol F 0) (matCol F 1) = 0 := by
    rw [h0, h1, hcross_sq] at hlag
    nlinarith
  have hdiff_sq :
      (matCol F 2 0 - cross3 (matCol F 0) (matCol F 1) 0) ^ 2 +
      (matCol F 2 1 - cross3 (matCol F 0) (matCol F 1) 1) ^ 2 +
      (matCol F 2 2 - cross3 (matCol F 0) (matCol F 1) 2) ^ 2 = 0 := by
    have h2sq := colNorm_sq (matCol F 2)
    have hcsq := colNorm_sq (cross3 (matCol F 0) (matCol F 1))
    rw [h2] at h2sq
    rw [hcross_sq] at hcsq
    simp only [dot3] at hdet'
    nlinarith
  have hcol2 : ∀ i : Fin 3, matCol F 2 i = cross3 (matCol F 0) (matCol F 1) i := by
    intro i
    fin_cases i
    · change matCol F 2 0 = cross3 (matCol F 0) (matCol F 1) 0
      nlinarith [sq_nonneg (matCol F 2 0 - cross3 (matCol F 0) (matCol F 1) 0),
        sq_nonneg (matCol F 2 1 - cross3 (matCol F 0) (matCol F 1) 1),
        sq_nonneg (matCol F 2 2 - cross3 (matCol F 0) (matCol F 1) 2)]
    · change matCol F 2 1 = cross3 (matCol F 0) (matCol F 1) 1
      nlinarith [sq_nonneg (matCol F 2 0 - cross3 (matCol F 0) (matCol F 1) 0),
        sq_nonneg (matCol F 2 1 - cross3 (matCol F 0) (matCol F 1) 1),
        sq_nonneg (matCol F 2 2 - cross3 (matCol F 0) (matCol F 1) 2)]
    · change matCol F 2 2 = cross3 (matCol F 0) (matCol F 1) 2
      nlinarith [sq_nonneg (matCol F 2 0 - cross3 (matCol F 0) (matCol F 1) 0),
        sq_nonneg (matCol F 2 1 - cross3 (matCol F 0) (matCol F 1) 1),
        sq_nonneg (matCol F 2 2 - cross3 (matCol F 0) (matCol F 1) 2)]
  have hdot02 : dot3 (matCol F 0) (matCol F 2) = 0 := by
    simp only [dot3, hcol2, cross3]
    ring
  have hdot12 : dot3 (matCol F 1) (matCol F 2) = 0 := by
    simp only [dot3, hcol2, cross3]
    ring
  have h0sq : dot3 (matCol F 0) (matCol F 0) = 1 := by
    have := colNorm_sq (matCol F 0)
    rw [h0] at this
    simpa [dot3, sq] using this.symm
  have h1sq : dot3 (matCol F 1) (matCol F 1) = 1 := by
    have := colNorm_sq (matCol F 1)
    rw [h1] at this
    simpa [dot3, sq] using this.symm
  have h2sq : dot3 (matCol F 2) (matCol F 2) = 1 := by
    have := colNorm_sq (matCol F 2)
    rw [h2] at this
    simpa [dot3, sq] using this.symm
  simp only [dot3, matCol] at h0sq h1sq h2sq hdot01 hdot02 hdot12
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
    linarith

lemma continuous_colNorm_col0 : Continuous (fun ξ : Mat32 => colNorm (col0 ξ)) := by
  unfold colNorm col0
  refine Real.continuous_sqrt.comp ?_
  fun_prop

lemma continuous_colNorm_col1 : Continuous (fun ξ : Mat32 => colNorm (col1 ξ)) := by
  unfold colNorm col1
  refine Real.continuous_sqrt.comp ?_
  fun_prop

lemma continuous_det_mat33 : Continuous (fun F : Mat33 => F.det) := by
  have h : (fun F : Mat33 => F.det) =
      fun F => dot3 (matCol F 2) (cross3 (matCol F 0) (matCol F 1)) :=
    funext det_eq_dot3_cross3
  rw [h]
  unfold dot3 cross3 matCol
  fun_prop

lemma convexOn_colNorm_col0 : ConvexOn ℝ Set.univ (fun ξ : Mat32 => colNorm (col0 ξ)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  have hcol : col0 (a • x + b • y) = a • col0 x + b • col0 y := rfl
  rw [hcol]
  calc
    colNorm (a • col0 x + b • col0 y) ≤ colNorm (a • col0 x) + colNorm (b • col0 y) :=
      colNorm_add_le _ _
    _ = |a| * colNorm (col0 x) + |b| * colNorm (col0 y) := by
      rw [colNorm_smul, colNorm_smul]
    _ = a * colNorm (col0 x) + b * colNorm (col0 y) := by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]

lemma convexOn_colNorm_col1 : ConvexOn ℝ Set.univ (fun ξ : Mat32 => colNorm (col1 ξ)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  have hcol : col1 (a • x + b • y) = a • col1 x + b • col1 y := rfl
  rw [hcol]
  calc
    colNorm (a • col1 x + b • col1 y) ≤ colNorm (a • col1 x) + colNorm (b • col1 y) :=
      colNorm_add_le _ _
    _ = |a| * colNorm (col1 x) + |b| * colNorm (col1 y) := by
      rw [colNorm_smul, colNorm_smul]
    _ = a * colNorm (col1 x) + b * colNorm (col1 y) := by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]

lemma convexOn_pow_of_nonneg {f : Mat32 → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hnn : ∀ ξ : Mat32, 0 ≤ f ξ) (n : ℕ) :
    ConvexOn ℝ Set.univ (fun ξ : Mat32 => (f ξ) ^ n) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : f (a • x + b • y) ≤ a * f x + b * f y := hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have h2 : (f (a • x + b • y)) ^ n ≤ (a * f x + b * f y) ^ n :=
    pow_le_pow_left₀ (hnn _) h1 n
  have h3 : (a * f x + b * f y) ^ n ≤ a * (f x) ^ n + b * (f y) ^ n :=
    (convexOn_pow n).2 (hnn x) (hnn y) ha hb hab
  exact h2.trans h3

lemma convexOn_affine_colCube (c b : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun ξ : Mat32 => c * (colNorm (col0 ξ) ^ 3 + colNorm (col1 ξ) ^ 3) + b) := by
  have h0 : ConvexOn ℝ Set.univ (fun ξ : Mat32 => colNorm (col0 ξ) ^ 3) :=
    convexOn_pow_of_nonneg convexOn_colNorm_col0 (fun ξ => colNorm_nonneg _) 3
  have h1 : ConvexOn ℝ Set.univ (fun ξ : Mat32 => colNorm (col1 ξ) ^ 3) :=
    convexOn_pow_of_nonneg convexOn_colNorm_col1 (fun ξ => colNorm_nonneg _) 3
  exact ((h0.add h1).smul hc).add (convexOn_const b convex_univ)

lemma continuous_affine_colCube (c b : ℝ) :
    Continuous (fun ξ : Mat32 => c * (colNorm (col0 ξ) ^ 3 + colNorm (col1 ξ) ^ 3) + b) := by
  have h0 := continuous_colNorm_col0.pow 3
  have h1 := continuous_colNorm_col1.pow 3
  exact (continuous_const.mul (h0.add h1)).add continuous_const

lemma convexOn_affine_frobFour (c b : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun ξ : Mat32 => c * ‖ξ‖ ^ 4 + b) := by
  have hn : ConvexOn ℝ Set.univ (fun ξ : Mat32 => ‖ξ‖) := convexOn_univ_norm
  have h4 : ConvexOn ℝ Set.univ (fun ξ : Mat32 => ‖ξ‖ ^ 4) :=
    convexOn_pow_of_nonneg hn (fun ξ => norm_nonneg ξ) 4
  exact (h4.smul hc).add (convexOn_const b convex_univ)

lemma continuous_affine_frobFour (c b : ℝ) :
    Continuous (fun ξ : Mat32 => c * ‖ξ‖ ^ 4 + b) :=
  (continuous_const.mul (continuous_norm.pow 4)).add continuous_const

lemma colNorm_col0_flatMat (γ : ℝ) : colNorm (col0 (flatMat γ)) = |γ| := by
  simp [colNorm, col0, flatMat, Real.sqrt_sq_eq_abs]

lemma colNorm_col1_flatMat (γ : ℝ) : colNorm (col1 (flatMat γ)) = |γ| := by
  simp [colNorm, col1, flatMat, Real.sqrt_sq_eq_abs]

lemma frobenius_norm_sq_flatMat (γ : ℝ) : ‖flatMat γ‖ ^ 2 = 2 * γ ^ 2 := by
  rw [frobenius_norm_sq_mat32, colNorm_col0_flatMat, colNorm_col1_flatMat, sq_abs]
  ring

lemma det_withThirdCol_flatMat (γ t : ℝ) :
    (withThirdCol (flatMat γ) (fun i => if i = 2 then t else 0)).det = γ ^ 2 * t := by
  rw [det_withThirdCol]
  simp [dot3, cross3, col0, col1, flatMat]
  ring

lemma colNorm_e3_smul (t : ℝ) : colNorm (fun i : Fin 3 => if i = 2 then t else 0) = |t| := by
  simp [colNorm, Real.sqrt_sq_eq_abs]

lemma am_gm_three_cube (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ (a ^ 3 + b ^ 3 + c ^ 3) / 3 := by
  have h : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
    positivity
  linarith

lemma am_gm_two_inv (c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) :
    2 * Real.sqrt c ≤ c * d + 1 / d := by
  have hsq : 0 ≤ (Real.sqrt c * Real.sqrt d - 1 / Real.sqrt d) ^ 2 := sq_nonneg _
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hsd_ne : Real.sqrt d ≠ 0 := ne_of_gt hsd
  have hsc2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  have hsd2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (le_of_lt hd)
  have h1 : (Real.sqrt c * Real.sqrt d - 1 / Real.sqrt d) ^ 2 =
      c * d - 2 * Real.sqrt c + 1 / d := by
    have hcan : Real.sqrt d * (1 / Real.sqrt d) = 1 := mul_one_div_cancel hsd_ne
    calc
      (Real.sqrt c * Real.sqrt d - 1 / Real.sqrt d) ^ 2
          = Real.sqrt c ^ 2 * Real.sqrt d ^ 2 -
            2 * Real.sqrt c * (Real.sqrt d * (1 / Real.sqrt d)) +
            1 / Real.sqrt d ^ 2 := by ring
      _ = c * d - 2 * Real.sqrt c * 1 + 1 / d := by rw [hsc2, hsd2, hcan]
      _ = c * d - 2 * Real.sqrt c + 1 / d := by ring
  linarith

end MembranePressure
