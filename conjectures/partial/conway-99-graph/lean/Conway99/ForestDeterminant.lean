module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

@[expose] public section
set_option autoImplicit false

namespace Conway99.TriangleForest

open Finset Matrix

section BlockHelpers

variable {V I₁ I₂ R : Type*}

def fromCols (B : Matrix V I₁ R) (Z : Matrix V I₂ R) : Matrix V (I₁ ⊕ I₂) R :=
  Matrix.of fun v => Sum.elim (B v) (Z v)

@[simp] lemma fromCols_apply_inl (B : Matrix V I₁ R) (Z : Matrix V I₂ R) (v : V) (i : I₁) :
    fromCols B Z v (Sum.inl i) = B v i := rfl

@[simp] lemma fromCols_apply_inr (B : Matrix V I₁ R) (Z : Matrix V I₂ R) (v : V) (j : I₂) :
    fromCols B Z v (Sum.inr j) = Z v j := rfl

lemma fromCols_map {S : Type*} (f : R → S) (B : Matrix V I₁ R) (Z : Matrix V I₂ R) :
    (fromCols B Z).map f = fromCols (B.map f) (Z.map f) := by
  ext v x
  cases x <;> rfl

lemma transpose_fromCols_mul_fromCols [Fintype V] [Semiring R]
    (B₁ : Matrix V I₁ R) (Z₁ : Matrix V I₂ R) (B₂ : Matrix V I₁ R) (Z₂ : Matrix V I₂ R) :
    (fromCols B₁ Z₁)ᵀ * fromCols B₂ Z₂ =
      Matrix.fromBlocks (B₁ᵀ * B₂) (B₁ᵀ * Z₂) (Z₁ᵀ * B₂) (Z₁ᵀ * Z₂) := by
  ext x y
  cases x <;> cases y <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.fromBlocks, fromCols, Function.swap]

lemma fromCols_mul_fromBlocks [Fintype I₁] [Fintype I₂] [Semiring R] {J₁ J₂ : Type*}
    (B : Matrix V I₁ R) (Z : Matrix V I₂ R)
    (M₁₁ : Matrix I₁ J₁ R) (M₁₂ : Matrix I₁ J₂ R)
    (M₂₁ : Matrix I₂ J₁ R) (M₂₂ : Matrix I₂ J₂ R) :
    fromCols B Z * Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ =
      fromCols (B * M₁₁ + Z * M₂₁) (B * M₁₂ + Z * M₂₂) := by
  ext v x
  cases x <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, fromCols]

end BlockHelpers

section ComplementaryDet

variable {V I₁ I₂ : Type*} [Fintype V] [DecidableEq V]
  [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]

theorem det_complementary_ratio (B : Matrix V I₁ ℚ) (Z : Matrix V I₂ ℚ) (P : Matrix V V ℚ)
    (hZB : Zᵀ * B = 0)
    (hPZ : ∃ L : Matrix I₁ I₂ ℚ, (P * B) * L = P * Z)
    (hQB : ∃ K : Matrix I₂ I₁ ℚ, (((1 : Matrix V V ℚ) - P) * Z) * K = ((1 : Matrix V V ℚ) - P) * B) :
    (Bᵀ * B).det * (Zᵀ * (1 - P) * Z).det = (Bᵀ * P * B).det * (Zᵀ * Z).det := by
  obtain ⟨L, hL⟩ := hPZ
  obtain ⟨K, hK⟩ := hQB
  have hBZ : Bᵀ * Z = 0 := by
    have h := congrArg Matrix.transpose hZB
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
  let U := fromCols B Z
  let W := fromCols (P * B) ((1 - P) * Z)
  let V₁ := fromCols B ((1 - P) * Z)
  let V₂ := fromCols (P * B) Z
  have hV₁ : W * Matrix.fromBlocks (1 : Matrix I₁ I₁ ℚ) 0 K (1 : Matrix I₂ I₂ ℚ) = V₁ := by
    dsimp only [W, V₁]
    rw [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_one, zero_add, hK]
    congr 1
    rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  have hV₂ : W * Matrix.fromBlocks (1 : Matrix I₁ I₁ ℚ) L 0 (1 : Matrix I₂ I₂ ℚ) = V₂ := by
    dsimp only [W, V₂]
    rw [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_one, add_zero, hL]
    congr 1
    rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  have hUV₁ : Uᵀ * V₁ =
      Matrix.fromBlocks (Bᵀ * B) (Bᵀ * ((1 - P) * Z)) 0 (Zᵀ * ((1 - P) * Z)) := by
    dsimp only [U, V₁]
    rw [transpose_fromCols_mul_fromCols, hZB]
  have hUV₂ : Uᵀ * V₂ =
      Matrix.fromBlocks (Bᵀ * (P * B)) 0 (Zᵀ * (P * B)) (Zᵀ * Z) := by
    dsimp only [U, V₂]
    rw [transpose_fromCols_mul_fromCols, hBZ]
  have hdet₁ : (Uᵀ * V₁).det = (Uᵀ * W).det := by
    rw [← hV₁, ← Matrix.mul_assoc, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, Matrix.det_one, mul_one, mul_one]
  have hdet₂ : (Uᵀ * V₂).det = (Uᵀ * W).det := by
    rw [← hV₂, ← Matrix.mul_assoc, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, Matrix.det_one, mul_one, mul_one]
  have h1 : (Uᵀ * V₁).det = (Bᵀ * B).det * (Zᵀ * (1 - P) * Z).det := by
    rw [hUV₁, Matrix.det_fromBlocks_zero₂₁, Matrix.mul_assoc]
  have h2 : (Uᵀ * V₂).det = (Bᵀ * P * B).det * (Zᵀ * Z).det := by
    rw [hUV₂, Matrix.det_fromBlocks_zero₁₂, Matrix.mul_assoc]
  rw [← h1, ← h2, hdet₁, hdet₂]

theorem det_gram_eq_of_unimodular_completion
    (B_int : Matrix V I₁ ℤ) (Z_int : Matrix V I₂ ℤ) (R_int : Matrix V I₂ ℤ)
    (S_int : Matrix (I₁ ⊕ I₂) V ℤ) (A_col : Matrix I₁ I₂ ℤ) (sz : I₂ → ℕ)
    (hcard : Fintype.card I₁ + Fintype.card I₂ = Fintype.card V)
    (hZB : Z_intᵀ * B_int = 0)
    (hZZ : Z_intᵀ * Z_int = Matrix.diagonal fun c => (sz c : ℤ))
    (hpos : ∀ c, 0 < sz c)
    (hYS : fromCols B_int R_int * S_int = 1)
    (hUZ : B_int * A_col + R_int * Matrix.diagonal (fun c => (sz c : ℤ)) = Z_int) :
    let f := Int.castRingHom ℚ
    let B := B_int.map f
    let Z := Z_int.map f
    (Zᵀ * Z).det = ∏ c, (sz c : ℚ) ∧ (Bᵀ * B).det = ∏ c, (sz c : ℚ) := by
  intro f B Z
  have hBZ : B_intᵀ * Z_int = 0 := by
    have h := congrArg Matrix.transpose hZB
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
  let e : I₁ ⊕ I₂ ≃ V := Fintype.equivOfCardEq (by simp [hcard])
  let Y_sq : Matrix V V ℤ := (fromCols B_int R_int).submatrix id e.symm
  let S_sq : Matrix V V ℤ := S_int.submatrix e.symm id
  have hYS_sq : Y_sq * S_sq = 1 := by
    ext u v
    simp only [Y_sq, S_sq, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    rw [Fintype.sum_equiv e.symm _ (fun x => fromCols B_int R_int u x * S_int x v) (fun _ => rfl)]
    exact congrFun (congrFun hYS u) v
  have hYdet_sq : Y_sq.det ^ 2 = 1 := by
    have h1 : Y_sq.det * S_sq.det = 1 := by
      rw [← Matrix.det_mul, hYS_sq, Matrix.det_one]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  let D_int : Matrix I₂ I₂ ℤ := Matrix.diagonal fun c => (sz c : ℤ)
  let T_int : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) ℤ :=
    Matrix.fromBlocks (1 : Matrix I₁ I₁ ℤ) A_col 0 D_int
  have hU_eq : fromCols B_int Z_int = fromCols B_int R_int * T_int := by
    dsimp only [T_int]
    rw [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero, hUZ]
  let U_sq : Matrix V V ℤ := (fromCols B_int Z_int).submatrix id e.symm
  let T_sq : Matrix V V ℤ := T_int.submatrix e.symm e.symm
  have hUT : U_sq = Y_sq * T_sq := by
    ext u v
    simp only [U_sq, Y_sq, T_sq, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    rw [Fintype.sum_equiv e.symm _ (fun x => fromCols B_int R_int u x * T_int x (e.symm v))
      (fun _ => rfl)]
    exact congrFun (congrFun hU_eq u) (e.symm v)
  have hTdet : T_sq.det = ∏ c, (sz c : ℤ) := by
    dsimp only [T_sq]
    rw [Matrix.det_submatrix_equiv_self e.symm T_int]
    dsimp only [T_int, D_int]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_diagonal]
  have hUdet_sq : U_sq.det ^ 2 = (∏ c, (sz c : ℤ)) ^ 2 := by
    rw [hUT, Matrix.det_mul, hTdet, mul_pow, hYdet_sq, one_mul]
  have hUtU : U_sqᵀ * U_sq = ((fromCols B_int Z_int)ᵀ * fromCols B_int Z_int).submatrix e.symm e.symm := by
    ext u v
    simp [U_sq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  have hUtU_det : (U_sqᵀ * U_sq).det = (B_intᵀ * B_int).det * ∏ c, (sz c : ℤ) := by
    rw [hUtU, Matrix.det_submatrix_equiv_self e.symm, transpose_fromCols_mul_fromCols,
      hBZ, hZB, Matrix.det_fromBlocks_zero₂₁, hZZ, Matrix.det_diagonal]
  have hprod_ne : (∏ c, (sz c : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ => by exact_mod_cast (hpos c).ne'
  have hBdet_int : (B_intᵀ * B_int).det = ∏ c, (sz c : ℤ) := by
    have h1 : (B_intᵀ * B_int).det * ∏ c, (sz c : ℤ) = (∏ c, (sz c : ℤ)) * ∏ c, (sz c : ℤ) := by
      rw [← hUtU_det, Matrix.det_mul, Matrix.det_transpose, ← sq, hUdet_sq, sq]
    exact mul_right_cancel₀ hprod_ne h1
  have hZdet_int : (Z_intᵀ * Z_int).det = ∏ c, (sz c : ℤ) := by
    rw [hZZ, Matrix.det_diagonal]
  have hcastZ : ((Z_int.map f)ᵀ * Z_int.map f).det = ((Z_intᵀ * Z_int).det : ℚ) := by
    have h1 : (Z_int.map f)ᵀ * Z_int.map f = (Z_intᵀ * Z_int).map f := by
      ext a b
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    rw [h1]
    exact (f.map_det (Z_intᵀ * Z_int)).symm
  have hcastB : ((B_int.map f)ᵀ * B_int.map f).det = ((B_intᵀ * B_int).det : ℚ) := by
    have h1 : (B_int.map f)ᵀ * B_int.map f = (B_intᵀ * B_int).map f := by
      ext a b
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    rw [h1]
    exact (f.map_det (B_intᵀ * B_int)).symm
  constructor
  · rw [hcastZ, hZdet_int]
    push_cast
    rfl
  · rw [hcastB, hBdet_int]
    push_cast
    rfl

end ComplementaryDet

section PosDefDet

lemma det_pos_of_posDef_fin :
    ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ),
      Mᵀ = M → (∀ x : Fin k → ℚ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) → 0 < M.det
  | 0, M, _, _ => by
      simp [Matrix.det_isEmpty]
  | k + 1, M, hsym, hpd => by
      let e : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
        finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
      let N : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) ℚ := M.submatrix e e
      have hNsym : Nᵀ = N := by
        ext i j
        have := congrFun (congrFun hsym (e j)) (e i)
        simpa [N, Matrix.transpose_apply] using this.symm
      have hNpd : ∀ x : Fin 1 ⊕ Fin k → ℚ, x ≠ 0 → 0 < x ⬝ᵥ N *ᵥ x := by
        intro x hx
        let y : Fin (k + 1) → ℚ := x ∘ e.symm
        have hy : y ≠ 0 := by
          intro h0
          apply hx
          funext i
          have := congrFun h0 (e i)
          simpa [y] using this
        have hdot : y ⬝ᵥ M *ᵥ y = x ⬝ᵥ N *ᵥ x := by
          simp only [dotProduct, Matrix.mulVec, y, N, Matrix.submatrix_apply, Function.comp_apply]
          rw [← Fintype.sum_equiv e (fun i => x i * ∑ j, M (e i) (e j) * x j)
            (fun u => x (e.symm u) * ∑ v, M u v * x (e.symm v))]
          intro i
          simp only [Equiv.symm_apply_apply]
          congr 1
          rw [← Fintype.sum_equiv e (fun j => M (e i) (e j) * x j)
            (fun v => M (e i) v * x (e.symm v))]
          intro j
          simp
        rw [← hdot]
        exact hpd y hy
      have hNdet : N.det = M.det := Matrix.det_submatrix_equiv_self e M
      rw [← hNdet]
      let A := N.toBlocks₁₁
      let B := N.toBlocks₁₂
      let C := N.toBlocks₂₁
      let D := N.toBlocks₂₂
      have hNblock : N = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks N).symm
      have hCB : C = Bᵀ := by
        ext i j
        have := congrFun (congrFun hNsym (Sum.inr i)) (Sum.inl j)
        simpa [C, B, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.transpose_apply] using this.symm
      have hDsym : Dᵀ = D := by
        ext i j
        have := congrFun (congrFun hNsym (Sum.inr i)) (Sum.inr j)
        simpa [D, Matrix.toBlocks₂₂, Matrix.transpose_apply] using this
      have hApos : 0 < A 0 0 := by
        let x₀ : Fin 1 ⊕ Fin k → ℚ := Sum.elim (fun _ => 1) (fun _ => 0)
        have hx₀ : x₀ ≠ 0 := by
          intro h0
          have := congrFun h0 (Sum.inl 0)
          simp [x₀] at this
        have h := hNpd x₀ hx₀
        simpa [x₀, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, A, Matrix.toBlocks₁₁] using h
      have hAdet : A.det = A 0 0 := Matrix.det_fin_one A
      have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (hAdet ▸ hApos.ne')
      let : Invertible A := Matrix.invertibleOfIsUnitDet A hAunit
      have hinvA : ⅟A = Matrix.of fun _ _ => (A 0 0)⁻¹ := by
        apply invOf_eq_left_inv
        ext i j
        fin_cases i; fin_cases j
        simp [Matrix.mul_apply, hApos.ne']
      let S : Matrix (Fin k) (Fin k) ℚ := D - C * ⅟A * B
      have hSsym : Sᵀ = S := by
        have hAsym : (⅟A)ᵀ = ⅟A := by rw [hinvA]; ext i j; rfl
        dsimp only [S]
        rw [Matrix.transpose_sub, hDsym, Matrix.transpose_mul, Matrix.transpose_mul, hCB,
          Matrix.transpose_transpose, hAsym, Matrix.mul_assoc]
      have hSpd : ∀ y : Fin k → ℚ, y ≠ 0 → 0 < y ⬝ᵥ S *ᵥ y := by
        intro y hy
        let u : Fin 1 → ℚ := -((⅟A * B) *ᵥ y)
        let x : Fin 1 ⊕ Fin k → ℚ := Sum.elim u y
        have hx : x ≠ 0 := by
          intro h0
          apply hy
          funext i
          have := congrFun h0 (Sum.inr i)
          simpa [x] using this
        have hcalc : x ⬝ᵥ N *ᵥ x = y ⬝ᵥ S *ᵥ y := by
          have h1 : A *ᵥ u + B *ᵥ y = 0 := by
            dsimp only [u]
            rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
              mul_invOf_self, Matrix.one_mul, neg_add_cancel]
          have h2 : C *ᵥ u + D *ᵥ y = S *ᵥ y := by
            dsimp only [u, S]
            rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
              Matrix.sub_mulVec, sub_eq_add_neg, add_comm]
          have hNx : N *ᵥ x = Sum.elim (A *ᵥ u + B *ᵥ y) (C *ᵥ u + D *ᵥ y) := by
            rw [hNblock]
            ext z
            cases z <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x, Matrix.fromBlocks]
          rw [hNx, h1, h2]
          simp [dotProduct, Fintype.sum_sum_type, x]
        rw [← hcalc]
        exact hNpd x hx
      have hSpos : 0 < S.det := det_pos_of_posDef_fin S hSsym hSpd
      rw [hNblock, Matrix.det_fromBlocks₁₁, hAdet]
      exact mul_pos hApos hSpos

theorem det_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℚ)
    (hsym : Mᵀ = M) (hpd : ∀ x : n → ℚ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) : 0 < M.det := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let M' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℚ := M.submatrix e e
  have h1 : M'.det = M.det := Matrix.det_submatrix_equiv_self e M
  rw [← h1]
  refine det_pos_of_posDef_fin M' ?_ ?_
  · ext i j
    have := congrFun (congrFun hsym (e j)) (e i)
    simpa [M', Matrix.transpose_apply] using this.symm
  · intro x hx
    let y : n → ℚ := x ∘ e.symm
    have hy : y ≠ 0 := by
      intro h0; apply hx; funext i
      have := congrFun h0 (e i); simpa [y] using this
    have hdot : y ⬝ᵥ M *ᵥ y = x ⬝ᵥ M' *ᵥ x := by
      simp only [dotProduct, Matrix.mulVec, y, M', Matrix.submatrix_apply, Function.comp_apply]
      rw [← Fintype.sum_equiv e (fun i => x i * ∑ j, M (e i) (e j) * x j)
        (fun u => x (e.symm u) * ∑ v, M u v * x (e.symm v))]
      intro i
      simp only [Equiv.symm_apply_apply]
      congr 1
      rw [← Fintype.sum_equiv e (fun j => M (e i) (e j) * x j)
        (fun v => M (e i) v * x (e.symm v))]
      intro j
      simp
    rw [← hdot]
    exact hpd y hy

lemma posDef_add_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℚ} (hpd : ∀ x : n → ℚ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) (v : n → ℚ) :
    ∀ x : n → ℚ, x ≠ 0 → 0 < x ⬝ᵥ (M + Matrix.vecMulVec v v) *ᵥ x := by
  intro x hx
  have h1 : x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (v ⬝ᵥ x) * (v ⬝ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Matrix.add_mulVec, dotProduct_add, h1]
  linarith [hpd x hx, mul_self_nonneg (v ⬝ᵥ x)]

lemma det_le_det_add_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℚ} (hsym : Mᵀ = M) (hpd : ∀ x : n → ℚ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) (v : n → ℚ) :
    M.det ≤ (M + Matrix.vecMulVec v v).det ∧
      (v ≠ 0 → M.det < (M + Matrix.vecMulVec v v).det) := by
  have hdet_pos : 0 < M.det := det_pos_of_posDef M hsym hpd
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  have hrep : Matrix.vecMulVec v v = Matrix.replicateCol Unit v * Matrix.replicateRow Unit v := by
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  have hdet_eq : (M + Matrix.vecMulVec v v).det = M.det * (1 + v ⬝ᵥ M⁻¹ *ᵥ v) := by
    rw [hrep, Matrix.det_add_replicateCol_mul_replicateRow hunit v v]
    congr 1
    rw [Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateRow_apply,
      Matrix.replicateCol_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let w : n → ℚ := M⁻¹ *ᵥ v
  have hMw : M *ᵥ w = v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
  have hquad : v ⬝ᵥ M⁻¹ *ᵥ v = w ⬝ᵥ M *ᵥ w := by
    change v ⬝ᵥ w = w ⬝ᵥ M *ᵥ w
    rw [hMw, dotProduct_comm]
  rw [hdet_eq, hquad]
  constructor
  · by_cases hw : w = 0
    · rw [hw, zero_dotProduct, add_zero, mul_one]
    · nlinarith [hpd w hw]
  · intro hv
    have hw : w ≠ 0 := by
      intro h0
      apply hv
      rw [← hMw, h0, Matrix.mulVec_zero]
    nlinarith [hpd w hw]

theorem det_gram_lt_of_proj {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (B : Matrix V I ℚ) (P : Matrix V V ℚ) (hPsym : Pᵀ = P) (hPidem : P * P = P)
    (hinj : Function.Injective (P * B).mulVecLin) (hne : ((1 : Matrix V V ℚ) - P) * B ≠ 0) :
    0 < (Bᵀ * P * B).det ∧ (Bᵀ * P * B).det < (Bᵀ * B).det := by
  let M₀ : Matrix I I ℚ := Bᵀ * P * B
  have hM₀sym : M₀ᵀ = M₀ := by
    dsimp only [M₀]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPsym,
      Matrix.mul_assoc]
  have hM₀pd : ∀ x : I → ℚ, x ≠ 0 → 0 < x ⬝ᵥ M₀ *ᵥ x := by
    intro x hx
    have hPBx : (P * B) *ᵥ x ≠ 0 := by
      intro h0
      exact hx (hinj (by simpa [Matrix.mulVecLin_apply] using h0))
    have hcalc : x ⬝ᵥ M₀ *ᵥ x = ((P * B) *ᵥ x) ⬝ᵥ ((P * B) *ᵥ x) := by
      have h1 : M₀ = (P * B)ᵀ * (P * B) := by
        dsimp only [M₀]
        rw [Matrix.transpose_mul, hPsym, ← Matrix.mul_assoc, Matrix.mul_assoc Bᵀ P P, hPidem]
      rw [h1, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
    rw [hcalc]
    have hnn : 0 ≤ ((P * B) *ᵥ x) ⬝ᵥ ((P * B) *ᵥ x) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine lt_of_le_of_ne hnn fun h0 => hPBx ?_
    funext i
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg (((P * B) *ᵥ x) j))).mp h0.symm i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp h2
  let R : Matrix V I ℚ := (1 - P) * B
  have hdecomp : Bᵀ * B = M₀ + ∑ u : V, Matrix.vecMulVec (R u) (R u) := by
    have hQ : Rᵀ * R = Bᵀ * B - M₀ := by
      have hid : ((1 : Matrix V V ℚ) - P) * (1 - P) = 1 - P := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPidem]
        abel
      dsimp only [R, M₀]
      rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hPsym,
        ← Matrix.mul_assoc, Matrix.mul_assoc Bᵀ (1 - P) (1 - P), hid,
        Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    have hsum : ∑ u : V, Matrix.vecMulVec (R u) (R u) = Rᵀ * R := by
      ext i j
      simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hsum, hQ, add_sub_cancel]
  have hstep : ∀ (S : Finset V),
      (M₀ + ∑ u ∈ S, Matrix.vecMulVec (R u) (R u))ᵀ =
        M₀ + ∑ u ∈ S, Matrix.vecMulVec (R u) (R u) ∧
      (∀ x : I → ℚ, x ≠ 0 →
        0 < x ⬝ᵥ (M₀ + ∑ u ∈ S, Matrix.vecMulVec (R u) (R u)) *ᵥ x) ∧
      M₀.det ≤ (M₀ + ∑ u ∈ S, Matrix.vecMulVec (R u) (R u)).det ∧
      ((∃ u ∈ S, R u ≠ 0) → M₀.det < (M₀ + ∑ u ∈ S, Matrix.vecMulVec (R u) (R u)).det) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using hM₀sym, by simpa using hM₀pd, by simp, ?_⟩
      rintro ⟨u, hu, _⟩
      exact (Finset.notMem_empty u hu).elim
    | @insert a S ha ih =>
      rcases ih with ⟨hsymS, hpdS, hleS, hltS⟩
      let MS := M₀ + ∑ u ∈ S, Matrix.vecMulVec (R u) (R u)
      have heq : M₀ + ∑ u ∈ insert a S, Matrix.vecMulVec (R u) (R u) =
          MS + Matrix.vecMulVec (R a) (R a) := by
        rw [Finset.sum_insert ha]
        dsimp only [MS]
        abel
      rw [heq]
      have hsym_ins : (MS + Matrix.vecMulVec (R a) (R a))ᵀ =
          MS + Matrix.vecMulVec (R a) (R a) := by
        rw [Matrix.transpose_add, hsymS]
        congr 1
        ext i j
        simp [Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
      have hpd_ins := posDef_add_vecMulVec hpdS (R a)
      have hadd := det_le_det_add_vecMulVec hsymS hpdS (R a)
      refine ⟨hsym_ins, hpd_ins, hleS.trans hadd.1, ?_⟩
      rintro ⟨u, hu, hRu⟩
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact lt_of_le_of_lt hleS (hadd.2 hRu)
      · exact lt_of_lt_of_le (hltS ⟨u, huS, hRu⟩) hadd.1
  have hex : ∃ u ∈ (Finset.univ : Finset V), R u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    ext u j
    exact congrFun (hcon u (Finset.mem_univ u)) j
  refine ⟨det_pos_of_posDef M₀ hM₀sym hM₀pd, ?_⟩
  rw [hdecomp]
  exact (hstep Finset.univ).2.2.2 hex

end PosDefDet

section BorderedDivisibility

def borderedQuotient (M : Matrix (Fin 45) (Fin 45) ℤ) (s : Fin 45 → ℤ) :
    Matrix (Fin 45) (Fin 45) ℤ :=
  Matrix.of fun i j =>
    if i.val = 44 then (if j.val = 44 then 9 else s j)
    else (if j.val = 44 then s i else M i j)

theorem det_eq_121_mul_borderedQuotient (M : Matrix (Fin 45) (Fin 45) ℤ) (s : Fin 45 → ℤ)
    (hsym : Mᵀ = M) (hrow : ∀ i, ∑ j, M i j = 11 * s i) (hsum : ∑ i, s i = 99) :
    M.det = 121 * (borderedQuotient M s).det := by
  let C : Matrix (Fin 45) (Fin 45) ℤ := Matrix.of fun i j => if i = j ∨ j.val = 44 then 1 else 0
  let D : Matrix (Fin 45) (Fin 45) ℤ := Matrix.diagonal fun i => if i.val = 44 then 11 else 1
  have hCup : C.IsUpperTriangular := by
    intro i j hij
    have hlt : j.val < i.val := Fin.lt_def.mp hij
    have hne : i ≠ j := ne_of_gt hij
    have hj : j.val ≠ 44 := by omega
    simp [C, hne, hj]
  have hCdet : C.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hCup]
    simp [C]
  have hDdet : D.det = 11 := by
    dsimp only [D]
    rw [Matrix.det_diagonal]
    let last44 : Fin 45 := ⟨44, by omega⟩
    have h44 : last44 ∈ (Finset.univ : Finset (Fin 45)) := Finset.mem_univ _
    rw [← Finset.mul_prod_erase _ _ h44]
    have hrest : ∏ x ∈ (Finset.univ : Finset (Fin 45)).erase last44,
        (if x.val = 44 then (11 : ℤ) else 1) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hne : x.val ≠ 44 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
      simp [hne]
    rw [hrest]
    simp [last44]
  have hcol : ∀ j, ∑ i, M i j = 11 * s j := by
    intro j
    rw [← hrow j]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrFun (congrFun hsym j) i
  have hMC : ∀ i j, (M * C) i j = if j.val = 44 then 11 * s i else M i j := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hj : j.val = 44
    · simp only [hj, ↓reduceIte, C, Matrix.of_apply, or_true, mul_one]
      exact hrow i
    · simp only [hj, ↓reduceIte, C, Matrix.of_apply, or_false]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · intro h
        exact (h (Finset.mem_univ j)).elim
  have hCMC : Cᵀ * M * C = D * borderedQuotient M s * D := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_assoc, Matrix.mul_apply]
    have hlhs : ∑ k, Cᵀ i k * (M * C) k j =
        if i.val = 44 then (if j.val = 44 then 11 * 99 else 11 * s j)
        else (if j.val = 44 then 11 * s i else M i j) := by
      by_cases hi : i.val = 44
      · simp only [hi, ↓reduceIte, Matrix.transpose_apply, C, Matrix.of_apply, or_true, one_mul,
          hMC]
        by_cases hj : j.val = 44
        · simp only [hj, ↓reduceIte, ← Finset.mul_sum, hsum]
        · simp only [hj, ↓reduceIte]
          exact hcol j
      · simp only [hi, ↓reduceIte, Matrix.transpose_apply, C, Matrix.of_apply, or_false, hMC]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          simp [hki]
        · intro h
          exact (h (Finset.mem_univ i)).elim
    have hrhs : ∑ k, D i k * (borderedQuotient M s * D) k j =
        (if i.val = 44 then (11 : ℤ) else 1) * borderedQuotient M s i j *
          (if j.val = 44 then (11 : ℤ) else 1) := by
      simp only [D, Matrix.mul_apply]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.diagonal_apply, mul_assoc]
      · intro k _ hki
        simp [Matrix.diagonal_apply, Ne.symm hki]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    rw [hlhs, hrhs]
    simp only [borderedQuotient, Matrix.of_apply]
    by_cases hi : i.val = 44
    · by_cases hj : j.val = 44
      · simp [hi, hj]
      · simp [hi, hj]
    · by_cases hj : j.val = 44
      · simp [hi, hj, mul_comm]
      · simp [hi, hj]
  have hdet := congrArg Matrix.det hCMC
  simp only [Matrix.det_mul, Matrix.det_transpose, hCdet, hDdet, one_mul, mul_one] at hdet
  linarith

end BorderedDivisibility

section EvenDiagModFour

private lemma pow_emod_eq_one (a b : ℤ) (hb : 1 < b) (n : ℕ) (ha : a % b = 1) :
    a ^ n % b = 1 := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Int.emod_eq_of_lt (by omega) hb
  | succ m ihm =>
    rw [pow_succ, Int.mul_emod, ihm, ha, one_mul]
    exact Int.emod_eq_of_lt (by omega) hb

private lemma det_even_diag_aux :
    ∀ n : ℕ, ∀ (M : Matrix (Fin n) (Fin n) ℤ),
      Mᵀ = M → (∀ i, Even (M i i)) →
      (Even n → M.det % 4 = 0 ∨ M.det % 4 = ((-1 : ℤ) ^ (n / 2)) % 4) ∧
      (Odd n → Even M.det) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hsym hdiag
    rcases n with _ | _ | k
    · constructor
      · intro _
        right
        simp [Matrix.det_isEmpty]
      · intro hodd
        rcases hodd with ⟨t, ht⟩
        omega
    · constructor
      · intro heven
        rcases heven with ⟨t, ht⟩
        omega
      · intro _
        rw [Matrix.det_fin_one]
        exact hdiag 0
    · by_cases hrow0 : ∀ j : Fin (k + 2), Even (M 0 j)
      · have hcol0 : ∀ i : Fin (k + 2), Even (M i 0) := by
          intro i
          have := congrFun (congrFun hsym i) 0
          rw [← this]
          exact hrow0 i
        let M₁ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
          Matrix.of fun i j => if i = 0 then M 0 j / 2 else M i j
        have hM_eq : M = (Matrix.diagonal fun i : Fin (k + 2) => if i = 0 then (2 : ℤ) else 1) * M₁ := by
          ext i j
          simp only [Matrix.diagonal_mul, M₁, Matrix.of_apply]
          by_cases hi : i = 0
          · subst hi
            simp only [↓reduceIte]
            rcases hrow0 j with ⟨t, ht⟩
            omega
          · simp [hi]
        have hDdet : (Matrix.diagonal fun i : Fin (k + 2) => if i = 0 then (2 : ℤ) else 1).det = 2 := by
          rw [Matrix.det_diagonal]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (k + 2)))]
          have hrest : ∏ x ∈ Finset.univ.erase (0 : Fin (k + 2)),
              (if x = 0 then (2 : ℤ) else 1) = 1 :=
            Finset.prod_eq_one fun x hx => by simp [(Finset.mem_erase.mp hx).1]
          rw [hrest]
          simp
        have hdet2 : M.det = 2 * M₁.det := by
          rw [hM_eq, Matrix.det_mul, hDdet]
        constructor
        · intro heven
          left
          have hk_odd : Odd (k + 1) := by
            rcases heven with ⟨t, ht⟩
            exact ⟨t - 1, by omega⟩
          let D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
            M.submatrix Fin.succ Fin.succ
          have hDsym : Dᵀ = D := by
            ext i j
            have := congrFun (congrFun hsym i.succ) j.succ
            simpa [D, Matrix.transpose_apply] using this
          have hDdiag : ∀ i, Even (D i i) := fun i => hdiag i.succ
          have hDeven : Even D.det := (ih (k + 1) (by omega) D hDsym hDdiag).2 hk_odd
          have hM1_mod : (Int.castRingHom (ZMod 2)).mapMatrix M₁ =
              Matrix.of fun i j : Fin (k + 2) =>
                if j = 0 then (if i = 0 then (M₁ 0 0 : ZMod 2) else 0)
                else (M₁ i j : ZMod 2) := by
            ext i j
            simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Matrix.of_apply]
            by_cases hj : j = 0
            · subst hj
              by_cases hi : i = 0
              · simp [hi]
              · simp only [hi, ↓reduceIte, M₁, Matrix.of_apply]
                rcases hcol0 i with ⟨t, ht⟩
                rw [ht, ← two_mul]
                push_cast
                have h20 : (2 : ZMod 2) = 0 := by decide
                rw [h20, zero_mul]
            · simp [hj]
          have hM1_even : Even M₁.det := by
            suffices h0 : (M₁.det : ZMod 2) = 0 by
              have hdvd : (2 : ℤ) ∣ M₁.det := (ZMod.intCast_zmod_eq_zero_iff_dvd M₁.det 2).mp h0
              rcases hdvd with ⟨t, ht⟩
              exact ⟨t, by omega⟩
            let f := Int.castRingHom (ZMod 2)
            change f M₁.det = 0
            rw [f.map_det M₁]
            let e : Fin 1 ⊕ Fin (k + 1) ≃ Fin (k + 2) :=
              finSumFinEquiv.trans (finCongr (by omega : 1 + (k + 1) = k + 2))
            have he0 : e (Sum.inl 0) = 0 := by ext; simp [e]
            have heS : ∀ j : Fin (k + 1), e (Sum.inr j) = j.succ := by
              intro j; ext; simp [e]
            rw [← Matrix.det_submatrix_equiv_self e (f.mapMatrix M₁)]
            have hblk : (f.mapMatrix M₁).submatrix e e =
                Matrix.fromBlocks (Matrix.of fun _ _ => (M₁ 0 0 : ZMod 2))
                  (Matrix.of fun _ j => (M₁ 0 j.succ : ZMod 2))
                  0
                  (f.mapMatrix D) := by
              rw [hM1_mod]
              ext a b
              rcases a with a | a <;> rcases b with b | b
              · fin_cases a; fin_cases b
                simp [he0, Matrix.fromBlocks, f]
              · fin_cases a
                simp [he0, heS, Matrix.fromBlocks, f, Fin.succ_ne_zero]
              · fin_cases b
                simp [he0, heS, Matrix.fromBlocks, f, Fin.succ_ne_zero]
              · simp [heS, Matrix.fromBlocks, f, D, M₁, Fin.succ_ne_zero]
            rw [hblk, Matrix.det_fromBlocks_zero₂₁, ← f.map_det]
            rcases hDeven with ⟨t, ht⟩
            have hD0 : (D.det : ZMod 2) = 0 := by
              rw [ht, ← two_mul]
              push_cast
              have h20 : (2 : ZMod 2) = 0 := by decide
              rw [h20, zero_mul]
            simp [f, hD0]
          rcases hM1_even with ⟨t, ht⟩
          rw [hdet2, ht]
          omega
        · intro _
          exact ⟨M₁.det, by omega⟩
      · push Not at hrow0
        obtain ⟨j₀, hj₀⟩ := hrow0
        have hj₀_ne : j₀ ≠ 0 := by
          rintro rfl
          exact (Int.not_even_iff_odd.mpr hj₀) (hdiag 0)
        let σ : Equiv.Perm (Fin (k + 2)) := Equiv.swap (1 : Fin (k + 2)) j₀
        have h01 : (0 : Fin (k + 2)) ≠ 1 := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne h01 hj₀_ne.symm
        have hσ1 : σ 1 = j₀ := Equiv.swap_apply_left _ _
        let M' : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ := M.submatrix σ σ
        have hM'det : M'.det = M.det := Matrix.det_submatrix_equiv_self σ M
        have hM'sym : M'ᵀ = M' := by
          ext i j
          have := congrFun (congrFun hsym (σ i)) (σ j)
          simpa [M', Matrix.transpose_apply] using this
        have hM'diag : ∀ i, Even (M' i i) := fun i => hdiag (σ i)
        have hM'01 : Odd (M' 0 1) := by
          simpa [M', hσ0, hσ1] using hj₀
        let e : Fin 2 ⊕ Fin k ≃ Fin (k + 2) :=
          finSumFinEquiv.trans (finCongr (Nat.add_comm 2 k))
        have he0 : e (Sum.inl 0) = 0 := by ext; simp [e]
        have he1 : e (Sum.inl 1) = 1 := by ext; simp [e]
        let N : Matrix (Fin 2 ⊕ Fin k) (Fin 2 ⊕ Fin k) ℤ := M'.submatrix e e
        have hNdet : N.det = M.det := by
          rw [← hM'det]
          exact Matrix.det_submatrix_equiv_self e M'
        let A := N.toBlocks₁₁
        let B := N.toBlocks₁₂
        let C := N.toBlocks₂₁
        let D := N.toBlocks₂₂
        have hNblk : N = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks N).symm
        have hA00 : Even (A 0 0) := by simpa [A, N, Matrix.toBlocks₁₁, he0] using hM'diag 0
        have hA11 : Even (A 1 1) := by simpa [A, N, Matrix.toBlocks₁₁, he1] using hM'diag 1
        have hA01 : A 0 1 = M' 0 1 := by simp [A, N, Matrix.toBlocks₁₁, he0, he1]
        have hA10 : A 1 0 = M' 0 1 := by
          have := congrFun (congrFun hM'sym 0) 1
          simpa [A, N, Matrix.toBlocks₁₁, he0, he1, Matrix.transpose_apply] using this
        have hAdet_eq : A.det = A 0 0 * A 1 1 - M' 0 1 * M' 0 1 := by
          rw [Matrix.det_fin_two, hA01, hA10]
        have hAdet_mod4 : A.det % 4 = 3 := by
          rcases hA00 with ⟨a, ha⟩
          rcases hA11 with ⟨c, hc⟩
          have hb : M' 0 1 % 2 = 1 := Int.odd_iff.mp hM'01
          have hq : M' 0 1 = 2 * (M' 0 1 / 2) + 1 := by omega
          rw [hAdet_eq, ha, hc, hq]
          set q := M' 0 1 / 2
          have hexp : (a + a) * (c + c) - (2 * q + 1) * (2 * q + 1) =
              4 * (a * c - q * q - q - 1) + 3 := by ring
          rw [hexp]
          omega
        have hAdet_ne : A.det ≠ 0 := by omega
        have hCB : C = Bᵀ := by
          ext i j
          have := congrFun (congrFun hM'sym (e (Sum.inl j))) (e (Sum.inr i))
          simpa [C, B, N, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.transpose_apply] using this
        let S : Matrix (Fin k) (Fin k) ℤ := A.det • D - C * A.adjugate * B
        have hSsym : Sᵀ = S := by
          have hAsym : Aᵀ = A := by
            ext i j
            have := congrFun (congrFun hM'sym (e (Sum.inl i))) (e (Sum.inl j))
            simpa [A, N, Matrix.toBlocks₁₁, Matrix.transpose_apply] using this
          have hDsym : Dᵀ = D := by
            ext i j
            have := congrFun (congrFun hM'sym (e (Sum.inr i))) (e (Sum.inr j))
            simpa [D, N, Matrix.toBlocks₂₂, Matrix.transpose_apply] using this
          dsimp only [S]
          rw [Matrix.transpose_sub, Matrix.transpose_smul, hDsym, Matrix.transpose_mul,
            Matrix.transpose_mul, hCB, Matrix.transpose_transpose, Matrix.adjugate_transpose,
            hAsym, Matrix.mul_assoc]
        have hSdiag : ∀ i : Fin k, Even (S i i) := by
          intro i
          have hDii : Even (D i i) := by
            simpa [D, N, Matrix.toBlocks₂₂] using hM'diag (e (Sum.inr i))
          have hCadjB : Even ((C * A.adjugate * B) i i) := by
            have h1 : (C * A.adjugate * B) i i =
                A 1 1 * (B 0 i) ^ 2 - 2 * M' 0 1 * (B 0 i) * (B 1 i) + A 0 0 * (B 1 i) ^ 2 := by
              rw [hCB]
              simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
                Matrix.adjugate_fin_two, hA01, hA10]
              ring
            rw [h1]
            rcases hA00 with ⟨a, ha⟩
            rcases hA11 with ⟨c, hc⟩
            rw [ha, hc]
            refine ⟨c * (B 0 i) ^ 2 - M' 0 1 * (B 0 i) * (B 1 i) + a * (B 1 i) ^ 2, ?_⟩
            ring
          dsimp only [S]
          rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          rcases hDii with ⟨d, hd⟩
          rcases hCadjB with ⟨t, ht⟩
          rw [hd, ht]
          exact ⟨A.det * d - t, by ring⟩
        have hschur : A.det ^ k * M.det = A.det * S.det := by
          let f := Int.castRingHom ℚ
          apply (show Function.Injective f from Int.cast_injective)
          let AQ : Matrix (Fin 2) (Fin 2) ℚ := A.map f
          let BQ : Matrix (Fin 2) (Fin k) ℚ := B.map f
          let CQ : Matrix (Fin k) (Fin 2) ℚ := C.map f
          let DQ : Matrix (Fin k) (Fin k) ℚ := D.map f
          let NQ : Matrix (Fin 2 ⊕ Fin k) (Fin 2 ⊕ Fin k) ℚ := N.map f
          let SQ : Matrix (Fin k) (Fin k) ℚ := S.map f
          have hAQdet : AQ.det = f A.det := (f.map_det A).symm
          have hAunitQ : IsUnit AQ.det := by
            rw [hAQdet]
            exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hAdet_ne)
          let : Invertible AQ := Matrix.invertibleOfIsUnitDet _ hAunitQ
          have hinvQ : (f A.det) • ⅟AQ = A.adjugate.map f := by
            have hmul : AQ * ((f A.det) • ⅟AQ) = AQ * A.adjugate.map f := by
              rw [Matrix.mul_smul, mul_invOf_self]
              have hprod : AQ * A.adjugate.map f = (A * A.adjugate).map f := by
                ext i j
                simp [AQ, Matrix.mul_apply]
              rw [hprod, Matrix.mul_adjugate]
              ext i j
              simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply,
                map_mul, apply_ite f, map_one, map_zero]
            have h2 := congrArg (⅟AQ * ·) hmul
            simpa only [← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul] using h2
          have hSQ : SQ = (f A.det) • (DQ - CQ * ⅟AQ * BQ) := by
            rw [smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, hinvQ]
            ext i j
            simp only [SQ, S, DQ, CQ, BQ, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
              smul_eq_mul, Matrix.mul_apply, map_sub, map_mul, map_sum]
          have hNdetQ : NQ.det = AQ.det * (DQ - CQ * ⅟AQ * BQ).det := by
            have hNblkQ : NQ = Matrix.fromBlocks AQ BQ CQ DQ := by
              rw [show NQ = N.map f from rfl, hNblk]
              ext a b
              cases a <;> cases b <;> rfl
            rw [hNblkQ, Matrix.det_fromBlocks₁₁]
          have hSdetQ : SQ.det = (f A.det) ^ k * (DQ - CQ * ⅟AQ * BQ).det := by
            rw [hSQ, Matrix.det_smul, Fintype.card_fin]
          rw [map_mul, map_mul, map_pow, ← hNdet]
          rw [show f N.det = NQ.det from (f.map_det N),
            show f S.det = SQ.det from (f.map_det S),
            hNdetQ, hSdetQ, hAQdet]
          ring
        have hih := ih k (by omega) S hSsym hSdiag
        constructor
        · intro heven
          have hkeven : Even k := by
            rcases heven with ⟨t, ht⟩
            exact ⟨t - 1, by omega⟩
          have hSmod := hih.1 hkeven
          have hpow : A.det ^ k % 4 = 1 := by
            rcases hkeven with ⟨m, rfl⟩
            have hsq : (A.det ^ 2) % 4 = 1 := by
              have : A.det = 4 * (A.det / 4) + 3 := by omega
              rw [this]
              set q := A.det / 4
              have : (4 * q + 3) ^ 2 = 4 * (4 * q ^ 2 + 6 * q + 2) + 1 := by ring
              rw [this]
              omega
            rw [← two_mul, pow_mul]
            exact pow_emod_eq_one (A.det ^ 2) 4 (by decide) m hsq
          have hrel : M.det % 4 = (3 * S.det) % 4 := by
            have h1 : (A.det ^ k * M.det) % 4 = (A.det * S.det) % 4 := congrArg (· % 4) hschur
            rw [Int.mul_emod, hpow, one_mul, Int.emod_emod] at h1
            rw [Int.mul_emod, hAdet_mod4] at h1
            simpa [Int.mul_emod] using h1
          have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
          rw [hdiv, pow_succ]
          rcases hSmod with h0 | h1
          · left
            rw [hrel, Int.mul_emod, h0]
            norm_num
          · right
            rw [hrel, Int.mul_emod, h1]
            rcases Nat.even_or_odd (k / 2) with ⟨r, hr⟩ | ⟨r, hr⟩
            · rw [hr, ← two_mul, pow_mul]
              norm_num
            · rw [hr, pow_succ, pow_mul]
              norm_num
        · intro hodd
          have hkodd : Odd k := by
            rcases hodd with ⟨t, ht⟩
            exact ⟨t - 1, by omega⟩
          have hSeven : Even S.det := hih.2 hkodd
          have h2dvd : (2 : ℤ) ∣ A.det ^ k * M.det := by
            rw [hschur]
            rcases hSeven with ⟨t, ht⟩
            exact ⟨A.det * t, by rw [ht]; ring⟩
          have hAodd : A.det % 2 = 1 := by omega
          have hpow_odd : A.det ^ k % 2 = 1 := pow_emod_eq_one A.det 2 (by decide) k hAodd
          have hmod2 : (A.det ^ k * M.det) % 2 = 0 := Int.emod_eq_zero_of_dvd h2dvd
          rw [Int.mul_emod, hpow_odd, one_mul, Int.emod_emod] at hmod2
          exact ⟨M.det / 2, by omega⟩

theorem det_mod_four_of_symm_even_diag {m : ℕ} (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ)
    (hsym : Mᵀ = M) (hdiag : ∀ i, Even (M i i)) :
    M.det % 4 = 0 ∨ M.det % 4 = ((-1 : ℤ) ^ m) % 4 := by
  have h := (det_even_diag_aux (2 * m) M hsym hdiag).1 ⟨m, by omega⟩
  simpa [Nat.mul_div_cancel_left m (by decide : 0 < 2)] using h

end EvenDiagModFour

end Conway99.TriangleForest
