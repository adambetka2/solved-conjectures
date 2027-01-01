module

public import ConformalDecomposition.ThreeDimJets

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open Filter Topology Set Metric Matrix Module LinearMap
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Targets Gromov.Nash
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Engine HigherOrderPDE.MongeAmpere
open Wave3.Pullbacks Wave3.Pullbacks.Frame

namespace ConformalDecomposition

section ThreeDimNonvanishing

def L0Const3D : Matrix (Fin 6) (Fin 5) ℝ :=
  ![![1, 4, -20, 0, -16],
    ![0, 0, -20, 0, 0],
    ![0, 0, 0, 0, -16],
    ![4, 1, -20, -80, 0],
    ![0, 0, 0, -80, 0],
    ![1, 1, 0, -80, -16]]

def EConst3D : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-153600, 153600, -307200],
    ![153600, -153600, -307200],
    ![-307200, -307200, 768000]]

lemma base2jet_vals {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X)
    (hw0 : ∀ ν : Fin 2, X 0 (wtIdx3 ν) = 1)
    (hw1 : ∀ ν : Fin 2, ∀ i : Fin 3, d1 i X 0 (wtIdx3 ν) = 0)
    (hz1 : ∀ r : Fin 6, ∀ i : Fin 3, d1 i X 0 (Fin.natAdd 2 r) = U3D r i)
    (hz2 : ∀ r : Fin 6, ∀ i j : Fin 3, d2 i j X 0 (Fin.natAdd 2 r) = B3D (slotOf i j) r) :
    detG1_at2 (jet 2 X 0) = 4 ∧
    L0_3D (jet 2 X 0) = L0Const3D ∧
    e3D 0 (jet 2 X 0) = -76800 ∧
    E3D (jet 2 X 0) = EConst3D ∧
    detE3D (jet 2 X 0) = 57982058496000000 ∧
    Q_om3D (jet 3 X 0) = 231928233984000000 := by
  have hg0 : g3D 0 (jet 1 X 0) = ![![1, 0, 0], ![0, 4, 0], ![0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [g3D, Matrix.of_apply, jet0_1_apply, jet1_1_apply, hw0, potIdx3, hz1, Fin.sum_univ_three]
       norm_num [U3D])
  have hg1 : g3D 1 (jet 1 X 0) = ![![4, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [g3D, Matrix.of_apply, jet0_1_apply, jet1_1_apply, hw0, potIdx3, hz1, Fin.sum_univ_three]
       norm_num [U3D])
  have hdg (ν : Fin 2) (m i j : Fin 3) :
      dg3D ν m i j (jet 2 X 0) =
        ∑ k : Fin 3, (B3D (slotOf m i) ⟨ν.val * 3 + k.val, by have := ν.isLt; have := k.isLt; omega⟩ *
            U3D ⟨ν.val * 3 + k.val, by have := ν.isLt; have := k.isLt; omega⟩ j +
          U3D ⟨ν.val * 3 + k.val, by have := ν.isLt; have := k.isLt; omega⟩ i *
            B3D (slotOf m j) ⟨ν.val * 3 + k.val, by have := ν.isLt; have := k.isLt; omega⟩) := by
    unfold dg3D
    rw [← totalDeriv_apply m (contDiff_g3D_entry ν i j) hX.contDiffAt]
    have hfn : (fun y => g3D ν (jet 1 X y) i j) =
        fun y => (X y (wtIdx3 ν) * X y (wtIdx3 ν)) *
          ∑ k : Fin 3, d1 i X y (potIdx3 ν k) * d1 j X y (potIdx3 ν k) := by
      funext y; simp [g3D, jet0_1_apply, jet1_1_apply, sq]
    rw [hfn]
    have hw_d : DifferentiableAt ℝ (fun y => X y (wtIdx3 ν)) 0 :=
      (reg_coord (Reg.of_global hX) (wtIdx3 ν)).atPt.differentiableAt (by simp)
    have hzi_d (k : Fin 3) : DifferentiableAt ℝ (fun y => d1 i X y (potIdx3 ν k)) 0 :=
      (reg_coord (reg_d1 (Reg.of_global hX) i) (potIdx3 ν k)).atPt.differentiableAt (by simp)
    have hzj_d (k : Fin 3) : DifferentiableAt ℝ (fun y => d1 j X y (potIdx3 ν k)) 0 :=
      (reg_coord (reg_d1 (Reg.of_global hX) j) (potIdx3 ν k)).atPt.differentiableAt (by simp)
    rw [d1_fun_mul (hw_d.fun_mul hw_d) (DifferentiableAt.fun_sum fun k _ => (hzi_d k).fun_mul (hzj_d k)) m,
      d1_fun_mul hw_d hw_d m, d1_sum (fun k => (hzi_d k).fun_mul (hzj_d k)) m,
      d1_eval_coord (hX.differentiable (by simp) 0) m (wtIdx3 ν), hw0 ν, hw1 ν m]
    simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [d1_fun_mul (hzi_d k) (hzj_d k) m,
      d1_eval_coord ((reg_d1 (Reg.of_global hX) i).atPt.differentiableAt (by simp)) m (potIdx3 ν k),
      d1_eval_coord ((reg_d1 (Reg.of_global hX) j).atPt.differentiableAt (by simp)) m (potIdx3 ν k)]
    unfold potIdx3
    unfold d2 at hz2
    simp only [hz1, hz2]
  have hdetg1 : detG1_at2 (jet 2 X 0) = 4 := by
    unfold detG1_at2 g3D_at2; rw [truncate_jet, hg1, Matrix.det_fin_three]; norm_num
  have hadjg1 : adjG1_at2 (jet 2 X 0) = ![![1, 0, 0], ![0, 4, 0], ![0, 0, 4]] := by
    unfold adjG1_at2 g3D_at2; rw [truncate_jet, hg1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three]
  have hL0 : L0_3D (jet 2 X 0) = L0Const3D := by
    ext s col
    fin_cases s <;> fin_cases col <;>
      simp [L0_3D, L0Const3D, g3D_at2, truncate_jet, hg0, hg1, hdetg1, hadjg1, gam2_3D, hdg,
        pair6, B3D, square_slot, l3D, v3D, U3D, Fin.sum_univ_three] <;> norm_num
  have he_vals :
      e3D 0 (jet 2 X 0) = -76800 ∧ e3D 1 (jet 2 X 0) = 153600 ∧ e3D 2 (jet 2 X 0) = -307200 ∧
      e3D 3 (jet 2 X 0) = -76800 ∧ e3D 4 (jet 2 X 0) = -307200 ∧ e3D 5 (jet 2 X 0) = 384000 := by
    unfold e3D
    rw [hL0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3),
        Matrix.det_fin_three, Fin.sum_univ_five, Fin.sum_univ_four, Matrix.submatrix_apply,
        _root_.id_eq]
       norm_num [L0Const3D, Fin.succAbove])
  have hE : E3D (jet 2 X 0) = EConst3D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E3D, EConst3D, he_vals] <;> norm_num
  have hdetE : detE3D (jet 2 X 0) = 57982058496000000 := by
    unfold detE3D; rw [hE, Matrix.det_fin_three]; simp [EConst3D]; norm_num
  have hQom : Q_om3D (jet 3 X 0) = 231928233984000000 := by
    simp only [Q_om3D, truncate_jet, hdetg1, hdetE]; norm_num
  exact ⟨hdetg1, hL0, he_vals.1, hE, hdetE, hQom⟩

lemma fderiv_const_along {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : E →L[ℝ] F} {f : F → G} {z₀ v : E} (hf : DifferentiableAt ℝ f (T z₀)) (hv : T v = 0) :
    fderiv ℝ (f ∘ T) z₀ v = 0 := by
  have h1 : HasFDerivAt (f ∘ T) ((fderiv ℝ f (T z₀)).comp T) z₀ := hf.hasFDerivAt.comp z₀ T.hasFDerivAt
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, hv, map_zero]

lemma fderiv_totalDeriv_high {k : ℕ} (l : Fin 3) {F : Tower 3 k (R 8) → ℝ} (hF : ContDiff ℝ ∞ F)
    {z₀ v : Tower 3 (k + 1) (R 8)} (hv : truncateTower (Nat.le_succ k) v = 0) :
    fderiv ℝ (totalDeriv l F) z₀ v =
      fderiv ℝ F (truncateTower (Nat.le_succ k) z₀) (rate 3 k (R 8) (basisVector l) v) := by
  let T := truncateTower (n := 3) (F := R 8) (Nat.le_succ k)
  let R := rate 3 k (R 8) (basisVector l)
  have h1 : HasFDerivAt (fun z => fderiv ℝ F (T z))
      ((fderiv ℝ (fderiv ℝ F) (T z₀)).comp T) z₀ :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (T z₀)).hasFDerivAt.comp z₀ T.hasFDerivAt
  have h2 : HasFDerivAt R R z₀ := R.hasFDerivAt
  have h3 := h1.clm_apply h2
  change fderiv ℝ (fun z => fderiv ℝ F (T z) (R z)) z₀ v = _
  rw [h3.fderiv]
  change T v = 0 at hv
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hv, map_zero, zero_apply, add_zero]
  rfl

lemma rate_jet_diff {k : ℕ} {X₀ X₁ : R 3 → R 8} (hX₀ : ContDiff ℝ ∞ X₀) (hX₁ : ContDiff ℝ ∞ X₁)
    (l : Fin 3) :
    rate 3 k (R 8) (basisVector l) (jet (k + 1) X₁ 0) -
      rate 3 k (R 8) (basisVector l) (jet (k + 1) X₀ 0) =
      rate 3 k (R 8) (basisVector l) (jet (k + 1) (X₁ - X₀) 0) := by
  rw [← map_sub]
  congr 1
  have hsub : jet (k + 1) (X₁ - X₀) 0 = jet (k + 1) X₁ 0 - jet (k + 1) X₀ 0 := by
    funext m
    exact iteratedFDeriv_sub_apply (hX₁.contDiffAt.of_le (by simp)) (hX₀.contDiffAt.of_le (by simp))
  exact hsub.symm

end ThreeDimNonvanishing

end ConformalDecomposition
end
