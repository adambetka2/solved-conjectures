module

public import ConformalDecomposition.SquaredWeights

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set Metric
open Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.MongeAmpere
open Wave3.Pullbacks

namespace ConformalDecomposition

section Rescaling

variable {n a d : ℕ}

def rescaleMap (a d : ℕ) (r : ℝ) (X : R n → R (a + d)) (x : R n) : R (a + d) :=
  Fin.addCases
    (fun i => X (r • x) (Fin.castAdd d i))
    (fun k => r⁻¹ * X (r • x) (Fin.natAdd a k))

lemma rescaleMap_weight (r : ℝ) (X : R n → R (a + d)) (x : R n) (i : Fin a) :
    rescaleMap a d r X x (Fin.castAdd d i) = X (r • x) (Fin.castAdd d i) := by
  simp [rescaleMap]

lemma rescaleMap_potential (r : ℝ) (X : R n → R (a + d)) (x : R n) (k : Fin d) :
    rescaleMap a d r X x (Fin.natAdd a k) = r⁻¹ * X (r • x) (Fin.natAdd a k) := by
  simp [rescaleMap]

lemma contDiff_rescaleMap {r : ℝ} {X : R n → R (a + d)} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (rescaleMap a d r X) := by
  have hd : ContDiff ℝ ∞ (fun y : R n => r • y) := by fun_prop
  refine contDiff_pi.mpr fun idx => ?_
  refine Fin.addCases (fun i => ?_) (fun k => ?_) idx
  · have h1 : (fun x : R n => rescaleMap a d r X x (Fin.castAdd d i)) =
        fun x => X (r • x) (Fin.castAdd d i) := funext fun x => rescaleMap_weight r X x i
    rw [h1]
    exact (contDiff_pi.mp hX (Fin.castAdd d i)).comp hd
  · have h1 : (fun x : R n => rescaleMap a d r X x (Fin.natAdd a k)) =
        fun x => r⁻¹ * X (r • x) (Fin.natAdd a k) := funext fun x => rescaleMap_potential r X x k
    rw [h1]
    exact contDiff_const.mul
      ((contDiff_pi.mp hX (Fin.natAdd a k)).comp hd)

lemma reg_rescaleMap {r : ℝ} {X : R n → R (a + d)} {x : R n} (hX : Reg X (r • x)) :
    Reg (rescaleMap a d r X) x := by
  have hcont : ContinuousAt (fun y : R n => r • y) x :=
    by fun_prop
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ X (r • y) := hcont.eventually hX
  filter_upwards [hev] with y hy
  have hd : ContDiffAt ℝ ∞ (fun z : R n => r • z) y := by fun_prop
  refine contDiffAt_pi.mpr fun idx => ?_
  refine Fin.addCases (fun i => ?_) (fun k => ?_) idx
  · have h1 : (fun z : R n => rescaleMap a d r X z (Fin.castAdd d i)) =
        fun z => X (r • z) (Fin.castAdd d i) := funext fun z => rescaleMap_weight r X z i
    rw [h1]
    exact ((contDiffAt_pi.mp hy (Fin.castAdd d i)).comp y
      hd)
  · have h1 : (fun z : R n => rescaleMap a d r X z (Fin.natAdd a k)) =
        fun z => r⁻¹ * X (r • z) (Fin.natAdd a k) := funext fun z => rescaleMap_potential r X z k
    rw [h1]
    exact contDiffAt_const.mul ((contDiffAt_pi.mp hy (Fin.natAdd a k)).comp y
      hd)

lemma zDeriv_rescaleMap {r : ℝ} (hr : r ≠ 0) {X : R n → R (a + d)} {x : R n}
    (hX : ContDiffAt ℝ ∞ X (r • x)) (k : Fin d) (i : Fin n) :
    zDeriv (rescaleMap a d r X) k i x = zDeriv X k i (r • x) := by
  have hd : ContDiffAt ℝ ∞ (fun z : R n => r • z) x := by fun_prop
  have hdiff : DifferentiableAt ℝ (rescaleMap a d r X) x := by
    have hsm : ContDiffAt ℝ ∞ (rescaleMap a d r X) x := by
      refine contDiffAt_pi.mpr fun idx => ?_
      refine Fin.addCases (fun a₀ => ?_) (fun b₀ => ?_) idx
      · have h1 : (fun z : R n => rescaleMap a d r X z (Fin.castAdd d a₀)) =
            fun z => X (r • z) (Fin.castAdd d a₀) := funext fun z => rescaleMap_weight r X z a₀
        rw [h1]
        exact (contDiffAt_pi.mp hX (Fin.castAdd d a₀)).comp x hd
      · have h1 : (fun z : R n => rescaleMap a d r X z (Fin.natAdd a b₀)) =
            fun z => r⁻¹ * X (r • z) (Fin.natAdd a b₀) := funext fun z => rescaleMap_potential r X z b₀
        rw [h1]
        exact contDiffAt_const.mul
          ((contDiffAt_pi.mp hX (Fin.natAdd a b₀)).comp x hd)
    exact hsm.differentiableAt (by simp)
  have hdX : DifferentiableAt ℝ X (r • x) := hX.differentiableAt (by simp)
  have hdXk : DifferentiableAt ℝ (fun y => X y (Fin.natAdd a k)) (r • x) :=
    (contDiffAt_pi.mp hX (Fin.natAdd a k)).differentiableAt (by simp)
  unfold zDeriv
  rw [← d1_eval_coord hdiff i (Fin.natAdd a k), ← d1_eval_coord hdX i (Fin.natAdd a k)]
  have hfn : (fun y => rescaleMap a d r X y (Fin.natAdd a k)) =
      fun y => r⁻¹ • ((fun z => X z (Fin.natAdd a k)) ((r • ContinuousLinearMap.id ℝ (R n)) y)) := by
    funext y; simp [rescaleMap_potential]
  rw [hfn, d1]
  have hcomp : fderiv ℝ (fun y => (fun z => X z (Fin.natAdd a k)) ((r • ContinuousLinearMap.id ℝ (R n)) y)) x =
      (fderiv ℝ (fun z => X z (Fin.natAdd a k)) (r • x)).comp (r • ContinuousLinearMap.id ℝ (R n)) := by
    have hL := (r • ContinuousLinearMap.id ℝ (R n)).hasFDerivAt (x := x)
    have h1 := hdXk.hasFDerivAt.comp x hL
    exact h1.fderiv
  have hsmul : fderiv ℝ (fun y => r⁻¹ • ((fun z => X z (Fin.natAdd a k)) ((r • ContinuousLinearMap.id ℝ (R n)) y))) x =
      r⁻¹ • fderiv ℝ (fun y => (fun z => X z (Fin.natAdd a k)) ((r • ContinuousLinearMap.id ℝ (R n)) y)) x :=
    by
      rw [hcomp]
      exact ((hdXk.hasFDerivAt.comp x (r • ContinuousLinearMap.id ℝ (R n)).hasFDerivAt).const_smul r⁻¹).fderiv
  rw [hsmul, hcomp]
  change r⁻¹ * (fderiv ℝ (fun z => X z (Fin.natAdd a k)) (r • x)) (r • basisVector i) = _
  rw [map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  rfl

lemma sqPhi_rescaleMap {c : Assignment a d} {r : ℝ} (hr : r ≠ 0) {X : R n → R (a + d)} {x : R n}
    (hX : ContDiffAt ℝ ∞ X (r • x)) :
    sqPhi c (rescaleMap a d r X) x = sqPhi c X (r • x) := by
  funext i j
  unfold sqPhi
  refine Finset.sum_congr rfl fun k _ => ?_
  have hw : wVal c (rescaleMap a d r X) k x = wVal c X k (r • x) := by
    unfold wVal; cases c k <;> simp [rescaleMap_weight]
  rw [hw, zDeriv_rescaleMap hr hX k i, zDeriv_rescaleMap hr hX k j]

end Rescaling

end ConformalDecomposition
end
