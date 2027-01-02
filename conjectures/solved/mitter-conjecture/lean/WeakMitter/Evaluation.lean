module

public import WeakMitter.Gauge

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


theorem coord_laplacian (i : Fin n) (x : Point n) : laplacian (fun y => y i) x = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [funext (partialDeriv_coord j i), partialDeriv_const]

def coordOp (i : Fin n) := mulOp (fun y => y i) (contDiff_coord i)

def coordinateBracket (i : Fin n) : Operator n →ₗ[ℝ] Operator n where
  toFun P := ⁅P, coordOp i⁆
  map_add' _ _ := add_lie _ _ _
  map_smul' t _ := smul_lie t _ _

def offset (s : Block n) (i : Fin n) : ℝ := if i ∈ s then 1 else 0

def EulerWeight (s : Block n) (a : ℝ) (g : Field n) : Prop :=
  ∀ x, radialDeriv s g x = a * g x

theorem coord_weight (s : Block n) (i : Fin n) :
    EulerWeight s (offset s i) (fun x => x i) := by
  intro x
  simp [radialDeriv, partialDeriv_coord, mul_ite, offset, ite_mul]

theorem EulerWeight.derivative {s : Block n} {a : ℝ} {g : Field n} (hg : Smooth g)
    (h : EulerWeight s a g) (i : Fin n) :
    EulerWeight s (a - offset s i) (partialDeriv i g) := by
  intro x
  have he : radialDeriv s g = fun y => a * g y := funext h
  have hd : partialDeriv i (radialDeriv s g) x = a * partialDeriv i g x := by
    rw [he, deriv_const_mul i a hg]
  have h₀ : partialDeriv i (radialDeriv s g) x =
      offset s i * partialDeriv i g x + radialDeriv s (partialDeriv i g) x := by
    unfold radialDeriv
    rw [partialDeriv_sum s i (fun j y => y j * partialDeriv j g y)
      (fun j _ => (contDiff_coord j).mul (contDiff_partialDeriv j hg))]
    have hterm (j : Fin n) :
        partialDeriv i (fun y => y j * partialDeriv j g y) x =
        (if j = i then partialDeriv i g x else 0) +
          x j * partialDeriv j (partialDeriv i g) x := by
      rw [partialDeriv_mul _ (contDiff_coord j) (contDiff_partialDeriv j hg),
        partialDeriv_comm i j hg, partialDeriv_coord]
      split_ifs with hji
      · subst j
        ring
      · ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', offset, ite_mul, one_mul, zero_mul]
  linarith

theorem EulerWeight.mul {s : Block n} {a b : ℝ} {g k : Field n}
    (hg : Smooth g) (hk : Smooth k) (h : EulerWeight s a g) (h' : EulerWeight s b k) :
    EulerWeight s (a + b) (fun y => g y * k y) := by
  intro x
  rw [radialDeriv_eq, dir_mul _ hg hk, ← radialDeriv_eq, ← radialDeriv_eq, h x, h' x]
  ring

theorem EulerWeight.sum {s : Block n} {a : ℝ} {ι : Type*} (I : Finset ι)
    (g : ι → SmoothFn n) (h : ∀ i ∈ I, EulerWeight s a (g i).val) :
    EulerWeight s a (∑ i ∈ I, g i).val := by
  have he : (∑ i ∈ I, g i).val = (fun x => ∑ i ∈ I, (g i).val x) :=
    funext (coe_sum_smoothFn I g)
  intro x
  rw [he, radialDeriv_eq, dirDeriv_sum I _ (fun i => (g i).val)
    (fun i _ => mem_smoothFn.mp (g i).2), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (radialDeriv_eq s _ _).symm.trans (h i hi x)

namespace Model

variable (S : Model n m) (s : Block n)

def evaluate : Operator n →ₗ[ℝ] SmoothFn n where
  toFun P := ⟨fun x => (P (S.positive s)).val x / (S.positive s).val x, mem_smoothFn.mpr
    ((mem_smoothFn.mp (P (S.positive s)).2).div
      (mem_smoothFn.mp (S.positive s).2) (S.positive_ne s))⟩
  map_add' P Q := by
    ext x
    exact add_div _ _ _
  map_smul' t P := by
    ext x
    exact mul_div_assoc _ _ _

theorem evaluate_eq (P : Operator n) :
    (P (S.positive s)).val = fun y => (S.evaluate s P).val y * (S.positive s).val y :=
  funext fun y => (div_mul_cancel₀ _ (S.positive_ne s y)).symm

def velocity (i : Fin n) : Operator n →ₗ[ℝ] SmoothFn n :=
  (S.evaluate s).comp (coordinateBracket i)

def adjusted : Operator n →ₗ[ℝ] SmoothFn n :=
  S.evaluate s - ∑ i, (derivativeOp i).comp (S.velocity s i)

def outward : Operator n →ₗ[ℝ] SmoothFn n :=
  ∑ i ∈ sᶜ, (coordOp i).comp (S.velocity s i)

theorem adjusted_apply (P : Operator n) (x : Point n) :
    (S.adjusted s P).val x = (S.evaluate s P).val x -
      ∑ i, partialDeriv i (S.velocity s i P).val x := by
  simp only [adjusted, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  change _ - (∑ i, derivativeOp i (S.velocity s i P)).val x = _
  rw [coe_sum_smoothFn]
  simp only [derivativeOp_val]

theorem outward_apply (P : Operator n) (x : Point n) :
    (S.outward s P).val x = ∑ i ∈ sᶜ, x i * (S.velocity s i P).val x := by
  simp only [outward, LinearMap.sum_apply, LinearMap.comp_apply, coe_sum_smoothFn]
  rfl

theorem outward_mul {g : Field n} (hg : Smooth g) : S.outward s (mulOp g hg) = 0 := by
  ext x
  rw [S.outward_apply]
  apply Finset.sum_eq_zero
  intro i _
  have he : S.velocity s i (mulOp g hg) = 0 := by
    change S.evaluate s ⁅mulOp g hg, coordOp i⁆ = 0
    rw [coordOp, mulOp_commute, map_zero]
  rw [he]
  exact mul_zero _

end Model

namespace Dilation

variable {S : Model n m} {s : Block n} (R : Dilation S s)

theorem H_coord (i : Fin n) : ⁅R.H.val, coordOp i⁆ = offset s i • coordOp i := by
  change ⁅⁅S.L, R.e.val⁆, coordOp i⁆ = _
  rw [R.radial, coordOp, double_bracket, ← mulOp_smul]
  congr 1
  rw [quad_radial]
  exact funext (coord_weight s i)

theorem evaluation_weight {P : Operator n} {a : ℝ} (h : ⁅R.H.val, P⁆ = a • P) :
    EulerWeight s a (S.evaluate s P).val := by
  intro x
  have H := congrArg (fun T : Operator n => (T (S.positive s)).val x) h
  change (R.H.val (P (S.positive s))).val x -
    (P (R.H.val (S.positive s))).val x = a * (P (S.positive s)).val x at H
  rw [R.H_action, R.H_positive, map_smul] at H
  change _ - (1 / 2 * (s.card : ℝ)) * (P (S.positive s)).val x = _ at H
  rw [S.evaluate_eq s P, radialDeriv_eq, dir_mul _
    (mem_smoothFn.mp (S.evaluate s P).2) (mem_smoothFn.mp (S.positive s).2),
    ← radialDeriv_eq, ← radialDeriv_eq, S.positive_radial] at H
  apply mul_right_cancel₀ (S.positive_ne s x)
  linarith

theorem velocity_weight {P : S.algebra} {a : ℝ} (h : ⁅R.H, P⁆ = a • P) (i : Fin n) :
    EulerWeight s (a + offset s i) (S.velocity s i P.val).val := by
  apply R.evaluation_weight (P := ⁅P.val, coordOp i⁆)
  have he : ⁅R.H.val, P.val⁆ = a • P.val := congrArg Subtype.val h
  rw [leibniz_lie, he, R.H_coord, smul_lie, lie_smul, add_smul]

theorem adjusted_weight {P : S.algebra} {a : ℝ} (h : ⁅R.H, P⁆ = a • P) :
    EulerWeight s a (S.adjusted s P.val).val := by
  have h₀ := R.evaluation_weight (P := P.val) (a := a) (congrArg Subtype.val h)
  let F := fun i => derivativeOp i (S.velocity s i P.val)
  have h₁ : EulerWeight s a (∑ i, F i).val := by
    apply EulerWeight.sum
    intro i _
    unfold F
    rw [derivativeOp_val]
    have H := (R.velocity_weight h i).derivative (mem_smoothFn.mp (S.velocity s i P.val).2) i
    rwa [add_sub_cancel_right] at H
  intro x
  have he : (S.adjusted s P.val).val =
      fun y => (S.evaluate s P.val).val y - (∑ i, F i).val y := by
    simp only [Model.adjusted, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    rfl
  rw [he]
  have hh : radialDeriv s
      (fun y => (S.evaluate s P.val).val y - (∑ i, F i).val y) x =
      radialDeriv s (S.evaluate s P.val).val x - radialDeriv s (∑ i, F i).val x := by
    simp only [radialDeriv, partialDeriv_sub _ (mem_smoothFn.mp (S.evaluate s P.val).2)
      (mem_smoothFn.mp (∑ i, F i).2), mul_sub, Finset.sum_sub_distrib]
  rw [hh, h₀ x, h₁ x, mul_sub]

theorem outward_weight {P : S.algebra} {a : ℝ} (h : ⁅R.H, P⁆ = a • P) :
    EulerWeight s a (S.outward s P.val).val := by
  simp only [Model.outward, LinearMap.sum_apply, LinearMap.comp_apply]
  apply EulerWeight.sum
  intro i hi
  have H := (coord_weight s i).mul (contDiff_coord i)
    (mem_smoothFn.mp (S.velocity s i P.val).2) (R.velocity_weight h i)
  rw [show offset s i = 0 from ite_eq_right (Finset.mem_compl.mp hi), zero_add, add_zero] at H
  exact H

end Dilation

end WeakMitter
