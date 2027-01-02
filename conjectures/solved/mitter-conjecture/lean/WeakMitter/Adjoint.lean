module

public import WeakMitter.Evaluation

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


theorem laplacian_sub {u v : Field n} (hu : Smooth u) (hv : Smooth v) (x : Point n) :
    laplacian (fun y => u y - v y) x = laplacian u x - laplacian v x := by
  simp only [laplacian, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [funext (partialDeriv_sub i hu hv), partialDeriv_sub _ (contDiff_partialDeriv i hu)
    (contDiff_partialDeriv i hv)]

theorem laplacian_mul_const {u : Field n} (hu : Smooth u) (c : ℝ) (x : Point n) :
    laplacian (fun y => c * u y) x = c * laplacian u x := by
  simp only [laplacian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [funext (deriv_const_mul i c hu), deriv_const_mul i c (contDiff_partialDeriv i hu)]

namespace Model

variable (S : Model n m) (s : Block n)

def drift (x : Point n) : Point n := fun i => (S.velocity s i S.L).val x

def killing (x : Point n) : ℝ :=
  (S.adjusted s S.L).val x + (1/2 : ℝ) * ∑ j, (S.h j x)^2

def adjoint (g : Field n) : Field n := fun x =>
  (1/2 : ℝ) * laplacian g x - dirDeriv (S.drift s x) g x + S.killing s x * g x

theorem drift_smooth (i : Fin n) : Smooth (fun x => S.drift s x i) :=
  mem_smoothFn.mp (S.velocity s i S.L).property

theorem bracket_coord (i : Fin n) (φ : SmoothFn n) (x : Point n) :
    (⁅S.L, coordOp i⁆ φ).val x = partialDeriv i φ.val x - S.f x i * φ.val x := by
  rw [coordOp, bracket_zakai_mulOp, coord_laplacian]
  simp [partialDeriv_coord, mul_ite, ite_mul]
  ring

theorem drift_relation (i : Fin n) (x : Point n) :
    partialDeriv i (S.positive s).val x = (S.f x i + S.drift s x i) * (S.positive s).val x := by
  have he := S.bracket_coord i (S.positive s) x
  rw [S.evaluate_eq s ⁅S.L, coordOp i⁆] at he
  change S.drift s x i * (S.positive s).val x = _ at he
  linarith

theorem drift_gauge (i : Fin n) (x : Point n) :
    S.drift s x i = partialDeriv i (S.gauge s) x - S.f x i := by
  have he := S.drift_relation s i x
  rw [S.positive_deriv] at he
  apply mul_right_cancel₀ (S.positive_ne s x)
  linarith

theorem drift_tangent (x : Point n) : dot s x (S.drift s x) = 0 := by
  have h := S.gauge_radial s x
  unfold radialDeriv dot at h
  simp only [dot, drift_gauge, mul_sub, Finset.sum_sub_distrib, h, sub_self]

theorem drift_outward (x : Point n) :
    dot sᶜ x (S.drift s x) = (S.outward s S.L).val x := (S.outward_apply s S.L x).symm

theorem laplace_relation (x : Point n) :
    laplacian (S.positive s).val x =
      (divergence S.f x + divergence (S.drift s) x) * (S.positive s).val x +
        (dirDeriv (S.f x) (S.positive s).val x + dirDeriv (S.drift s x) (S.positive s).val x) := by
  simp only [laplacian, divergence, dirDeriv, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [funext (S.drift_relation s i), partialDeriv_mul _
    (((contDiff_pi.mp S.hf) i).add (S.drift_smooth s i))
    (mem_smoothFn.mp (S.positive s).property),
    deriv_sum _ ((contDiff_pi.mp S.hf) i) (S.drift_smooth s i), S.drift_relation]
  ring

theorem positive_eq (x : Point n) : S.adjoint s (S.positive s).val x = 0 := by
  have hL := congrFun (S.evaluate_eq s S.L) x
  change 1/2 * laplacian (S.positive s).val x -
    dirDeriv (S.f x) (S.positive s).val x - divergence S.f x * (S.positive s).val x -
      1/2 * (∑ j, (S.h j x)^2) * (S.positive s).val x = _ at hL
  have he : (S.adjusted s S.L).val x = (S.evaluate s S.L).val x - divergence (S.drift s) x :=
    S.adjusted_apply s S.L x
  rw [adjoint, killing, he]
  linarith [S.laplace_relation s x]

theorem adjoint_compare {g : Field n} (hg : Smooth g) (c : ℝ) (x : Point n) :
    S.adjoint s (fun y => g y - c * (S.positive s).val y) x = S.adjoint s g x := by
  have h := mem_smoothFn.mp (S.positive s).property
  have hd : dirDeriv (S.drift s x) (fun y => g y - c * (S.positive s).val y) x =
      dirDeriv (S.drift s x) g x - c * dirDeriv (S.drift s x) (S.positive s).val x := by
    simp only [dirDeriv, partialDeriv_sub _ hg (contDiff_const.mul h), deriv_const_mul _ c h,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have he := S.positive_eq s x
  unfold adjoint at he ⊢
  rw [laplacian_sub hg (contDiff_const.mul h), laplacian_mul_const h, hd]
  linarith [congrArg (fun t => c * t) he]

end Model

end WeakMitter
