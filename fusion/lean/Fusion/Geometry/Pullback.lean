module

public import Fusion.Geometry.FieldDerivative

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Transport CellTest

namespace Magnet

variable (B : Magnet) (x y : ℝ) (hk : 0 < B.k) {f : Test}

def step (t : ℝ) : ℝ :=
  (sin (B.k * (B.X₀ x y + B.Y₀ x y + 2 * t)) -
    sin (B.k * (B.X₀ x y + B.Y₀ x y))) / (2 * B.k)

theorem step_zero : B.step x y 0 = 0 := by simp [step]

include hk in
theorem step_speed (t : ℝ) :
    HasDerivAt (B.step x y) (cos (B.k * (B.X₀ x y + B.Y₀ x y + 2 * t))) t := by
  have ht := (((hasDerivAt_id' t).const_mul 2).const_add (B.X₀ x y + B.Y₀ x y)).const_mul B.k
  convert (ht.sin.sub_const (sin (B.k * (B.X₀ x y + B.Y₀ x y)))).div_const (2 * B.k) using 1
  · rfl
  · field_simp

include hk in
theorem step_accel :
    HasDerivAt (deriv (B.step x y)) (-2 * B.k ^ 2 * (B.X x y + B.Y x y)) 0 := by
  rw [funext fun t => (B.step_speed x y hk t).deriv]
  have ht := (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add (B.X₀ x y + B.Y₀ x y)).const_mul B.k
  have hd := ht.cos
  simp only [mul_zero,add_zero, B.sum_sine x y hk] at hd
  convert hd using 1
  ring

theorem straight_diagonal (f : Test) :
    (fun t => B.lift f (x + t * gain B.m) (y - t * adjoint B.m)) =
      Island.diagonal (B.X x y) (B.Y x y) (-1) f := by
  funext t
  have h₁ :
      B.X₀ (x + t * gain B.m) (y - t * adjoint B.m) = B.X₀ x y + t := by
    unfold X₀ coordinate gain adjoint
    field_simp
    ring
  have h₂ :
      B.Y₀ (x + t * gain B.m) (y - t * adjoint B.m) = B.Y₀ x y - t := by
    unfold Y₀ stable gain adjoint
    field_simp
    ring
  unfold lift Island.diagonal X Y bentX bentY bend
  rw [h₁,h₂,show B.X₀ x y + t + (B.Y₀ x y - t) = B.X₀ x y + B.Y₀ x y by ring]
  congr 2 <;> ring

include hk in
theorem curved_diagonal (f : Test) :
    (fun t => B.lift f (x + t * adjoint B.m) (y + t * gain B.m)) =
      Island.diagonal (B.X x y) (B.Y x y) 1 f ∘ B.step x y := by
  funext t
  have h₁ :
      B.X₀ (x + t * adjoint B.m) (y + t * gain B.m) = B.X₀ x y + t := by
    unfold X₀ coordinate gain adjoint
    field_simp
    ring
  have h₂ :
      B.Y₀ (x + t * adjoint B.m) (y + t * gain B.m) = B.Y₀ x y + t := by
    unfold Y₀ stable gain adjoint
    field_simp
    ring
  rw [Function.comp_apply]
  unfold lift Island.diagonal X Y bentX bentY bend step
  rw [h₁,h₂,show B.X₀ x y + t + (B.Y₀ x y + t) = B.X₀ x y + B.Y₀ x y + 2 * t by ring]
  congr 2 <;> field_simp <;> ring

include hk in
theorem second_diagonal {d : ℝ → ℝ} (hd : ContDiff ℝ 2 d) :
    deriv (deriv (d ∘ B.step x y)) 0 =
      heightSq B.k (B.X x y) (B.Y x y) * deriv (deriv d) 0 -
        2 * B.k ^ 2 * (B.X x y + B.Y x y) * deriv d 0 := by
  have he (t : ℝ) : deriv (d ∘ B.step x y) t =
      deriv d (B.step x y t) * deriv (B.step x y) t :=
    deriv_comp t (hd.differentiable (by decide) _) (B.step_speed x y hk t).differentiableAt
  have hh : ContDiff ℝ 1 (deriv d) := hd.deriv'
  have ht := ((hh.differentiable one_ne_zero _).hasDerivAt.comp 0 (B.step_speed x y hk 0)).mul
    (B.step_accel x y hk)
  rw [funext he, ← B.cosine_sq x y hk]
  refine ht.deriv.trans ?_
  simp only [Function.comp_apply, step_zero, (B.step_speed x y hk 0).deriv, mul_zero, add_zero, h]
  ring

include hk in
theorem transverse_test (hf : ContDiff ℝ 2 f) :
    B.transverse (B.lift f) x y =
      (1 + B.m ^ 2) * Island.perpendicular B.k f (B.X x y) (B.Y x y) := by
  have hd : ContDiff ℝ 2 (Island.diagonal (B.X x y) (B.Y x y) 1 f) :=
    hf.comp ((contDiff_const.add contDiff_id).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_id)))
  rw [transverse, B.curved_diagonal x y hk, B.straight_diagonal,
    B.second_diagonal x y hk hd, Island.perpendicular]
  ring

end Magnet

theorem physical_operator : PullbackTarget := by
  intro B hk ℓ a₀ hl _ f hf x y
  rw [Magnet.walk, B.parallel_test x y hk hl hf, B.transverse_test x y hk hf, layer, mul_pow,
    sq_sqrt (by positivity), Magnet.inverseGuide]
  ring

end Fusion.Geometry
