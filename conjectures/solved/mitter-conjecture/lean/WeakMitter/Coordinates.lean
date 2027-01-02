module

public import WeakMitter.QuadraticWeights

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


def gradient (g : Field n) (x : Point n) : Point n := fun i => partialDeriv i g x

theorem gradient_smooth {g : Field n} (hg : Smooth g) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (gradient g) :=
  contDiff_pi.mpr fun i => contDiff_partialDeriv i hg

namespace Axes

variable (U : Axes n) (v : Point n)

def change (x : Point n) := U.push (x - v)

def back (x : Point n) := U.view x + v

@[simp] theorem change_back (x : Point n) : U.change v (U.back v x) = x := by
  rw [change, back, add_sub_cancel_right, push_view]

@[simp] theorem back_change (x : Point n) : U.back v (U.change v x) = x := by
  rw [back, change, view_push, sub_add_cancel]

theorem change_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (U.change v) :=
  (contDiff_pi.mpr U.push_smooth).comp (contDiff_id.sub contDiff_const)

theorem back_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (U.back v) :=
  (contDiff_pi.mpr U.view_smooth).add contDiff_const

theorem change_line (x : Point n) (i : Fin n) (t : ℝ) :
    U.change v (x + t • unitVec i) = U.change v x + t • U.axis i := by
  funext j
  simp only [change, push, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [show ∀ a b c : ℝ, a + b - c = a - c + b by intros; ring,
    mul_add, Finset.sum_add_distrib]
  simp [unitVec, Pi.single_apply, mul_ite]
  ring

theorem change_deriv {g : Field n} (hg : Smooth g) (i : Fin n) (x : Point n) :
    partialDeriv i (fun y => g (U.change v y)) x = dirDeriv (U.axis i) g (U.change v x) := by
  have H := hasDerivAt_line x (unitVec i) (hg.comp (U.change_smooth v)) 0
  have G := hasDerivAt_line (U.change v x) (U.axis i) hg 0
  simp only [Function.comp_def, change_line, zero_smul, add_zero] at H G
  have E := H.unique G
  have hd (g : Field n) (x : Point n) : dirDeriv (unitVec i) g x = partialDeriv i g x := by
    simp [dirDeriv, unitVec, Pi.single_apply, ite_mul]
  simpa only [hd] using E

theorem change_gradient {g : Field n} (hg : Smooth g) :
    gradient (fun y => g (U.change v y)) = fun x => U.view (gradient g (U.change v x)) :=
  funext fun x => funext fun i => U.change_deriv v hg i x

theorem change_divergence {f : Point n → Point n} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (x : Point n) :
    divergence (fun y => U.view (f (U.change v y))) x = divergence f (U.change v x) := by
  have he (i : Fin n) :
      partialDeriv i (fun y => U.view (f (U.change v y)) i) x =
      ∑ j, U.axis i j * U.view (gradient (fun w => f w j) (U.change v x)) i := by
    unfold view
    rw [partialDeriv_sum Finset.univ i (fun j y => U.axis i j * f (U.change v y) j)
      (fun j _ => contDiff_const.mul (((contDiff_pi.mp hf) j).comp (U.change_smooth v)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := (contDiff_pi.mp hf) j
    have hj' : Smooth (fun y => f (U.change v y) j) := hj.comp (U.change_smooth v)
    rw [deriv_const_mul _ _ hj']
    congr 1
    exact U.change_deriv v hj i x
  simp only [divergence, he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    congrFun (U.push_view (gradient (fun w => f w j) (U.change v x))) j

theorem change_laplacian {g : Field n} (hg : Smooth g) (x : Point n) :
    laplacian (fun y => g (U.change v y)) x = laplacian g (U.change v x) := by
  change divergence (gradient (fun y => g (U.change v y))) x = _
  rw [change_gradient U v hg]
  exact U.change_divergence v (gradient_smooth hg) x

def pull : SmoothFn n ≃ₗ[ℝ] SmoothFn n where
  toFun g := ⟨fun y => g.val (U.change v y),
    mem_smoothFn.mpr ((mem_smoothFn.mp g.2).comp (U.change_smooth v))⟩
  invFun g := ⟨fun y => g.val (U.back v y),
    mem_smoothFn.mpr ((mem_smoothFn.mp g.2).comp (U.back_smooth v))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv g := by
    ext x
    change g.val (U.change v (U.back v x)) = _
    rw [change_back]
  right_inv g := by
    ext x
    change g.val (U.back v (U.change v x)) = _
    rw [back_change]

def conjugate : Operator n ≃ₗ⁅ℝ⁆ Operator n := AlgEquiv.toLieEquiv
  (R := ℝ) (A₁ := Operator n) (A₂ := Operator n) ((U.pull v).conjAlgEquiv ℝ)

theorem conjugate_eq (P Q : Operator n)
    (h : ∀ φ : SmoothFn n, U.pull v (P φ) = Q (U.pull v φ)) :
    U.conjugate v P = Q := by
  apply LinearMap.ext
  intro φ
  change (U.pull v).conj P φ = _
  rw [LinearEquiv.conj_apply_apply, h, LinearEquiv.apply_symm_apply]

theorem conjugate_mul {g : Field n} (hg : Smooth g) :
    U.conjugate v (mulOp g hg) = mulOp (fun y => g (U.change v y))
      (hg.comp (U.change_smooth v)) :=
  U.conjugate_eq v _ _ (fun _ => rfl)

theorem change_radial (s : Block n) :
    (fun y => U.radial s v (U.change v y)) = quad s := by
  funext y
  simp [radial, change, quad]

end Axes

namespace Model

variable (S : Model n m) (U : Axes n) (v : Point n)

def transform : Model n m where
  f x := U.view (S.f (U.change v x))
  hf := (contDiff_pi.mpr U.view_smooth).comp (S.hf.comp (U.change_smooth v))
  h j x := S.h j (U.change v x)
  hh j := (S.hh j).comp (U.change_smooth v)

theorem transform_L : U.conjugate v S.L = (S.transform U v).L := by
  apply U.conjugate_eq
  intro φ
  ext x
  have hg := mem_smoothFn.mp φ.2
  have hd := U.view_dot (S.f (U.change v x)) (gradient φ.val (U.change v x))
  let g := fun y => φ.val (U.change v y)
  have he : ∑ i, U.view (S.f (U.change v x)) i * partialDeriv i g x =
      ∑ i, S.f (U.change v x) i * partialDeriv i φ.val (U.change v x) := by
    rw [← show ∑ i, U.view (S.f (U.change v x)) i * U.view (gradient φ.val (U.change v x)) i =
        ∑ i, S.f (U.change v x) i * partialDeriv i φ.val (U.change v x) from hd]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => _ * z) (U.change_deriv v hg i x)
  change 1/2 * laplacian φ.val (U.change v x) - _ - _ - _ =
    1/2 * laplacian g x - (∑ i, U.view (S.f (U.change v x)) i * partialDeriv i g x)
      - divergence (fun y => U.view (S.f (U.change v y))) x * g x - _
  rw [he, U.change_divergence v S.hf]
  unfold g
  rw [U.change_laplacian v hg]
  rfl

theorem transform_contains {g : Field n} (hg : S.Contains g) :
    (S.transform U v).Contains (fun x => g (U.change v x)) := by
  obtain ⟨hg, hm⟩ := hg
  have hle : S.algebra ≤ LieSubalgebra.comap (U.conjugate v).toLieHom
      (S.transform U v).algebra := by
    apply LieSubalgebra.lieSpan_le.mpr
    rintro P (rfl | ⟨j, rfl⟩)
    · change U.conjugate v S.L ∈ (S.transform U v).algebra
      rw [S.transform_L]
      exact (S.transform U v).L_mem
    · change U.conjugate v (mulOp (S.h j) (S.hh j)) ∈ (S.transform U v).algebra
      rw [U.conjugate_mul]
      exact (S.transform U v).obs_mem j
  refine ⟨hg.comp (U.change_smooth v), ?_⟩
  rw [← U.conjugate_mul v hg]
  exact hle hm

theorem transform_finite (hS : S.finite) : (S.transform U v).finite := by
  have hle : (S.transform U v).algebra ≤ LieSubalgebra.map
      (U.conjugate v).toLieHom S.algebra := by
    apply LieSubalgebra.lieSpan_le.mpr
    rintro P (rfl | ⟨j, rfl⟩)
    · exact ⟨_, S.L_mem, S.transform_L U v⟩
    · exact ⟨_, S.obs_mem j, U.conjugate_mul v (S.hh j)⟩
  have : Module.Finite ℝ S.algebra.toSubmodule := hS
  have hF := Module.Finite.map S.algebra.toSubmodule (U.conjugate v).toLinearEquiv.toLinearMap
  exact Submodule.finiteDimensional_of_le (S₁ := (S.transform U v).algebra.toSubmodule)
    (S₂ := Submodule.map (U.conjugate v).toLinearEquiv.toLinearMap S.algebra.toSubmodule) hle

theorem transform_radial {s : Block n} (hg : S.Contains (U.radial s v)) :
    (S.transform U v).Contains (quad s) := by
  rw [← U.change_radial v s]
  exact S.transform_contains U v hg

end Model

end WeakMitter
