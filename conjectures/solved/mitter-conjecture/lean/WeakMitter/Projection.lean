module

public import WeakMitter.Critical
public import WeakMitter.BlockLength

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


theorem part_deriv (s : Block n) {g : Field n} (hg : Smooth g)
    (hs : ∀ x, g (part s x) = g x) {j : Fin n} (hj : j ∉ s) (x : Point n) :
    partialDeriv j g x = 0 := by
  have he : (fun y => g (scale sᶜ 0 y)) = g := by
    funext y
    rw [scale_zero, compl_compl, hs]
  have h := deriv_scale sᶜ 0 hg j x
  rw [he, ite_eq_left (Finset.mem_compl.mpr hj), zero_mul] at h
  exact h

theorem part_line (s : Block n) (t : ℝ) (x v : Point n) :
    part s (x + t • v) = part s x + t • part s v := by
  funext i
  by_cases hi : i ∈ s <;> simp [part, hi]

namespace Axes

variable (U : Axes n) (d b : Point n) (c : ℝ)

theorem view_unit (i j : Fin n) : U.view (unitVec i) j = U.axis j i := by
  simp [view, unitVec, Pi.single_apply, mul_ite]

theorem view_axis (i j : Fin n) : U.view (U.axis i) j = if j = i then 1 else 0 :=
  U.axis_dot j i

theorem pure_diag (x : Point n) : U.diag d 0 0 x = U.second d x := by
  simp [diag, second]

theorem homogeneous_diag
    (h : ∀ t : ℝ, ∀ x : Point n, U.diag d b c (t • x) = t^2 * U.diag d b c x) :
    U.diag d b c = U.diag d 0 0 := by
  funext x
  rw [pure_diag]
  have he (t : ℝ) := U.diag_line d b c 0 x t
  simp only [zero_add, h] at he
  linarith [he 0, he 1, he (-1)]

theorem diag_at_axis (i j : Fin n) :
    partialDeriv j (U.diag d 0 0) (U.axis i) = d i * U.axis i j := by
  rw [← dir_unit, U.diag_direction]
  simp [first, slope, view_axis, view_unit, mul_ite, ite_mul]

def project (u : Block n) (x : Point n) : Point n := U.push (part u (U.view x))

theorem view_project (u : Block n) (x : Point n) :
    U.view (U.project u x) = part u (U.view x) := U.view_push _

theorem project_fixed {u : Block n} {v : Point n} (hv : part u (U.view v) = U.view v) :
    U.project u v = v := by
  rw [project, hv, push_view]

theorem project_idem (u : Block n) (x : Point n) : U.project u (U.project u x) =
    U.project u x := by
  apply U.project_fixed
  rw [view_project, part_idem]

theorem project_line (u : Block n) (x v : Point n) (t : ℝ) :
    U.project u (x + t • v) = U.project u x + t • U.project u v := by
  have hinj : Function.Injective U.view := Function.LeftInverse.injective U.push_view
  apply hinj
  have h : U.view (x + t • v) = U.view x + t • U.view v := funext (U.view_line x v t)
  rw [view_project, h, part_line]
  funext i
  rw [view_line, view_project, view_project]
  rfl

theorem project_deriv (u : Block n) (x : Point n) (j : Fin n) :
    partialDeriv j (U.radial u 0) x = U.project u x j := by
  let p := fun i => partialDeriv i (U.radial u 0) x
  have h : U.view p = part u (U.view x) := by
    funext i
    change dirDeriv (U.axis i) (U.radial u 0) x = _
    rw [dir_radial, Pi.zero_apply, add_zero]
    rfl
  change p j = U.push (part u (U.view x)) j
  rw [← h, push_view]

theorem project_support {s u : Block n} (hs : ∀ x, U.diag d 0 0 (part s x) = U.diag d 0 0 x)
    (hu : ∀ i ∈ u, d i ≠ 0) (x : Point n) :
    part s (U.project u x) = U.project u x := by
  funext j
  by_cases hj : j ∈ s
  · rw [part_mem s hj]
  rw [part_notMem s hj, project, push]
  symm
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ u
  · have h := part_deriv s (U.diag_smooth d 0 0) hs hj (U.axis i)
    rw [diag_at_axis] at h
    rw [(mul_eq_zero.mp h).resolve_left (hu i hi), zero_mul]
  · rw [part_notMem u hi, mul_zero]

theorem project_weight {s u : Block n}
    (hs : ∀ x, part s (U.project u x) = U.project u x) :
    radialDeriv s (U.radial u 0) = (2 : ℝ) • U.radial u 0 := by
  funext x
  have H := U.view_dot x (U.project u x)
  rw [view_project] at H
  have he : ∑ i, U.view x i * part u (U.view x) i = dot u (U.view x) (U.view x) := by
    simp only [mul_comm (U.view x _)]
    exact dot_part _ _ _
  rw [he, dot_self] at H
  simp only [radialDeriv, project_deriv, Pi.smul_apply, smul_eq_mul, radial, Pi.zero_apply,
    add_zero]
  change dot s x (U.project u x) = 2 * quad u (U.view x)
  rw [H, dot_flip, ← dot_part, hs]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem diag_shift {u : Block n} {z : ℝ} (hu : ∀ i ∈ u, d i = z) (x v : Point n)
    (hv : U.project u v = v) (t : ℝ) :
    U.diag d 0 0 (x + t • v) =
    U.diag d 0 0 x + z * (t * dot u (U.view x) (U.view v) + t^2 * quad u (U.view v)) := by
  have hs : part u (U.view v) = U.view v := by rw [← view_project, hv]
  have hz (i : Fin n) (hi : i ∉ u) : U.view v i = 0 := by
    have H := congrFun hs i
    rwa [part_notMem u hi, eq_comm] at H
  rw [pure_diag, pure_diag, ← sub_eq_iff_eq_add']
  unfold second dot quad
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (Finset.subset_univ u)
    (f := fun i => d i * (U.view (x + t • v) i)^2 - d i * (U.view x i)^2)
    (fun i _ hi => by rw [view_line, hz i hi]; ring)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [view_line, hu i hi]; ring

end Axes

end WeakMitter
