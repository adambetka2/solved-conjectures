module

public import WeakMitter.Projection

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


namespace Axes

variable (U : Axes n) (d : Point n) {s u : Block n} {a : Point n}

theorem axis_selected {i : Fin n} (hi : i ∈ u) : U.project u (U.axis i) = U.axis i := by
  apply U.project_fixed
  funext j
  by_cases hj : j = i
  · subst j
    rw [part_mem u hi]
  · simp [part, view_axis, hj]

theorem selected_axis_sq {i : Fin n} (hi : i ∈ u) :
    quad u (U.view (U.axis i)) = 1 / 2 := by
  simp [quad, view_axis, ite_pow, hi]

theorem detect_mode {z : ℝ} (hz : z ≠ 0) (hu : ∀ i ∈ u, d i = z)
    (hs : ∀ y, part s (U.project u y) = U.project u y) (ha : part s a = a)
    (h : ∀ (t : ℝ) (x : Point n), part s x + t • U.project u x = a → U.diag d 0 0 x = 0) :
    u = ∅ := by
  have h0 := h 0 a (by rw [ha, zero_smul, add_zero])
  have h₁ := h 1 (a + (-(1/2) : ℝ) • U.project u a) (by
    rw [part_line, ha, hs, project_line, project_idem]
    module)
  rw [U.diag_shift d hu _ _ (U.project_idem u a), h0, zero_add] at h₁
  have he := (mul_eq_zero.mp h₁).resolve_left hz
  have hx : dot u (U.view a) (U.view (U.project u a)) =
      2 * quad u (U.view (U.project u a)) := by
    rw [← dot_self, view_project]
    exact Finset.sum_congr rfl fun j hj => by rw [part_mem u hj]
  rw [hx] at he
  have ht : quad u (U.view (U.project u a)) = 0 := by linarith
  have hv : U.project u a = 0 := by
    rw [view_project] at ht
    have H := block_eq u (part u (U.view a))
    rw [ht, mul_zero, blockSq, part_idem] at H
    rw [project, lengthSq_zero H]
    ext i
    simp [push]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hi' := U.axis_selected hi
  have hs' : part s (U.axis i) = U.axis i := by simpa [hi'] using hs (U.axis i)
  have hc (t : ℝ) : U.diag d 0 0 (a + t • U.axis i) = 0 :=
    h (-1) _ (by rw [part_line, ha, hs', project_line, hv, hi']; module)
  have H (t : ℝ) := U.diag_shift d hu a _ hi' t
  simp only [hc, h0, zero_add, U.selected_axis_sq hi] at H
  apply hz
  linarith [H 1, H (-1)]

theorem detect (hs : ∀ y, U.diag d 0 0 (part s y) = U.diag d 0 0 y)
    (ha : part s a = a)
    (h : ∀ z : ℝ, z ≠ 0 → ∀ u : Block n, u = Finset.univ.filter (fun i => d i = z) →
      (∀ y, part s (U.project u y) = U.project u y) →
      ∀ (t : ℝ) (x : Point n), part s x + t • U.project u x = a → U.diag d 0 0 x = 0) :
    U.diag d 0 0 = 0 := by
  have hd : d = 0 := by
    funext i
    change d i = 0
    by_contra hn
    let u := Finset.univ.filter (fun j => d j = d i)
    have hu : ∀ j ∈ u, d j = d i := fun j hj => (Finset.mem_filter.mp hj).2
    have hs' := U.project_support d (u := u) hs (fun j hj => by rw [hu j hj]; exact hn)
    have he := U.detect_mode d hn hu hs' ha (h _ hn _ rfl hs')
    exact (show u.Nonempty from ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).ne_empty he
  rw [hd]
  funext x
  simp [diag]

end Axes

end WeakMitter
