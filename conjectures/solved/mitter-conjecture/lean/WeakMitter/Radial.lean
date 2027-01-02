module

public import WeakMitter.Eigenmodes

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}

namespace Axes

variable (U : Axes n) (s : Finset (Fin n)) (v : Point n)

def radial : Field n :=
  fun x => (1 / 2 : ℝ) * ∑ i ∈ s, (U.view x i + v i)^2

theorem radial_smooth : Smooth (U.radial s v) :=
  contDiff_const.mul (ContDiff.sum fun i _ =>
    ((U.view_smooth i).add contDiff_const).pow 2)

theorem dir_radial (k : Fin n) (x : Point n) :
    dirDeriv (U.axis k) (U.radial s v) x = if k ∈ s then U.view x k + v k else 0 := by
  have H : ∀ i, Smooth (fun y => (U.view y i + v i)^2) := fun i =>
    ((U.view_smooth i).add contDiff_const).pow 2
  unfold radial
  rw [dirDeriv_smul _ _ (ContDiff.sum (s := s) fun i _ => H i),
    dirDeriv_sum s _ (fun i y => (U.view y i + v i)^2) (fun i _ => H i)]
  simp_rw [dir_sq _ ((U.view_smooth _).add contDiff_const),
    dirDeriv_add _ (U.view_smooth _) contDiff_const, dir_const, add_zero, dir_view]
  simp [mul_ite]

theorem radial_pair :
    pairing (U.radial s v) (U.radial s v) = (2 : ℝ) • U.radial s v := by
  funext x
  rw [U.pairing_axes]
  simp only [dir_radial, Pi.smul_apply, smul_eq_mul, radial]
  rw [Finset.sum_subset (Finset.subset_univ s) (f := fun i =>
    (if i ∈ s then U.view x i + v i else (0 : ℝ)) * (if i ∈ s then U.view x i + v i else 0))
    (fun i _ hi => by simp [hi]) |>.symm]
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  exact Finset.sum_congr rfl fun i hi => by simp [hi, sq]

theorem radial_ne_zero (hs : s.Nonempty) : U.radial s v ≠ 0 := by
  intro he
  have hv := congrFun he (U.push fun i => 1 - v i)
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [radial, hc] at hv

theorem radial_mem {V : Field n → Prop} (hV : Closed V)
    {d b : Point n} {c : ℝ} (hg : V (U.diag d b c)) {z : ℝ} (hz : z ≠ 0) :
    V (U.radial (Finset.univ.filter fun i => d i = z) (fun i => b i / z)) := by
  classical
  obtain ⟨w, hw, hw', hmem⟩ :=
    U.modes_filter d b hV hg z ((Finset.univ.image d).erase z) (Finset.notMem_erase _ _)
  have H := hV.smul ((2 * z^2)⁻¹) hmem
  convert H using 1
  funext x
  simp only [radial, modes, Pi.smul_apply, smul_eq_mul, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : d i = z
  · rw [ite_eq_left hi, hi, hw]
    simp only [slope, hi]
    field_simp
  · have hi' := hw' (d i) (Finset.mem_erase.mpr ⟨hi, Finset.mem_image_of_mem d (Finset.mem_univ _)⟩)
    simp [hi, hi']

theorem affine_diag_zero (b : Point n) (c : ℝ) : IsAffine (U.diag 0 b c) := by
  refine ⟨U.push b, c, fun x => ?_⟩
  have he := U.view_dot (U.push b) x
  rw [view_push] at he
  simp [diag, he]

end Axes

theorem Model.radial_of_nonaffine (S : Model n m) (hS : S.finite)
    {V : Field n → Prop} (hV : Closed V) {g : Field n}
    (hg : S.Contains g) (hgV : V g) (hna : ¬ IsAffine g) :
    ∃ (U : Axes n) (s : Finset (Fin n)) (v : Point n),
      s.Nonempty ∧ V (U.radial s v) := by
  obtain ⟨U, d, b, c, rfl⟩ := S.diagonalize hS hg
  have hd : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hna ((show d = 0 from funext h).symm ▸ U.affine_diag_zero b c)
  obtain ⟨i, hi⟩ := hd
  exact ⟨U, Finset.univ.filter (fun j => d j = d i), (fun j => b j / d i), ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩, U.radial_mem hV hgV hi⟩

end WeakMitter
