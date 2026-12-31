module

public import Fusion.Geometry.PlateSecant

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}

theorem central_height (hy : y ∈ Icc (-2*O.H.R) (2*O.H.R)) : y ∈ O.extent :=
  ⟨by linarith only [O.H.span,hy.1],by linarith only [O.H.span,hy.2]⟩

theorem plate_banks (hj : j ∈ Icc O.lo O.hi) :
    O.plate j (-2*O.H.R) ≤ -(O.H.R^2) ∧ O.H.R^2 ≤ O.plate j (2*O.H.R) := by
  have hr := O.H.span
  have hw : -2*O.H.R ≤ 2*O.H.R := by linarith
  change j ∈ Icc (31*O.H.R/80) (41*O.H.R/80) at hj
  rw [plate_form,plate_form]
  constructor
  · obtain ⟨hl,hu⟩ := abs_le.mp (plate_bow (central_height (O := O) ⟨le_rfl,hw⟩)).2
    have hs : (sin (O.k*O.plateSum (-2*O.H.R))/O.k)^2 ≤ O.H.R^2 := by
      unfold plateSum at *
      apply sq_le_sq' <;> linarith only [hr,hl,hu]
    have hd : (4*O.H.R)^2 ≤ (O.plateDiff j (-2*O.H.R))^2 := by
      apply pow_le_pow_left₀ (by positivity)
      unfold plateDiff
      linarith only [hr,hj.1]
    linarith only [hs,hd,sq_nonneg O.H.R]
  obtain ⟨hl,hu⟩ := abs_le.mp (plate_bow (central_height (O := O) ⟨hw,le_rfl⟩)).2
  have hs : (5*O.H.R)^2 ≤ (sin (O.k*O.plateSum (2*O.H.R))/O.k)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    unfold plateSum at *
    linarith only [hr,hl]
  have hd : (O.plateDiff j (2*O.H.R))^2 ≤ (3*O.H.R)^2 := by
    unfold plateDiff
    apply sq_le_sq' <;> linarith only [hr,hj.1,hj.2]
  linarith only [hs,hd,sq_nonneg O.H.R]

theorem foot_trim (hj : j ∈ Icc O.lo O.hi) (x : ℝ) :
    O.foot j x ∈ Icc (-2*O.H.R) (2*O.H.R) ∧
    O.plate j (O.foot j x) = Geometry.trim (O.H.R^2) x := by
  have h := abs_le.mp (trim_range (sq_nonneg O.H.R) x)
  obtain ⟨hl,hu⟩ := plate_banks hj
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc (by linarith only [O.H.span] :
    -2*O.H.R ≤ 2*O.H.R) (O.plate_smooth j).continuous.continuousOn
    (show Geometry.trim (O.H.R^2) x ∈ _ from ⟨hl.trans h.1,h.2.trans hu⟩)
  have ex : ∃ t ∈ O.extent, O.plate j t = Geometry.trim (O.H.R^2) x :=
    ⟨y,central_height hy,he⟩
  rw [foot,dite_eq_left ex]
  have hs := Classical.choose_spec ex
  exact ⟨(plate_strict hj).injOn hs.1 (central_height hy) (hs.2.trans he.symm) |>.symm ▸ hy,hs.2⟩

theorem foot_mem (hj : j ∈ Icc O.lo O.hi) (x : ℝ) : O.foot j x ∈ O.extent :=
  central_height (foot_trim hj x).1

theorem foot_exact (hj : j ∈ Icc O.lo O.hi) (hx : |x| ≤ O.H.R^2) :
    O.plate j (O.foot j x) = x := by
  rw [(foot_trim hj x).2,Geometry.trim,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

theorem foot_unique (hj : j ∈ Icc O.lo O.hi) (hx : |x| ≤ O.H.R^2) (hy : y ∈ O.extent)
    (he : O.plate j y = x) : y = O.foot j x :=
  (plate_strict hj).injOn hy (foot_mem hj x) (he.trans (foot_exact hj hx).symm)

theorem foot_continuous (hj : j ∈ Icc O.lo O.hi) : Continuous (O.foot j) := by
  let C : NNReal := ⟨O.H.R⁻¹,(inv_pos.mpr O.H.span).le⟩
  suffices LipschitzWith C (O.foot j) from this.continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  refine (plate_dist hj (foot_mem hj _) (foot_mem hj _)).trans ?_
  rw [(foot_trim hj _).2,(foot_trim hj _).2,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr O.H.span).le
  unfold Geometry.trim
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

end Fusion.Geometry.Optic
