module

public import Fusion.Transport.UniformGuide

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Axis

variable {S : Cell} {θ Θ β r x : ℝ} {n : ℕ}

theorem axis_total (hw : S.scale β n) (hm : S.m = 0) (hc : S.c = 0) (hθ : 0 ≤ θ) :
    S.extended θ 0 = 1 := by
  obtain ⟨hl,hu⟩ := S.extended_bounds hθ 0
  refine le_antisymm hu ?_
  by_contra! h
  let t := (1-S.extended θ 0)/2
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨by unfold t; linarith, by unfold t; linarith⟩
  let k := β*t^n / 2
  have hk : 0 < k := by unfold k; have := ht.1; have := hw.1; positivity
  let ρ := S.Q*k/2
  have hρ : 0 < ρ := half_pos (mul_pos S.depth hk)
  let f := fun x => lowLabel ρ ((x-0)*S.Q)
  have hf : Continuous f := (lowLabel_cont _).comp
    ((continuous_id.sub continuous_const).mul continuous_const)
  have he : S.incident f ≤ t := Geometry.Source.slice_mass S 0 hρ ht hk
    (S.scale_width hw (by unfold k; linarith)) (by unfold ρ; linarith)
  have hp := (S.extended_compare hθ 0
    (show Continuous (fun x => 1 - f x) from continuous_const.sub hf) (continuous_const (y := 1))
    (fun x hx => by
      have hh := extended_range (S := S) hθ 0 (S.in_cell hx).1 (S.in_cell hx).2
      refine ⟨?_,hh.2⟩
      by_cases hz : x = 0
      · have hv : f x = 1 := lowLabel_full hρ (by simp [hz,hρ.le])
        rw [hv,sub_self]
        exact hh.1
      · have hg : S.sourceY x = 0 := by simp [Cell.sourceY,hc,hm]
        rw [extendedShare,ite_eq_left ⟨hg,hz,Or.inl rfl⟩]
        exact sub_le_self _ (lowLabel_range _ _).1)).1
  rw [S.incident_sub continuous_const hf,S.incident_const] at hp
  unfold t at he
  linarith

theorem angle_gap (S : Cell) (hr : 0 < r) (ha : S.a ≤ S.R) (hx : |x|+r ≤ S.R) :
    r/(2*S.R) ≤ S.N - |angle S.a x| := by
  have hs := S.span
  have hh : |x| < S.R := by linarith
  obtain ⟨c,hc,hd⟩ := exists_hasDerivAt_eq_slope (angle S.a)
    (fun u => (√(S.a^2+u^2))⁻¹) hh (angle_smooth S.a).continuous.continuousOn
    (fun u _ => angle_derivative S.layer u)
  have hcp : 0 ≤ c := (abs_nonneg x).trans hc.1.le
  have hl := S.layer
  have hv : √(S.a^2+c^2) ≤ 2*S.R := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [pow_le_pow_left₀ hl.le ha 2,pow_le_pow_left₀ hcp hc.2.le 2,sq_nonneg S.R]
  have hi := one_div_le_one_div_of_le (by positivity : 0 < √(S.a^2+c^2)) hv
  rw [one_div (√_),hd,angle_abs hl,le_div_iff₀ (sub_pos.mpr hh), ← Cell.N] at hi
  refine le_trans ?_ hi
  rw [one_div, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right (by linarith : r ≤ S.R - |x|)
    (by positivity : 0 ≤ (2*S.R)⁻¹)).trans (le_of_eq (mul_comm _ _))

theorem square_gap (S : Cell) (hr : 0 < r) (ha : S.a ≤ S.R)
    (hx : |S.d|+S.w+S.b+r ≤ S.R) : S.N*r/(2*S.R) ≤ S.N^2 - S.momentX := by
  have hn := S.N_pos
  have hf : Continuous (fun x => angle S.a x ^ 2) := (angle_smooth _).continuous.pow _
  have he := S.incident_compare hf (continuous_const (y := S.N^2 - S.N*r/(2*S.R))) (fun x hu => by
    have hh := angle_gap S hr ha ((add_le_add_left (S.source_bounds hu).1 r).trans hx)
    have hp : |angle S.a x| ≤ S.N := angle_bound S.layer (S.in_cell hu).1
    rw [← sq_abs (angle S.a x), mul_div_assoc]
    nlinarith only [mul_le_mul_of_nonneg_left hh hn.le,
      mul_nonneg (abs_nonneg (angle S.a x)) (sub_nonneg.mpr hp)])
  rw [S.incident_const] at he
  unfold Cell.momentX
  linarith

theorem depth_angle (S : Cell) (hq : S.Q/S.R ≤ S.N) : S.M ≤ 2*S.N := by
  have hn := S.N_pos
  rcases le_total S.Q S.R with hh | hh
  · have h : S.M ≤ S.N := angle_mono S.layer hh
    linarith
  · have ht : S.M - S.N ≤ log (S.Q/S.R) := angle_drop S.layer S.span hh
    linarith [log_le_sub_one_of_pos (div_pos S.depth S.span)]

end Axis

end Fusion.Transport
