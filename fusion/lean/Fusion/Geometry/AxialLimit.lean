module

public import Fusion.Geometry.AxialField

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Transport Island

namespace Drive

variable {D : Drive} {c : Cell} {e : ℝ} (g : ℝ)

theorem axial_diagonal {x y k a b t u w : ℝ}
    (ha : a = k^2*(x+y)^3/2) (hb : |1-b| ≤ t) (hk : |heightSq k x y-b| ≤ t)
    (hu : |u| ≤ |w|) :
    (u*(y-a) - u*b*y)^2 + (u*(x-a) - u*b*x)^2 ≤ (|w| * t)^2*(x^2+y^2) := by
  have he : x+y-2*a-b*(x+y) = (heightSq k x y-b)*(x+y) := by rw [ha,heightSq]; ring
  calc
    _ = u^2 * ((1-b)^2*(y-x)^2 + (x+y-2*a-b*(x+y))^2) / 2 := by ring
    _ ≤ |w|^2 * (t^2*(y-x)^2 + t^2*(x+y)^2) / 2 := by
      rw [he,mul_pow]
      have h₁ : (1-b)^2 ≤ t^2 := sq_le_sq.mpr (hb.trans (le_abs_self _))
      have h₂ : (heightSq k x y-b)^2 ≤ t^2 := sq_le_sq.mpr (hk.trans (le_abs_self _))
      have h₃ : u^2 ≤ |w|^2 := by rw [sq_abs]; exact sq_le_sq.mpr hu
      gcongr
    _ = _ := by ring

theorem axial_range (h : D.valid c) (z : Rect c) :
    let b := √(heightSq D.B.k z.1 z.2)
    let r := strength D.B.k D.θ z.1 z.2
    let l := √(1-curvature D.B.k c.R c.Q)
    0 < heightSq D.B.k z.1 z.2 ∧ heightSq D.B.k z.1 z.2 ≤ 1 ∧
      l ≤ b ∧ b ≤ 1 ∧ |r| ≤ 1 := by
  have hv := abs_le.mpr z.1.property
  have hw := abs_le.mpr z.2.property
  have hθ : 0 ≤ D.θ := by unfold θ Magnet.inverseGuide; positivity
  obtain ⟨hb,hr,_,hr'⟩ := metric_range h.1.le h.2 hθ hv hw
  have hb' := (height_range h.1.le h.2 hv hw).2
  have hl := (square_charge h.1.le h.2 hv hw).1
  exact ⟨hb,hb',sqrt_le_sqrt (sub_le_sub_left hl 1),by simpa using sqrt_le_sqrt hb',
    (abs_of_pos (one_div_pos.mpr hr)).trans_le hr'⟩

theorem axial_limits (h : D.valid c) (he : |e| = 1) :
    let v := D.flow c e (axialField g)
    let ω := D.scale * g / D.ℓ
    let l := √(1-curvature D.B.k c.R c.Q)
    limited v |ω| ∧ limited (v - crossed c D.B.k D.θ (e*ω)) (|ω| * (1-l)) := by
  intro v ω l
  have hl : l ≤ 1 := by
    have hc := (curvature_small h.1.le h.2 c.span c.depth).1
    simpa [l] using sqrt_le_sqrt (sub_le_self 1 hc)
  have hr (z : Rect c) : |e*ω*strength D.B.k D.θ z.1 z.2| ≤ |ω| := by
    rw [abs_mul,abs_mul,he,one_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (axial_range h z).2.2.2.2
  refine ⟨⟨abs_nonneg _,?_⟩,⟨mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hl),?_⟩⟩
  · intro z
    obtain ⟨hb,hb',_⟩ := axial_range h z
    have ht : |heightSq D.B.k z.1 z.2 - 0| ≤ 1 := by rw [sub_zero,abs_of_pos hb]; exact hb'
    change (D.flow c e _ z).1^2 + (D.flow c e _ z).2^2 ≤ _
    rw [(axial_point g h e z).1]
    simpa only [mul_zero,zero_mul,sub_zero,mul_one,ω] using
      axial_diagonal rfl (by norm_num : |(1:ℝ)-0| ≤ 1) ht (hr z)
  intro z
  let b := √(heightSq D.B.k z.1 z.2)
  obtain ⟨hp,_,hb,hb',_⟩ := axial_range h z
  have hh : |1-b| ≤ 1-l := by rw [abs_of_nonneg (sub_nonneg.mpr hb')]; exact sub_le_sub_left hb 1
  have ht : |heightSq D.B.k z.1 z.2 - b| ≤ 1-l := by
    have hq : b^2 = heightSq D.B.k z.1 z.2 := sq_sqrt hp.le
    have hs : 0 ≤ b := sqrt_nonneg _
    rw [← hq,show b^2-b = -(b*(1-b)) by ring,abs_neg,abs_mul,abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb').trans hh
  have hu := axial_diagonal rfl hh ht (hr z)
  have hx : e*ω*b*strength D.B.k D.θ z.1 z.2 = e*ω*strength D.B.k D.θ z.1 z.2*b := by ring
  simp only [v,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,crossed,(axial_point g h e z).1]
  unfold b at hx
  rw [hx]
  exact hu

end Drive

theorem electric_drivers : PotentialTarget := by
  intro D c e h he
  refine ⟨fun p _ hΦ => Drive.planar_class p h he hΦ,?_⟩
  intro g
  obtain ⟨ha,hb⟩ := Drive.axial_limits g h he
  exact ⟨ha,hb,Drive.axial_point g h e⟩

end Fusion.Geometry
