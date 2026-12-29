module

public import Fusion.Geometry.MovingWindows

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport Island

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ξ u a ζ ν l s C : ℝ} {c : Cell}

theorem rim_nonneg (D : Hardware) (S : Section) (K V h : ℝ) :
    0 ≤ D.rim S K V h := by
  have := S.nonneg
  unfold rim
  split <;> positivity

theorem rim_pos (hr : D.peakRange S X K V) (hp : D.P.p = 0) {h : ℝ} (hh : 0 < h) :
    0 < D.rim S K V h := by
  rw [rim,ite_eq_left hp]
  have := D.P.span
  have := (peak_slope hr).1
  have := S.nonneg
  positivity

theorem focus_inside {θ R Q z : ℝ} (he : Island.admissible c k θ)
    (hr : c.R = R) (hq : c.Q = Q) (hz : |z-c.d| ≤ c.w+c.b) :
    |sampleLabel c k z / R| ≤ Q := by
  obtain ⟨hx,hy⟩ := he.2.2.2 z hz
  rw [sampleLabel,abs_div,← hr,← hq,abs_of_pos c.span,div_le_iff₀ c.span,abs_mul,mul_comm c.Q]
  exact mul_le_mul hx hy (abs_nonneg _) c.span.le

theorem rim_point (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hξ : |ξ| ≤ X.U)
    (hu : |u| ≤ S.I) {ha : 0 < a}
    (hc : (D.narrow a ha).bendMatch S (X.normal S ξ) (X.tangent S ξ) u c)
    {h : ℝ} (hp : D.P.p = 0)
    (hd : |u-ξ-X.offset S D.P k| ≤ X.radius S D.P k+D.rim S K V h) :
    ∃ z, |z-c.d| ≤ c.w+c.b ∧
      |deriv (sampleLabel c k) z| ≤ √(D.P.R*(D.lowerSlope S K V/2*h))/2 := by
  let f := X.radius S D.P k
  let t := X.offset S D.P k
  let r := D.P.w+D.P.b
  have hr' : 0 < r := add_pos_of_nonneg_of_pos D.P.thickness D.P.width
  rcases le_or_gt |u-ξ-t| f with h₀|h₀
  · obtain ⟨z,hz,hz'⟩ := (fold_clearance hr hk hξ hu hc).1 0 le_rfl
      (by rw [sub_zero]; exact h₀)
    rw [mul_zero,zero_div,sub_zero] at hz
    refine ⟨z,hz,?_⟩
    rw [hz',abs_zero]
    positivity
  obtain ⟨hl,hh⟩ := CoilLine.endpoints hk.1 hc
  change deriv (sampleLabel c k) (c.d-r) = (1+S.M)*(u-ξ-t+f) at hl
  change deriv (sampleLabel c k) (c.d+r) = (1+S.M)*(u-ξ-t-f) at hh
  have hm : 0 < 1+S.M := by have := S.nonneg; positivity
  obtain ⟨_,_,_,_,_,hw,hb,_⟩ := flow_admissible hr hk hξ hu hc
  have hc' : (1+S.M)*D.rim S K V h = √(D.P.R*(D.lowerSlope S K V/2*h))/2 := by
    rw [rim,ite_eq_left hp,
      show D.P.R * D.lowerSlope S K V * h / 2 = D.P.R*(D.lowerSlope S K V/2*h) by ring]
    field_simp
  change |u-ξ-t| ≤ f+D.rim S K V h at hd
  rw [← hc',hw,hb]
  rcases le_total 0 (u-ξ-t) with he|he
  · rw [abs_of_nonneg he] at h₀ hd
    refine ⟨c.d + r,by rw [add_sub_cancel_left,abs_of_pos hr'],?_⟩
    rw [hh,abs_mul,abs_of_pos hm,abs_of_pos (sub_pos.mpr h₀)]
    exact mul_le_mul_of_nonneg_left (by linarith) hm.le
  · rw [abs_of_nonpos he] at h₀ hd
    refine ⟨c.d - r,by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hr'],?_⟩
    rw [hl,abs_mul,abs_of_pos hm,abs_of_nonpos (by linarith : u-ξ-t+f ≤ 0)]
    exact mul_le_mul_of_nonneg_left (by linarith) hm.le

end Fusion.Geometry.Hardware
