module

public import Fusion.Geometry.BenchDrive
public import Fusion.Geometry.BenchDecision
public import Fusion.Geometry.AxialLimit
public import Fusion.Geometry.ElectricComponent

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Drive

open Set Real Transport Island

variable {H : Bench} {D : Drive} {c : Cell} {e g : ℝ}

theorem matched_chart (hh : H.ready) (hb : H.setting D.B) (hc : H.matched D.B c) :
    D.valid c := by
  have ha := (Bench.placement hh hb hc).1
  exact ⟨ha.1,ha.2.1⟩

theorem same_guide (hb : H.setting D.B) (hl : D.ℓ = H.ℓ) : D.θ = H.θ := by
  rw [θ,Magnet.inverseGuide,hl,hb.2.1]
  rfl

theorem axial_continuous (hh : H.ready) (hb : H.setting D.B) (hl : D.ℓ = H.ℓ)
    (hc : H.matched D.B c) (e g : ℝ) : Continuous (D.flow c e (axialField g)) := by
  have h := matched_chart hh hb hc
  have ha := (Bench.placement hh hb hc).1
  have he (z : Rect c) := (axial_point g h e z).1
  rw [funext he]
  have hx : Continuous (fun z : Rect c => z.1.val) := continuous_fst.subtypeVal
  have hy : Continuous (fun z : Rect c => z.2.val) := continuous_snd.subtypeVal
  have hr : Continuous (fun z : Rect c => strength D.B.k D.θ z.1 z.2) := by
    rw [same_guide hb hl]
    refine continuous_const.div ?_ fun z => (metric_range ha.1.le ha.2.1 ha.2.2.1
      (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)).2.1.ne'
    unfold Geometry.normSq
    fun_prop
  fun_prop

theorem axial_outcome (hh : H.ready) (hb : H.setting D.B) (hl : D.ℓ = H.ℓ)
    (hc : H.matched D.B c) (he : |e| = 1) (g : ℝ) :
    H.outcome D.B (D.flow c e (axialField g)) :=
  Bench.continuous_outcome hh hb hc (axial_limits g (matched_chart hh hb hc) he).1
    (axial_continuous hh hb hl hc e g)

theorem mismatch (hh : H.ready) (hb : H.setting D.B) (hc : H.matched D.B c) :
    1-√(1-curvature D.B.k c.R c.Q) ≤ 1/50 := by
  obtain ⟨ha,hr,hk⟩ := Bench.placement hh hb hc
  have h₀ : 0 ≤ D.B.k*c.R := mul_nonneg ha.1.le c.span.le
  have hu : (49/50:ℝ)^2 ≤ 1-curvature D.B.k c.R c.Q := by
    rw [curvature,hr.1]
    linarith only [pow_le_pow_left₀ h₀ hk 2]
  have hv := sqrt_le_sqrt hu
  rw [sqrt_sq (by norm_num : (0:ℝ) ≤ 49/50)] at hv
  linarith

theorem measured_limit {u v w : Flow c} {a b ω : ℝ} (hω : 0 ≤ ω)
    (ha : limited (u-v) a) (hb : limited (v-w) b) (h₁ : a ≤ ω/8) (h₂ : b ≤ ω/50) :
    limited (u-w) (ω/5) := by
  refine ⟨by positivity,?_⟩
  intro z
  have he : a^2 ≤ (ω/8)^2 := pow_le_pow_left₀ ha.1 h₁ 2
  have hf : b^2 ≤ (ω/50)^2 := pow_le_pow_left₀ hb.1 h₂ 2
  let s := z.1.val^2 + z.2.val^2
  have hs : 0 ≤ s := by unfold s; positivity
  have hh : 2*a^2 + 2*b^2 ≤ (ω/5)^2 := by nlinarith
  have hu := ha.2 z
  have hv := hb.2 z
  simp only [Pi.sub_apply,Prod.fst_sub,Prod.snd_sub] at hu hv ⊢
  have hw := mul_le_mul_of_nonneg_right hh hs
  unfold s at hw
  linarith only [hw,hu,hv,sq_nonneg ((u z).1-2*(v z).1+(w z).1),
    sq_nonneg ((u z).2-2*(v z).2+(w z).2)]

theorem perturbed_limit (hh : H.ready) (hb : H.setting D.B) (hl : D.ℓ = H.ℓ)
    (hc : H.matched D.B c) (he : |e| = 1) {E : ElectricField}
    (ho : 0 ≤ D.scale*g/D.ℓ) (hp : D.plausible c g (D.scale*g/D.ℓ) E) :
    let ω := D.scale * g / D.ℓ
    limited (D.flow c e E - crossed c D.B.k H.θ (e*ω)) (ω/5) ∧ limited (D.flow c e E) (2*ω) := by
  intro ω
  obtain ⟨ρ,hρ,hn,hu⟩ := hp
  have hd := matched_chart hh hb hc
  have hm := (axial_limits g hd he).2
  rw [same_guide hb hl,abs_of_nonneg ho] at hm
  have hv := measured_limit ho (nearby E hd he hρ hn) hm hu
    (show ω*(1-√(1-curvature D.B.k c.R c.Q)) ≤ ω/50 by
      linarith only [mul_le_mul_of_nonneg_left (mismatch hh hb hc) ho])
  have ha := residual_limited (Bench.placement hh hb hc).1 hv
  rw [abs_mul,he,one_mul,abs_of_nonneg ho] at ha
  refine ⟨hv,by positivity,fun z => (ha.2 z).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.1 (by unfold ω; linarith) 2)
    (by positivity)

end Fusion.Geometry.Drive
