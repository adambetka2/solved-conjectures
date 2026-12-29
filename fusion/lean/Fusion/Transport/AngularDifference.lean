module

public import Fusion.Transport.AngularProjection

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S} {k θ β e ω p t x y a b r w M C m₀ s₀ : ℝ}

variable {D A E L : ℝ} {f U : ℝ → ℝ}

open Dispersion

variable {ω₁ ω₂ : ℝ}

def stepSize (p u v β : ℝ) := p*u/β-p*v/β

theorem step_abs (he : |e| = 1) (hβ : 0 < β) (p ω₁ ω₂ : ℝ) :
    |stepSize p (e*ω₁) (e*ω₂) β| = |p| * |ω₂-ω₁|/β := by
  rw [stepSize,← sub_div,← mul_sub,← mul_sub,abs_div,abs_of_pos hβ,abs_mul,abs_mul,he,
    one_mul,abs_sub_comm ω₁]

theorem knob_dist {u v : ℝ} (hβ : 1 ≤ β) (hu : |u| ≤ B.Ω) (hv : |v| ≤ B.Ω) (k θ a p : ℝ) :
    dist (knob k θ a β u p (stepSize p u v β)) (knob k θ a β v p 0) ≤
      (1+2*B.Ω)*|stepSize p u v β| := by
  let f (s : ℝ) := p*s/(β*√β)
  have he : f u-f v = stepSize p u v β/√β := by
    simp only [f,stepSize,div_mul_eq_div_div,sub_div]
  have hg : |f u-f v| ≤ |stepSize p u v β| := by
    rw [he,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_self (abs_nonneg _) (one_le_sqrt.mpr hβ)
  have hh : f u*u-f v*v = (f u-f v)*(u+v) := by unfold f; ring
  have hn := B.drive
  have ho : |u+v| ≤ 2*B.Ω := by linarith only [abs_add_le u v,hu,hv]
  have hl : |f u*u-f v*v| ≤ (1+2*B.Ω)*|stepSize p u v β| := by
    rw [hh,abs_mul,mul_comm]
    exact mul_le_mul (by linarith only [ho]) hg (abs_nonneg _) (by positivity)
  have hw : |stepSize p u v β| ≤ (1+2*B.Ω)*|stepSize p u v β| :=
    le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (by positivity))
  simp only [knob,mode,Prod.dist_eq,Real.dist_eq,sub_self,abs_zero,max_le_iff,sub_zero]
  have hz := (abs_nonneg _).trans hw
  exact ⟨⟨⟨hz,hz⟩,⟨hz,hg.trans hw⟩,hz,hl⟩,hz,hw⟩

structure Engine (B : FlightBox) (e M m₀ s₀ C β₀ : ℝ) : Prop where
  positive : 0 < C
  onset : 1 ≤ β₀
  tilt : 0 < m₀
  slope : 0 < s₀
  regular : ∀ (S : Cell) (k θ β u : ℝ),
    B.contains S k θ → m₀ ≤ S.m → S.m ≤ 1 → 0 < S.w → β₀ ≤ β → |u| ≤ B.Ω →
    Track B S k e (u/β) m₀ s₀
  real : Calibrated B (settings B e M) (axial B e) C
  imaginary : Calibrated B (settings B e M) (side B e) C

theorem engine (B : FlightBox) (e M : ℝ) (hm : 0 < m₀) (hs : 0 < s₀) :
    ∃ C β₀ : ℝ, Engine B e M m₀ s₀ C β₀ := by
  obtain ⟨β₀,hβ₀,h⟩ := track_control B e hm hs
  obtain ⟨C,hC,h₁,h₂⟩ := calibration B e M
  exact ⟨C,β₀,hC,hβ₀,hm,hs,h,h₁,h₂⟩

variable {β₀ : ℝ}

theorem Engine.bound (a : Engine B e M m₀ s₀ C β₀) (h : Tuned B M F k θ e β ω p)
    (hm : m₀ ≤ S.m) (hs : S.m ≤ 1) (hw : 0 < S.w) (hu : β₀ ≤ β) (hp : 0 < p)
    (hd : ProfileRate S k s₀ p D) (t : ℝ) :
    |prediction S k θ e β ω p t| ≤ 2*unitCost B m₀ s₀*C*D := by
  have he : |e*ω| ≤ B.Ω := by rw [abs_mul,h.field.1,one_mul]; exact h.field.2.2.1
  have hr := a.regular S k θ β _ h.box hm hs hw hu he
  have hi := knob_mem (t := 0) h (by norm_num)
  have hl := (a.real S k θ h.box (a.tilt.trans_le hm) hs _ hi).1
  have hh := (a.imaginary S k θ h.box (a.tilt.trans_le hm) hs _ hi).1
  rw [projection_mean h t (e*ω/β) 0 (by ring)]
  exact hr.mixed hd hl hh hp _

theorem Engine.increment (a : Engine B e M m₀ s₀ C β₀) (h : Tuned B M F k θ e β ω₁ p)
    (j : Tuned B M G k θ e β ω₂ p) (hm : m₀ ≤ S.m) (hs : S.m ≤ 1) (hw : 0 < S.w)
    (hu : β₀ ≤ β) (hp : 0 < p) (hd : ProfileRate S k s₀ p D)
    (hl : |stepSize p (e*ω₁) (e*ω₂) β| ≤ 1) (t : ℝ) :
    |prediction S k θ e β ω₁ p t-prediction S k θ e β ω₂ p t| ≤
      2*unitCost B m₀ s₀*(C*((1+2*B.Ω)*|stepSize p (e*ω₁) (e*ω₂) β|))*D := by
  let τ := stepSize p (e*ω₁) (e*ω₂) β
  let i := knob k θ S.a β (e*ω₁) p τ
  let l := knob k θ S.a β (e*ω₂) p 0
  let r := e*ω₂/β
  let L := C*((1+2*B.Ω)*|τ|)
  have hi : i ∈ settings B e M := knob_mem h hl
  have hj : l ∈ settings B e M := knob_mem j (by norm_num)
  have he : |e*ω₁| ≤ B.Ω := by rw [abs_mul,h.field.1,one_mul]; exact h.field.2.2.1
  have hv : |e*ω₂| ≤ B.Ω := by rw [abs_mul,h.field.1,one_mul]; exact j.field.2.2.1
  have hL : C*dist i l ≤ L :=
    mul_le_mul_of_nonneg_left (knob_dist h.freq.fast he hv k θ S.a p) a.positive.le
  have hr := a.regular S k θ β _ h.box hm hs hw hu hv
  have hx := ((a.real S k θ h.box (a.tilt.trans_le hm) hs _ hi).2 _ hj).weaken hL
  have hy := ((a.imaginary S k θ h.box (a.tilt.trans_le hm) hs _ hi).2 _ hj).weaken hL
  have hz : (fun x => projection B S k e r i p t x-projection B S k e r l p t x) =
      mixed (track B S k e r) (axial B e (i,pose S k)-axial B e (l,pose S k))
        (side B e (i,pose S k)-side B e (l,pose S k)) p (-p*t) := by
    funext x
    simp only [projection,mixed,Pi.sub_apply]
    ring
  rw [projection_mean h t r τ (by unfold r τ stepSize; ring),
    projection_mean j t r 0 (by unfold r; ring),
    ← S.incident_sub (projection_cont B S k e r i p t) (projection_cont B S k e r l p t),hz]
  exact hr.mixed hd hx hy hp _

def differenceCost (B : FlightBox) (m₀ s₀ C : ℝ) :=
  2*unitCost B m₀ s₀*C*(2+2*B.Ω)

theorem Engine.cost_pos (a : Engine B e M m₀ s₀ C β₀) :
    0 < differenceCost B m₀ s₀ C := by
  have hc := a.positive
  have h₀ := zero_lt_one.trans_le (unit_cost_one B a.tilt a.slope)
  have ho := B.drive
  unfold differenceCost
  positivity

theorem Engine.contrast_bound (a : Engine B e M m₀ s₀ C β₀) (h : Tuned B M F k θ e β ω₁ p)
    (j : Tuned B M G k θ e β ω₂ p) (hm : m₀ ≤ S.m) (hs : S.m ≤ 1) (hw : 0 < S.w)
    (hu : β₀ ≤ β) (hp : 0 < p) (hd : ProfileRate S k s₀ p D) (t : ℝ) :
    |prediction S k θ e β ω₁ p t-prediction S k θ e β ω₂ p t| ≤
      differenceCost B m₀ s₀ C*contrast β p ω₁ ω₂*D := by
  have hc := a.positive
  have h₀ := zero_lt_one.trans_le (unit_cost_one B a.tilt a.slope)
  have ho := B.drive
  have hD := hd.positive
  rw [contrast,← step_abs h.field.1 h.beta,differenceCost]
  rcases le_total |stepSize p (e*ω₁) (e*ω₂) β| 1 with hl|hl
  · rw [min_eq_right hl]
    refine (a.increment h j hm hs hw hu hp hd hl t).trans ?_
    have hi : 0 ≤ unitCost B m₀ s₀*C*|stepSize p (e*ω₁) (e*ω₂) β| *D := by positivity
    linarith only [hi]
  rw [min_eq_left hl,mul_one]
  refine (abs_sub ..).trans ((add_le_add (a.bound h hm hs hw hu hp hd t)
    (a.bound j hm hs hw hu hp hd t)).trans ?_)
  have hi : 0 ≤ unitCost B m₀ s₀*C*B.Ω*D := by positivity
  linarith only [hi]

end Angular

end Fusion.Transport
