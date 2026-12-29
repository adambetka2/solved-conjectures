module

public import Fusion.Transport.Probe
public import Fusion.Geometry.BentMatch

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

namespace Probe

variable {B : FlightBox} {S : Cell} {E : Experiment} {F : Flux S}
    {k θ δ D ω ω₀ j p t h a x y u I : ℝ} {n : ℕ}

theorem label_identity (hm : S.m = 1) (hc : S.c = S.d) (hk : 0 < k) (x : ℝ) :
    sampleLabel S k x = (sin (2*k*S.d)/(2*k))^2-(x-S.d)^2 := by
  have he : x+S.sourceY x = 2*S.d := by rw [Cell.sourceY,hm,hc]; ring
  have ht : k*(x+S.sourceY x) = 2*k*S.d := by rw [he]; ring
  rw [sampleLabel,bentX,bentY,bend,ht,he,Cell.sourceY,hm,hc]
  field_simp
  ring

theorem feed_iff (hm : S.m = 1) (hc : S.c = S.d) (hk : 0 < k) (h : ℝ) :
    (∃ t, feed S k t h) ↔ (S.w+S.b)^2 ≤ 2*h := by
  have hl := add_nonneg S.thickness S.width.le
  constructor
  · rintro ⟨t,ht⟩
    have h₁ := ht S.d (by simpa using hl)
    have h₂ := ht (S.d+(S.w+S.b)) (by simp [abs_of_nonneg hl])
    rw [label_identity hm hc hk] at h₁ h₂
    linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1]
  intro hw
  refine ⟨(sin (2*k*S.d)/(2*k))^2-(S.w+S.b)^2/2,fun x hx => ?_⟩
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at h₀
  rw [label_identity hm hc hk,abs_le]
  constructor <;> linarith only [h₀,hw,sq_nonneg (x-S.d)]

theorem square_pad {R : ℝ} (hR : 0 < R) (hk : 0 < k) (hk' : k*R ≤ 1/4)
    (hr : S.R = R) (hq : S.Q = R) (hm : S.m = 1) (hd : S.d = R/2) (hc : S.c = R/2)
    (hw : S.w+S.b ≤ R/8) : S.insidePad k (R/4) := by
  intro x hx
  have he : x+S.sourceY x = R := by rw [Cell.sourceY,hm,hc,hd]; ring
  have hh := bend_bound (k := k) (K := k) (x := x) (y := S.sourceY x) ⟨hk,le_rfl⟩
    (by rw [he,abs_of_pos hR] : |x+S.sourceY x| ≤ R)
  have hl := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_pos hk hR).le hk' 2) hR.le
  have hy : |x-R/2| ≤ R/8 := by rw [← hd]; exact hx.trans hw
  simp only [bentX,bentY,hr,hq]
  constructor
  · linarith only [hl,hR,(abs_le.mp hy).1,(abs_le.mp hh).1]
  constructor
  · linarith only [hl,hR,(abs_le.mp hy).2,(abs_le.mp hh).2]
  constructor
  · linarith only [he,hl,hR,(abs_le.mp hy).2,(abs_le.mp hh).1]
  · linarith only [he,hl,hR,(abs_le.mp hy).1,(abs_le.mp hh).2]

end Probe

theorem coherent_ribbon : CoherentTarget := by
  refine ⟨fun _ _ hm hc hk => ⟨Probe.label_identity hm hc hk,Probe.feed_iff hm hc hk⟩,?_⟩
  intro R k Θ Ω K θ β a n hR hk hk' hΘ hΩ hK hθ hθ' hβ ha ha' hx
  have hp := zero_lt_one.trans_le hβ
  let w := √(2*a/√β)/2
  have hw : 0 < w := by unfold w; positivity
  have he : (w+w)^2 = 2*(a/√β) := by
    rw [show w+w = √(2*a/√β) by unfold w; ring,Real.sq_sqrt (by positivity)]
    ring
  have hl : w+w ≤ R/8 := le_of_sq_le_sq (by rw [he]; linarith only [hx]) (by positivity)
  have hi : |R/2|+w+w ≤ R := by rw [abs_of_pos (half_pos hR)]; linarith only [hl,hR]
  let S : Cell := ⟨a,R,R,n,w,w,R/2,R/2,1,ha,hR,hR,hw,hw.le,hi,
    by rw [abs_one,one_mul,← add_assoc]; exact hi⟩
  let B : FlightBox := ⟨R,R,Θ,Ω,K,R/4,hR,hR,hΘ,hΩ,hK,by positivity⟩
  have hpad := Probe.square_pad (S := S) hR hk hk' rfl rfl rfl rfl rfl hl
  have hm : bendsInside S k := by
    intro x h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hpad x h
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [h₁,h₂,h₃,h₄,S.span,S.depth,hR]
  obtain ⟨t,ht⟩ := (Probe.feed_iff (S := S) rfl rfl hk (a/√β)).mpr he.le
  have hb : B.contains S k θ := ⟨rfl,rfl,ha',
    ⟨hk,show k*(R+R) ≤ 1/2 by linarith only [hk'],hθ,hm⟩,hθ',hpad⟩
  exact ⟨B,S,t,rfl,rfl,rfl,rfl,rfl,rfl,hb,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hw,ht⟩

end Fusion.Transport
