module

public import Fusion.Geometry.CoolingCharge

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open CellTest MeasureTheory

variable {B : FlightBox} {T : Rig} {F : Flux T.c} {μ : Landing T.c} {g : ℝ → ℝ}
    {m₀ β ω ε t t₀ t₁ r u x z s h d C L U : ℝ}

def share (B : FlightBox) := min 1 (1/(96*(B.R*B.Q)))

def floorRate (B : FlightBox) (C : ℝ) :=
  min (gapFactor B) (min (share B*bandFactor B*(C*contraction C))
    (share B*(1/256)*(C*contraction C)))

theorem share_pos (B : FlightBox) : 0 < share B := by
  have := B.span
  have := B.depth
  unfold share
  positivity

theorem floorRate_pos (B : FlightBox) (hc : 0 < C) : 0 < floorRate B C := by
  have := gapFactor_pos B
  have := bandFactor_pos B
  have := share_pos B
  have := (contraction_range hc).1
  unfold floorRate
  positivity

theorem heating.credit (a : heating B m₀ T β ω ε F μ g) (hp : 0 < C) (hc : gains B C)
    (ht : t ∈ Icc (0:ℝ) 1) :
    let r := C*(T.c.a/√β)
    share B*(r*bandMass T.c T.E.B.k t r) ≤ ambient T.c T.E.B.k t-temperature μ g t+
      thermalError T.c F T.E.B.k β ω ε (charge B m₀) := by
  intro r
  have hi := (a.sandwich hc ht).1
  have hn := mul_nonneg (mul_pos hp a.scale).le (label_mass T.c T.E.B.k t r)
  refine le_trans ?_ (hi.trans (add_le_add le_rfl a.error_le))
  rw [a.inlet.area]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans_eq (by ring)

theorem heating.point_floor (a : heating B m₀ T β ω ε F μ g) (hp : 0 < C) (hc : gains B C)
    (ht : t ∈ Icc (0:ℝ) 1) :
    -thermalError T.c F T.E.B.k β ω ε (charge B m₀) ≤
      ambient T.c T.E.B.k t-temperature μ g t := by
  have he := a.credit hp hc ht
  have hn := mul_nonneg (share_pos B).le (mul_nonneg (mul_pos hp a.scale).le
    (label_mass T.c T.E.B.k t (C*(T.c.a/√β))))
  linarith only [he,hn]

theorem heating.peak_floor (a : heating B m₀ T β ω ε F μ g) (hp : 0 < C) (hc : gains B C)
    (ht : hottest (ambient T.c T.E.B.k) t₀) (hu : t ∈ Icc (0:ℝ) 1) :
    floorRate B C*peakScale T.c T.E.B.k (T.c.a/√β)-
      thermalError T.c F T.E.B.k β ω ε (charge B m₀) ≤
        ambient T.c T.E.B.k t₀-temperature μ g t := by
  let s := T.c.a/√β
  have hs : 0 < s := a.scale
  have hr := mul_pos hp hs
  have h₀ : floorRate B C ≤ share B*bandFactor B*(C*contraction C) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h₁ := mul_le_mul_of_nonneg_right h₀ (peak_nonneg T.c T.E.B.k hs.le)
  have h₂ := mul_le_mul_of_nonneg_left (scale_peak a.inlet hp hs)
    (mul_pos (share_pos B) (bandFactor_pos B)).le
  have h₃ := mul_le_mul_of_nonneg_left (a.inlet.deficit a.positive ht t hr) (share_pos B).le
  have h₄ := mul_le_of_le_one_left (sub_nonneg.mpr (a.inlet.all_max ht t))
    (show share B ≤ 1 from min_le_left _ _)
  have h₅ := a.credit hp hc hu
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem heating.local_floor (a : heating B m₀ T β ω ε F μ g) (hp : 0 < C) (hc : gains B C)
    (hz : core T.c z) :
    address T.c T.E.B.k z ∈ Icc (0:ℝ) 1 ∧
    floorRate B C*localScale T.c T.E.B.k z (T.c.a/√β)-
      thermalError T.c F T.E.B.k β ω ε (charge B m₀) ≤
        ambient T.c T.E.B.k (address T.c T.E.B.k z)-temperature μ g (address T.c T.E.B.k z) := by
  have ht := a.inlet.address_mem (core_width hz)
  refine ⟨ht,?_⟩
  have h₀ : floorRate B C ≤ share B*(1/256)*(C*contraction C) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h₁ := mul_le_mul_of_nonneg_right h₀ (local_nonneg T.c T.E.B.k z a.scale)
  have h₂ := mul_le_mul_of_nonneg_left (scale_local a.inlet hp a.scale z)
    (mul_pos (share_pos B) (by norm_num : (0:ℝ) < 1/256)).le
  have h₃ := mul_le_mul_of_nonneg_left (a.inlet.local_gain a.positive hz (mul_pos hp a.scale))
    (share_pos B).le
  linarith only [h₁,h₂,h₃,a.credit hp hc ht]

theorem heating.result (a : heating B m₀ T β ω ε F μ g) (hp : 0 < C) (hc : gains B C) :
    cooling T F μ g β ω ε (floorRate B C) (charge B m₀) := by
  refine ⟨a.inlet.inlet_max,a.top,?_,?_,fun _ hz => a.local_floor hp hc hz⟩
  · intro t₀ t₁ ht hu
    have hh := (a.peak_cap hc ht)
    have h₁ : temperature μ g t₀ ≤ temperature μ g t₁ := hu.2 ht.1
    have h₂ := a.point_floor hp hc hu.1
    have h₃ := a.inlet.inlet_gap a.positive ht t₁
    have h₄ := mul_le_mul_of_nonneg_right (show floorRate B C ≤ gapFactor B from min_le_left _ _)
      (peak_nonneg T.c T.E.B.k (abs_nonneg (cut T.c t₁-cut T.c t₀)))
    refine ⟨a.peak_floor hp hc ht hu.1,?_,?_⟩
    · exact (sub_le_sub le_rfl h₁).trans hh
    · linarith only [hh,h₁,h₂,h₃,h₄]
  intro t ht
  exact ⟨a.point_floor hp hc ht,a.fold_cap hc ht,fun _ hu hx => a.straight_cap hc ht hu hx⟩

end Fusion.Geometry.Strip
