module

public import Fusion.Transport.ModeSlope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S}
    {k θ β ω ω₁ ω₂ p P t z x a b r w M C m₀ κ δ d c ν ζ : ℝ}
    {q v A u y L : ℝ}

def profile (B : FlightBox) (S : Cell) (k z p : ℝ) (i : Setting) :=
  mixed (track B S k 1 0) (sineWeight B (i,pose S k)) (cosineWeight B (i,pose S k)) p
    (-(p*sampleLabel S k z))

def sensitivity (B : FlightBox) (S : Cell) (k z p : ℝ) (i : Setting) :=
  S.incident (profile B S k z p i)

theorem profile_cont (B : FlightBox) (S : Cell) (k z p : ℝ) :
    Continuous (Function.uncurry (profile B S k z p)) := by
  have hh : Continuous (fun w : Setting × ℝ => ((w.1,pose S k),w.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hf := (weighted_sine B).continuous.comp hh
  have hg := (weighted_cosine B).continuous.comp hh
  have hx : Continuous (fun w : Setting × ℝ => p*track B S k 1 0 w.2 + -(p*sampleLabel S k z)) :=
    (continuous_const.mul ((track_smooth B S k 1 0).continuous.comp continuous_snd)).add
      continuous_const
  exact (hf.mul (Real.continuous_sin.comp hx)).add (hg.mul (Real.continuous_cos.comp hx))

theorem profile_formula (B : FlightBox) (S : Cell) (k z p θ q r b x : ℝ) :
    profile B S k z p (θ,q,r,b) x =
      let w := location (pose S k) x
      extent B 1 (pose S k) x * Wave.magnitude B q (k,θ) w *
        cos (p*(sampleLabel S k x-sampleLabel S k z)+Wave.angleShift B q r b (k,θ) w) := by
  simp only [profile,mixed,track,zero_mul,add_zero,sineWeight,cosineWeight,Wave.first,Wave.second,
    Wave.realPart,Wave.imagPart,Pi.mul_apply,show (pose S k).1.1 = k from rfl]
  rw [cos_add (p*(_-_)),show p*(sampleLabel S k x-sampleLabel S k z) =
    p*sampleLabel S k x + -(p*sampleLabel S k z) by ring]
  ring

theorem sensitivity_base (B : FlightBox) (S : Cell) (k z p θ : ℝ) :
    sensitivity B S k z p (θ,0,0,0) = coefficient B S k z p := by
  apply congrArg S.incident
  ext x
  rw [profile_formula]
  simp [Wave.magnitude,Wave.angleShift]

theorem setting_zero (hb : B.contains S k θ) : (θ,0,0,0) ∈ slopeSettings B :=
  ⟨⟨hb.2.2.2.1.2.2.1,hb.2.2.2.2.1⟩,⟨le_rfl,zero_le_one⟩,⟨by norm_num,zero_le_one⟩,
    ⟨neg_nonpos.mpr B.layer.le,B.layer.le⟩⟩

structure ModeControl (B : FlightBox) (S : Cell) (k m₀ C : ℝ) : Prop where
  track : Track B S k 1 0 m₀ 1
  sine : ∀ i ∈ slopeSettings B, Aperture S C (sineWeight B (i,pose S k)) ∧ ∀ j ∈ slopeSettings B,
    Aperture S (C*dist i j) (sineWeight B (i,pose S k)-sineWeight B (j,pose S k))
  cosine : ∀ i ∈ slopeSettings B, Aperture S C (cosineWeight B (i,pose S k)) ∧ ∀ j ∈ slopeSettings B,
    Aperture S (C*dist i j) (cosineWeight B (i,pose S k)-cosineWeight B (j,pose S k))

variable {i j : Setting}

theorem ModeControl.bound (h : ModeControl B S k m₀ C) (hi : i ∈ slopeSettings B)
    (hp : 0 < p) (z : ℝ) :
    |sensitivity B S k z p i| ≤ slopeCost B m₀ C*fold S.w p :=
  h.track.mixed (Or.inl rfl) (h.sine i hi).1 (h.cosine i hi).1 hp _

theorem ModeControl.difference (h : ModeControl B S k m₀ C) (hi : i ∈ slopeSettings B)
    (hj : j ∈ slopeSettings B) (hp : 0 < p) (z : ℝ) :
    |sensitivity B S k z p i-sensitivity B S k z p j| ≤
      slopeCost B m₀ C*dist i j*fold S.w p := by
  have hc (i : Setting) : Continuous (profile B S k z p i) :=
    (profile_cont B S k z p).uncurry_left i
  rw [sensitivity,sensitivity,← S.incident_sub (hc i) (hc j)]
  have he := h.track.mixed (Or.inl rfl) ((h.sine i hi).2 j hj)
    ((h.cosine i hi).2 j hj) hp (-(p*sampleLabel S k z))
  rw [slopeCost, mul_assoc (2*unitCost B m₀ 1) C (dist i j)]
  refine le_trans (le_of_eq (congrArg _ (congrArg S.incident (funext fun x => ?_)))) he
  simp only [mixed,profile,Pi.sub_apply,sub_mul]
  ring

end Angular

end Fusion.Transport
