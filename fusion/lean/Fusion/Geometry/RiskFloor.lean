module

public import Fusion.Geometry.ScanRisk
public import Fusion.Geometry.FramePolicy

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Imaging

open Set Real Transport Island

open MeasureTheory Probe

variable {T : Rig} {c : Cell} {F G : Flux c} {q : Frame} {A : Schedule}
    {B : FlightBox} {E : Experiment} {f g : Bank} {L : NNReal}
    {k θ β e ω ω' t h M δ D p u ε ρ η s j C : ℝ}
    {b b₀ N ε₀ I : ℝ} {n : ℕ}

open Beam

def clearing (B : FlightBox) (C : ℝ) : ℝ := 32*C/(decay B)^2

def floorFactor (B : FlightBox) (C : ℝ) : ℝ :=
  min 1 (min (√(gainFloor B.R B.Q B.Θ/(B.R^2+B.Q^2))/2) (1/(4*C)))

def driftShare (E : Experiment) (C : ℝ) : ℝ := E.β*E.ρ/(4*C)

theorem floor_positive (B : FlightBox) (hc : 0 < C) :
    0 < floorFactor B C ∧ floorFactor B C ≤ 1 := by
  have := B.span
  have := gain_floor_pos B.R B.Q B.guide
  exact ⟨by unfold floorFactor; positivity,min_le_left _ _⟩

theorem clear_charge (hb : 0 < β) (ht : clearing B C ≤ β) :
    2*C*exp (-(decay B)*β/2) ≤ 1/β/2 := by
  have hg := (decay_pos B).1
  have hi : (decay B*β/2)^2/2 ≤ exp (decay B*β/2) := by
    simpa using pow_div_factorial_le_exp _ (by positivity : 0 ≤ decay B*β/2) 2
  rw [neg_mul,neg_div,exp_neg]
  rw [clearing,div_le_iff₀ (by positivity)] at ht
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ht hb.le,hi]

theorem narrow_step (hd : E.valid B) (hn : narrow B c k E N ε₀ b₀) (hs : 0 ≤ s) :
    stepSize B c E.β s 0 E.h ≤ 4*s/E.β := by
  have hp := hd.fast
  have ha := c.layer
  have hh := hn.2.2.1
  have hl : B.l/E.β ≤ c.a := (div_le_iff₀ hp).mpr hn.2.1
  have hi : width B c E.β E.h ≤ 3*c.a/√E.β := by
    unfold width
    exact (add_le_add hh (div_le_div_of_nonneg_right
      (add_le_add (le_refl c.a) hl) (sqrt_nonneg _))).trans_eq (by ring)
  have hg : min 1 (ratio c E.β s 0) ≤ s/(c.a*√E.β) := by
    simp [ratio,abs_of_nonneg hs]
  rw [stepSize,sub_zero,abs_of_nonneg hs]
  refine (add_le_add le_rfl (mul_le_mul hi hg
    (le_min zero_le_one (ratio_nonneg _ _ _ _)) (by positivity))).trans_eq ?_
  have hj : 3*c.a/√E.β*(s/(c.a*√E.β)) = 3*s/E.β := by
    rw [div_mul_div_comm,show √E.β*(c.a*√E.β) = c.a*E.β by
      rw [mul_left_comm,← sq,sq_sqrt hp.le]]
    field_simp
  rw [hj]
  ring

theorem automatic_split (hd : E.valid B) (hn : narrow B c k E N ε₀ b₀)
    (hc : 0 < C) (ht : clearing B C ≤ E.β) :
    Imaging.split B c E C (E.ε/2) (driftShare E C) := by
  have hp := hd.fast
  have hε := hd.2.2.2.2.1
  have hρ := hd.2.2.2.2.2.1
  have hs : 0 ≤ driftShare E C := by unfold driftShare; positivity
  refine ⟨by positivity,hs,?_,?_⟩
  · have hh := hn.2.2.2.2.1
    have hu : obscurity B c E.β (driftShare E C) 0 ≤ exp (-(decay B)*E.β/2) :=
      mul_le_of_le_one_right (exp_pos _).le (min_le_left _ _)
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*C),
      clear_charge hp ht,hh]
  refine (mul_le_mul_of_nonneg_left (narrow_step hd hn hs) hc.le).trans_eq ?_
  unfold driftShare
  field_simp

theorem reach_floor (hd : E.valid B) (c : Cell) (C : ℝ) :
    min E.Ω (floorPrice c E (floorFactor B C)) ≤
      unknown B c E (E.ε/2) (driftShare E C) := by
  have hp := hd.fast
  have ha := c.layer
  have hε := hd.2.2.2.2.1
  have hρ := hd.2.2.2.2.2.1
  have hu := (le_min_iff.mp
    (le_min_iff.mp (show floorFactor B C ≤ floorFactor B C from le_rfl)).2)
  apply min_le_min le_rfl
  change _ ≤ E.ζ+√(gainFloor B.R B.Q B.Θ/(B.R^2+B.Q^2))*(E.ε/2)*c.a*√E.β+driftShare E C
  unfold floorPrice driftShare
  have h₁ := mul_le_mul_of_nonneg_right hu.1 (by positivity : 0 ≤ E.ε*c.a*√E.β)
  have h₂ := mul_le_mul_of_nonneg_right hu.2 (by positivity : 0 ≤ E.β*E.ρ)
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem obstruction_floor (hd : E.valid B) (C : ℝ) (hI : 0 ≤ I)
    (hx : ∀ ω, |ω| ≤ E.Ω → ∃ A, reference T E ω A)
    (hm : ∀ ω A, mimics T E ω A → complete T E ω A)
    (ha : obstruction T E (unknown B T.c E (E.ε/2) (driftShare E C))) :
    cap E I (floorPrice T.c E (floorFactor B C)) ≤ value T E I := by
  have hn : E.Ω ∈ feasible T E I :=
    ⟨hd.2.1,fun _ => 0,fun _ => by rwa [abs_zero],
      fun _ _ h _ => by simpa using h⟩
  apply le_csInf ⟨E.Ω,hn⟩
  rintro d ⟨_,act,hg,hb⟩
  obtain ⟨ω₀,hw,hh⟩ := ha.2 I hI
  obtain ⟨A,hA⟩ := hx ω₀ hw
  obtain ⟨ω,hl,hr,hu⟩ := hh A hA (act A) (hg A)
  exact (max_le_max le_rfl (reach_floor hd T.c C)).trans (hu.trans (hb A ω hl (hm _ _ hr)))

end Fusion.Geometry.Imaging
