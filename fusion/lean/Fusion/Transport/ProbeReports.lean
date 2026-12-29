module

public import Fusion.Transport.ProbeSequence

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

namespace Probe

variable {B : FlightBox} {S : Cell} {E : Experiment} {F : Flux S}
    {k θ δ D ω ω₀ j p t h a x y u I : ℝ} {n : ℕ}

namespace Experiment

variable {T : Table S}

def noise (E : Experiment) (B : FlightBox) (a : ℝ) :=
  √(gainFloor B.R B.Q B.Θ/(B.R^2+B.Q^2))*E.ε*a*√E.β

theorem noise_nonneg (hd : E.valid B) (S : Cell) : 0 ≤ E.noise B S.a := by
  have := hd.2.2.2.2.1
  have := S.layer
  unfold noise
  positivity

theorem ambiguity_nonneg (hd : E.valid B) (S : Cell) : 0 ≤ E.ambiguity B S.a :=
  le_min hd.2.1 (add_nonneg hd.2.2.2.2.2.2.2 (noise_nonneg hd S))

theorem aligned_sine {G : Flux S} (ha : F.aligned G) (p t : ℝ) :
    |F.wave p t-G.wave p t| ≤ F.distance G := by
  let f (c : ℝ) (z : Segment S.Q) := sin (p*(c*z.val-t))
  let g (c : ℝ) (z : Segment S.R) := sin (p*(z.val*c-t))
  have hf (c : ℝ) : Measurable (f c) := by unfold f; fun_prop
  have hg (c : ℝ) : Measurable (g c) := by unfold g; fun_prop
  have h := ha 1 (f S.R) (f (-S.R)) (g S.Q) (g (-S.Q)) zero_le_one
    (hf _) (hf _) (hg _) (hg _) (fun _ => abs_sin_le_one _) (fun _ => abs_sin_le_one _)
    (fun _ => abs_sin_le_one _) (fun _ => abs_sin_le_one _)
  rw [one_mul] at h
  exact h

theorem noise_price (hd : E.valid B) (hb : B.contains S k θ)
    (hu : |u| ≤ E.noise B S.a) (j : ℝ) :
    S.diameterSq*(u+j-(0+j))^2 ≤
      E.β*gainFloor S.R S.Q B.Θ*S.a^2*E.ε^2 := by
  have hs : 0 < B.R^2+B.Q^2 := by have := B.span; positivity
  have hc := gain_floor_pos B.R B.Q B.guide
  have hx := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hx
  rw [zero_add,add_sub_cancel_right]
  refine (mul_le_mul_of_nonneg_left hx (by unfold Cell.diameterSq; positivity)).trans_eq ?_
  rw [noise,Cell.diameterSq,hb.1,hb.2.1,mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt (div_pos hc hs).le,Real.sq_sqrt hd.fast.le]
  field_simp

theorem shared (hd : E.valid B) (hb : B.contains S k θ)
    (hr : rapidFloor B.R B.Q B.Θ B.K ≤ E.β) (ht : E.reference k θ 0 T)
    (hw : |ω| ≤ E.ambiguity B S.a) : E.compatible k θ ω T := by
  let u := trim (E.noise B S.a) ω
  have hn := E.noise_nonneg hd S
  have hζ := hd.2.2.2.2.2.2.2
  have hν := hd.2.2.2.2.2.2.1
  have hp : |ω| ≤ E.noise B S.a+E.ζ := by
    rw [add_comm]
    exact hw.trans (min_le_right _ _)
  have he : |u-ω| ≤ E.ζ := by
    rw [abs_sub_comm]
    exact trim_margin hn hp (by simpa using hζ)
  refine ⟨u,he,?_⟩
  intro e j hs hj
  have hh : rapidFloor S.R S.Q B.Θ B.K ≤ E.β := by rw [hb.1,hb.2.1]; exact hr
  have hf := (ht e j hs hj).2
  have hl := detector_report S k θ B.Θ B.K e E.β (0+j) hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.1 hs hh
  obtain ⟨G,hg,ha,h₁⟩ := hl.2 _ hf (u+j) E.ε hd.2.2.2.2.1
    (noise_price hd hb (trim_range hn ω) j)
  refine ⟨fun z => ?_,G,hg,ha,h₁,fun p t => (aligned_sine ha p t).trans h₁⟩
  exact ⟨E.β,u+j,by simpa [field] using hν,by simpa [field] using he,rfl⟩

end Experiment

end Probe

end Fusion.Transport
