module

public import Fusion.Geometry.FrameSignal
public import Fusion.Geometry.CameraLaw
public import Fusion.Transport.AdaptiveProbe

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Imaging

open Set Real Transport Island

open MeasureTheory Probe

variable {T : Rig} {c : Cell} {F G : Flux c} {q : Frame} {A : Schedule}
    {B : FlightBox} {E : Experiment} {f g : Bank} {L : NNReal}
    {k θ β e ω ω' t h M δ D p u ε ρ η s j C : ℝ}

theorem nominal_schedule (hr : T.ready) (hc : B.contains T.c T.E.B.k T.E.θ)
    (hd : E.valid B) (ω : ℝ) : ∃ A, reference T E ω A := by
  obtain ⟨X,hx⟩ := Experiment.nominal_table hd hc ω
  refine ⟨fun e j => ideal (X e j),?_⟩
  intro e j he hj
  obtain ⟨ht,hf⟩ := hx e j he hj
  refine ⟨ideal_unit ht,X e j,?_,fun _ hp => (exact_frame hr hp).symm⟩
  rwa [Rig.runs,(Rig.electric_swirl hr he _ _).1]

theorem near_self (q : Frame) (hd : E.valid B) : near q q E.ε E.ρ := by
  intro M L _ hM _ _
  rw [sub_self,abs_zero]
  exact add_nonneg (mul_nonneg hM hd.2.2.2.2.1) (mul_nonneg L.coe_nonneg hd.2.2.2.2.2.1)

theorem reference_mimics (hr : T.ready) (hd : E.valid B) (ha : reference T E ω A) :
    mimics T E ω A := by
  refine ⟨ω,by simpa using hd.2.2.2.2.2.2.2,?_⟩
  intro e j he hj
  obtain ⟨hu,F,hf,hq⟩ := ha e j he hj
  refine ⟨?_,hu,F,hf,?_⟩
  · rw [(Rig.electric_swirl hr he _ _).1]
    exact (hd.field he _).nominal _ _ _
  intro P hp
  rw [hq P hp]
  exact near_self _ hd

theorem schedule_report (hr : T.ready) (ha : mimics T E ω A) (he : |e| = 1) (hj : |j| ≤ E.Ω) :
    reported T E ω e j (A e j) := by
  obtain ⟨u,_,hh⟩ := ha
  obtain ⟨hv,hu,F,hf,hq⟩ := hh _ _ he hj
  obtain ⟨P,hp⟩ := Rig.exact_camera hr F
  refine ⟨hu,_,F,hv,hf,?_⟩
  rw [← exact_frame hr hp]
  exact hq _ hp

theorem estimate_eq (T : Rig) (E : Experiment) (δ D : ℝ) (q : ℕ → Frame) (n : ℕ) :
    E.center T.c T.E.B.k T.E.θ δ D (samples T E δ D q) n = estimate T E δ D q n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Experiment.center,ih,estimate]; rfl

theorem recorded_query {q : ℕ → Frame} {n : ℕ} (hq : recorded T E δ D ω q n) :
    E.queried T.c T.E.B.k T.E.θ δ D ω (samples T E δ D q) n := by
  obtain ⟨_,v,F,hv,hf,hn⟩ := hq
  rw [Experiment.queried,estimate_eq]
  exact ⟨v,F,hv,hf,read_sine F hn _ _⟩

def follow (T : Rig) (E : Experiment) (δ D : ℝ) (A : Schedule) : ℕ → ℝ
  | 0 => 0
  | n+1 =>
    let x := follow T E δ D A n
    E.update T.c T.E.B.k T.E.θ δ D n x (tally (A 1 (-x)) (stimulus T E δ D n))

def visit (T : Rig) (E : Experiment) (δ D : ℝ) (A : Schedule) (n : ℕ) : Frame :=
  A 1 (-follow T E δ D A n)

theorem play (T : Rig) (E : Experiment) (δ D : ℝ) (A : Schedule) (n : ℕ) :
    estimate T E δ D (visit T E δ D A) n = follow T E δ D A n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [estimate,ih,follow]; rfl

theorem played_history (hr : T.ready) (hd : E.valid B) (ha : mimics T E ω A)
    (δ D : ℝ) (n : ℕ) : recorded T E δ D ω (visit T E δ D A) n := by
  rw [recorded,play]
  refine schedule_report hr ha abs_one ?_
  rw [abs_neg,← play,← estimate_eq]
  exact Experiment.center_range hd _ _ _ _ _ _ _

end Fusion.Geometry.Imaging
