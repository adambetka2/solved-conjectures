module

public import Fusion.Geometry.FrameShift
public import Fusion.Geometry.SchedulePlay

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Imaging

open Set Real Transport Island

open MeasureTheory Probe

variable {T : Rig} {c : Cell} {F G : Flux c} {q : Frame} {A : Schedule}
    {B : FlightBox} {E : Experiment} {f g : Bank} {L : NNReal}
    {k θ β e ω ω' t h M δ D p u ε ρ η s j C : ℝ}

variable {b₀ : ℝ}

theorem shared_image (hc : Comparison B C b₀) (hr : T.ready)
    (hb : B.contains T.c T.E.B.k T.E.θ) (hd : E.valid B) (ht : b₀ ≤ E.β)
    (hf : feed T.c T.E.B.k E.t E.h) (hs : Imaging.split B T.c E C η s)
    (ha : reference T E 0 A) (hw : |ω| ≤ unknown B T.c E η s) :
    mimics T E ω A := by
  obtain ⟨u,v,hu,hu',hv',hv,hj⟩ := split_drives hd hs.1 hs.2.1 hw
  refine ⟨u,hu,?_⟩
  intro e j he hj'
  obtain ⟨hx,F,hF,hq⟩ := ha e j he hj'
  obtain ⟨P,hP⟩ := Rig.exact_camera hr F
  have heq := (hq P hP).trans (exact_frame hr hP)
  rw [Rig.runs,(Rig.electric_swirl hr he _ _).1] at hF
  obtain ⟨G,hG,hg⟩ := hc.join hd hb ht hf hs he hj' hF hv' hu' hv hj
  rw [(Rig.electric_swirl hr he _ _).1]
  refine ⟨fun z => ?_,hx,G,?_,?_⟩
  · exact ⟨E.β,u+j,by simpa [Experiment.field] using hd.2.2.2.2.2.2.1,
      by simpa [Experiment.field] using hu,rfl⟩
  · rw [Rig.runs,(Rig.electric_swirl hr he _ _).1]
    exact hG.2.2.2
  intro Q hQ
  rwa [heq,exact_frame hr hQ]

theorem unknown_range (hd : E.valid B) (hη : 0 ≤ η) (hs : 0 ≤ s) (c : Cell) :
    0 ≤ unknown B c E η s ∧ unknown B c E η s ≤ E.Ω :=
  ⟨le_min hd.2.1 (add_nonneg (add_nonneg hd.2.2.2.2.2.2.2
    (Experiment.noise_nonneg (replace_power hd hη) c)) hs),min_le_left _ _⟩

theorem adverse_image (hc : Comparison B C b₀) (hr : T.ready)
    (hb : B.contains T.c T.E.B.k T.E.θ) (hd : E.valid B) (ht : b₀ ≤ E.β)
    (hf : feed T.c T.E.B.k E.t E.h) (hs : Imaging.split B T.c E C η s) :
    obstruction T E (unknown B T.c E η s) := by
  let τ := unknown B T.c E η s
  obtain ⟨hl,hu⟩ := unknown_range hd hs.1 hs.2.1 T.c
  have hh (A : Schedule) (ha : reference T E 0 A) (x : ℝ) (hx : |x| ≤ τ) :=
    shared_image hc hr hb hd ht hf hs ha hx
  refine ⟨hh,?_⟩
  intro I _
  by_cases h : E.Ω-I ≤ τ
  · refine ⟨0,by simpa using hd.2.1,?_⟩
    intro A ha x _
    let a := if 0 ≤ x then τ else -τ
    have hab : |a| = τ := by unfold a; split <;> simp [abs_of_nonneg hl,τ]
    refine ⟨a,hab.le.trans hu,hh _ ha _ hab.le,?_⟩
    rw [max_eq_right h]
    unfold a
    split
    next hx => exact (le_add_of_nonneg_right hx).trans (le_abs_self _)
    next hx => exact (show τ ≤ -(-τ+x) by linarith).trans (neg_le_abs _)
  have he := (abs_of_nonneg hd.2.1).le
  refine ⟨E.Ω,he,fun _ ha j hj => ⟨E.Ω,he,reference_mimics hr hd ha,?_⟩⟩
  rw [max_eq_left (le_of_not_ge h)]
  exact (sub_le_iff_le_add.mpr (by linarith only [(abs_le.mp hj).1])).trans (le_abs_self _)

end Fusion.Geometry.Imaging
