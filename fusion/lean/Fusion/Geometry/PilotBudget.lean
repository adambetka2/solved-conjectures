module

public import Fusion.Geometry.PilotShift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Pilot

open Set Real Transport Island

open MeasureTheory CellTest Strip

variable {W : ScanRange} {T : Rig} {D : Limits} {s : State} {p : Trial T} {F : Flux T.c}
    {β η j C L h x y z u b : ℝ} {φ ψ : ℝ → ℝ}

structure Station (W : ScanRange) (T : Rig) (D : Limits) (β C h : ℝ) : Prop where
  cover : W.covers T
  allowed : D.valid
  grades : available W D.L
  scale : 0 ≤ D.L
  room : 2*((D.c+D.u)*D.L) ≤ β
  drive : 0 < β
  positive : 0 < C
  response_pos : 0 < response T
  account : ∀ (ω : ℝ) (F : Flux T.c), |ω| ≤ D.Ω+D.I → T.runs 1 β ω F →
    1-load F.plus ≤ C/β^2 ∧ 1-load F.plus ≤ h ∧
    (∀ μ r, calibrated T β (D.c+D.u) F μ r →
      ∀ t ∈ Icc (0:ℝ) 1, temperature μ r t ≤ ambient T.c T.E.B.k t + h) ∧
    ∀ b φ, b ≤ D.c+D.u → shape b D.L φ → readingBand T β ω C F φ

def box (hw : W.valid) (hv : D.valid) : FlightBox :=
  ⟨W.R,W.Q,W.Θ,D.Ω+D.I,W.aMax,W.l,hw.1,hw.2.1,hw.2.2.1,add_nonneg hv.1 hv.2.1,
    hw.2.2.2.1,hw.2.2.2.2.1⟩

theorem included (hw : W.valid) (hv : D.valid) (ht : W.covers T) :
    (box hw hv).contains T.c T.E.B.k T.E.θ := by
  obtain ⟨hr,h₀,h₁,h₂,h₃,h₄,_⟩ := ht
  exact ⟨h₀,h₁,h₃,Rig.admissible hr,h₂,h₄⟩

theorem station_range (hw : W.valid) (hv : D.valid) (ha : available W D.L)
    (hl : 0 ≤ D.L) (hh : 0 < h) :
    ∃ B C, 1 ≤ B ∧ 0 < C ∧ ∀ T, W.covers T → ∀ β, B ≤ β → Station W T D β C h := by
  let G := box hw hv
  obtain ⟨N,hN,hn⟩ := power_law.2 G
  obtain ⟨K,hK,hk⟩ := dominant_face G.R G.Q G.Θ G.Ω G.K G.l
    G.span G.depth G.guide G.drive G.layer G.pad
  let U := D.c+D.u
  let C := N+U*N+tariff G U D.L*K
  let H := U+N+driftCost G*K
  have hp := add_nonneg hv.2.2.1 hv.2.2.2
  have h₀ : 0 ≤ tariff G U D.L :=
    mul_nonneg (add_nonneg (drift_nonneg G) (by positivity)) (mul_nonneg hp hl)
  have hc : N ≤ C := (le_add_of_nonneg_right (mul_nonneg hp hN.le)).trans
    (le_add_of_nonneg_right (mul_nonneg h₀ hK.le))
  have hs : N ≤ H := (le_add_of_nonneg_left hp).trans
    (le_add_of_nonneg_right (mul_nonneg (drift_nonneg G) hK.le))
  refine ⟨max 1 (max (2*(U*D.L)) (H/h)),C,le_max_left _ _,hN.trans_le hc,?_⟩
  intro T ht β hb
  obtain ⟨hβ,hr,he⟩ := (and_congr_right (fun _ => max_le_iff)).mp (max_le_iff.mp hb)
  have hβ' := zero_lt_one.trans_le hβ
  have hm : H/β ≤ h := (div_le_iff₀' hβ').mpr ((div_le_iff₀ hh).mp he)
  have hq := included hw hv ht
  obtain ⟨hd,hb'⟩ := hn T ht.1 hq
  refine ⟨ht,hv,ha,hl,hr,hβ',hN.trans_le hc,hd,?_⟩
  intro ω F hω hf
  obtain ⟨h₁,h₂⟩ := reference_estimate ht.1 hβ' (hb' β ω F hβ hω hf)
  have hj : 1-load F.plus ≤ N/β :=
    h₁.trans (div_le_div_of_nonneg_left hN.le hβ' (by nlinarith only [hβ]))
  obtain ⟨hR,hQ,hA,hv',hθ,hP⟩ := hq
  have hx := (hk _ _ _ _ _ _ _ hR hQ hA hv' hθ hP
    (Rig.turning ht.1 abs_one hβ'.le hω hf)).1
  refine ⟨h₁.trans (div_le_div_of_nonneg_right hc (by positivity)),
    hj.trans ((div_le_div_of_nonneg_right hs hβ'.le).trans hm),?_,?_⟩
  · intro μ r hg t h
    have hu := thermal_cap (B := G) ⟨hR,hQ,hA,hv',hθ,hP⟩ ht.1 hβ' hω hf hx hp hj hg h
    exact hu.trans (add_le_add le_rfl hm)
  intro b φ hu he
  exact reading_cost (B := G) ⟨hR,hQ,hA,hv',hθ,hP⟩ ht.1 hβ hω hf he hl hu hp hN h₂ h₁ hx

end Fusion.Geometry.Pilot
