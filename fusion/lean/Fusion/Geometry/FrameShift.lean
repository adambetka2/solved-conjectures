module

public import Fusion.Geometry.FrameDifference

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Imaging

open Set Real Transport Island

open MeasureTheory Probe

variable {T : Rig} {c : Cell} {F G : Flux c} {q : Frame} {A : Schedule}
    {B : FlightBox} {E : Experiment} {f g : Bank} {L : NNReal}
    {k θ β e ω ω' t h M δ D p u ε ρ η s j C : ℝ}

open Beam

variable {b₀ v : ℝ} {H : Flux c}

theorem split_power (hs : Imaging.split B c E C η s) (hC : 0 < C) :
    η ≤ E.ε :=
  (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (obscurity_nonneg _ _ _ _ _))).trans hs.2.2.1

theorem mixed_frame (hd : E.valid B) (hC : 0 < C) (hs : Imaging.split B c E C η s)
    (hρ : E.ρ ≠ 0) (hd₁ : F.distance G ≤ η) (hd₂ : |ω-ω'| ≤ s)
    (hh : (off G e).distance (off H e) ≤ C*obscurity B c E.β ω ω')
    (hv : variations c G H C (stepSize B c E.β ω ω' E.h)) :
    near (ideal F) (ideal H) E.ε E.ρ := by
  intro M L f hM hf hl
  have ha := marked_gap hM hf (hl.resolve_left hρ) hv e
  have hb := (ideal_difference F G hM hf).trans (mul_le_mul_of_nonneg_left hd₁ hM)
  obtain ⟨hu,hw⟩ := drive_cost B c hd hd₂
  have hi := (mul_le_mul_of_nonneg_left hw hC.le).trans hs.2.2.2
  have hj := hh.trans (mul_le_mul_of_nonneg_left hu hC.le)
  refine (abs_sub_le _ (tally (ideal G) f) _).trans ((add_le_add hb ha).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hi L.coe_nonneg,
    mul_le_mul_of_nonneg_left hj hM,mul_le_mul_of_nonneg_left hs.2.2.1 hM]

theorem Comparison.followup (hc : Comparison B C b₀) (hd : E.valid B)
    (hb : B.contains c k θ) (hr : b₀ ≤ E.β) (hf : feed c k E.t E.h)
    (hs : Imaging.split B c E C η s)
    (ht : G.turns k θ e E.β ω B.Ω) (hw : |ω'| ≤ B.Ω)
    (hi : F.distance G ≤ η) (hj : |ω-ω'| ≤ s) :
    ∃ H : Flux c, H.turns k θ e E.β ω' B.Ω ∧ near (ideal F) (ideal H) E.ε E.ρ := by
  by_cases hρ : E.ρ = 0
  · have hh : ω = ω' := sub_eq_zero.mp (abs_nonpos_iff.mp
      (hj.trans_eq (precision_zero hd hc.positive hs hρ)))
    subst ω'
    refine ⟨G,ht,?_⟩
    intro M L f hM hm _
    rw [hρ,mul_zero,add_zero]
    exact (ideal_difference F G hM hm).trans (mul_le_mul_of_nonneg_left
      (hi.trans (split_power hs hc.positive)) hM)
  obtain ⟨H,hh,ho,hv⟩ := hc.shift c G k θ e E.β ω ω' hb ht hr hw
  exact ⟨H,hh,mixed_frame hd hc.positive hs hρ hi hj ho (hv E.t E.h hd.2.2.2.1 hf)⟩

theorem shift_bound (hd : E.valid B) (hv : |v| ≤ E.Ω) (hj : |j| ≤ E.Ω) :
    |v+j| ≤ B.Ω :=
  (abs_add_le _ _).trans ((add_le_add hv hj).trans (by rw [← two_mul]; exact hd.2.2.1))

theorem replace_power (hd : E.valid B) (hη : 0 ≤ η) :
    ({E with ε := η}).valid B :=
  ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hη,hd.2.2.2.2.2⟩

theorem Comparison.join (hc : Comparison B C b₀) (hd : E.valid B)
    (hb : B.contains c k θ) (hr : b₀ ≤ E.β) (hf : feed c k E.t E.h)
    (hs : Imaging.split B c E C η s) (he : |e| = 1) (hj : |j| ≤ E.Ω)
    (ht : F.movingSteady k θ (swirl c k θ e E.β (0+j)))
    (hv : |v| ≤ E.Ω) (hu : |u| ≤ E.Ω)
    (hv' : |v| ≤ ({E with ε := η}).noise B c.a) (hu' : |v-u| ≤ s) :
    ∃ H : Flux c, H.turns k θ e E.β (u+j) B.Ω ∧ near (ideal F) (ideal H) E.ε E.ρ := by
  have hh : rapidFloor c.R c.Q B.Θ B.K ≤ E.β := by
    rw [hb.1,hb.2.1]
    exact hc.fast.trans hr
  have hg := detector_report c k θ B.Θ B.K e E.β (0+j) hb.2.2.2.1 hb.2.2.2.2.1
    hb.2.2.1 he hh
  obtain ⟨G,hG,_,hd₁⟩ := hg.2 F ht (v+j) η hs.1
    (Experiment.noise_price (replace_power hd hs.1) hb hv' j)
  exact hc.followup hd hb hr hf hs (G := G) (ω := v+j)
    ⟨he,hd.fast.le,shift_bound hd hv hj,hG⟩ (shift_bound hd hu hj) hd₁
    (by rwa [add_sub_add_right_eq_sub])

theorem trim_diminishes (h : 0 ≤ s) (x : ℝ) : |trim s x| ≤ |x| := by
  simpa using trim_margin h (d := 0) (v := x) (E := |x|)
    (by simpa using add_nonneg h (abs_nonneg x)) (by simp)

theorem split_drives (hd : E.valid B) (hη : 0 ≤ η) (hs : 0 ≤ s)
    (hw : |ω| ≤ unknown B c E η s) :
    ∃ u v, |u-ω| ≤ E.ζ ∧ |u| ≤ E.Ω ∧ |v| ≤ E.Ω ∧
      |v| ≤ ({E with ε := η}).noise B c.a ∧ |v-u| ≤ s := by
  let d := ({E with ε := η}).noise B c.a
  have hn : 0 ≤ d := Experiment.noise_nonneg (replace_power hd hη) c
  have hj := add_nonneg hn hs
  have hz := hd.2.2.2.2.2.2.2
  obtain ⟨ha,hb⟩ := le_min_iff.mp hw
  change _ ≤ E.ζ+d+s at hb
  let u := trim (d+s) ω
  have hu : |u| ≤ d+s := trim_range hj _
  have hx : |u| ≤ E.Ω := (trim_diminishes hj ω).trans ha
  refine ⟨u,trim d u,?_,hx,(trim_diminishes hn u).trans hx,trim_range hn u,?_⟩
  · rw [abs_sub_comm]
    exact trim_margin hj (by linarith only [hb]) (by simpa using hz)
  rw [abs_sub_comm]
  exact trim_margin hn hu (by simpa using hs)

end Fusion.Geometry.Imaging
