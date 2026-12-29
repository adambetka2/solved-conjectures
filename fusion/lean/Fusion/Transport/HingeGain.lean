module

public import Fusion.Transport.WidthGradient
public import Fusion.Transport.SpotFloor
public import Fusion.Transport.SlabFloor

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry CellTest

variable {S : Cell} {F : Flux S} {k θ β Ω R Q K ρ l x y ε ζ r h z : ℝ} {v : Flow S}

theorem Flux.expand_output (hs : F.movingSteady k θ v) (he : 0 < ε) (ρ t : ℝ) :
    F.output (expandHinge t (thickening S ρ ε)) ≤ F.output (exactHinge t)+ε := by
  have hh : F.output (expandHinge t (thickening S ρ ε)) = F.output (carried (bentHinge t ε)) := by
    simp [output,expandHinge,thickening,inset,tensor,pad,Even.neg_pow (by decide : Even 4),carried]
  have hc : Continuous (fun _ : ℝ × ℝ => ε) := continuous_const
  have ht := F.output_add (exact_continuous t) hc
  rw [F.moving_const hs] at ht
  rw [hh,← ht]
  exact F.output_compare (carried_smooth (hinge_smooth t ε)).continuous
    ((exact_continuous t).add hc) (fun x y _ _ => hinge_cap he t (x*y))

theorem Island.expand_input (hl : 0 < l) (hp : 0 < ρ) (he : 0 < ε) (hf : S.insidePad k l)
    (t : ℝ) :
    let r := ρ*l^16
    bentInput S k (fun x y => max (x*y-t) 0) +
      r/48*bentInput S k (fun x y => lowLabel (r/4) (x*y-t)) ≤
      bentInput S k (fun x y => expandHinge t (thickening S ρ ε) (x,y)) := by
  intro r
  let f (x : ℝ) := max (sampleLabel S k x-t) 0
  let g (x : ℝ) := lowLabel (r/4) (sampleLabel S k x-t)
  have hc : Continuous f := ((label_continuous S k).sub continuous_const).max continuous_const
  have hg : Continuous g := (lowLabel_cont _).comp ((label_continuous S k).sub continuous_const)
  have hu := (expand_smooth t (thick_smooth S ρ ε) (thick_pos S hp he)).continuous
  change S.incident f + r/48*S.incident g ≤ _
  have h₁ : Continuous (fun x => r/48*g x) := continuous_const.mul hg
  rw [← S.incident_scale,← S.incident_add hc h₁]
  refine S.incident_compare (hc.add h₁)
    (hu.comp (S.bent_continuous k)) ?_
  intro x hx
  obtain ⟨hl₁,hl₂,hl₃,hl₄⟩ := hf x hx
  exact hinge_spot (show 0 < ρ*l^16 by positivity)
    (thick_source hl hp he hl₁ hl₂ hl₃ hl₄) t (sampleLabel S k x)

theorem Flux.gain_test (ha : Island.admissible S k θ) (hf : S.insidePad k l)
    (hv : limited v (β+Ω)) (hz : Island.transverse v ζ) (hs : F.movingSteady k θ v)
    (hl : 0 < l) (hp : 0 < ρ)
    (hg : 8*ρ*insetCap S.R S.Q*insetSlope S.R S.Q ≤ 1)
    (hc : 16*ρ^2*(insetCap S.R S.Q)^3*capacity S (β+Ω) ≤ S.a^2) (t : ℝ) :
    let r := ρ*l^16
    r/48*bentInput S k (fun x y => lowLabel (r/4) (x*y-t)) ≤ F.hingeShift k t+F.hingeCost k ζ := by
  intro r
  apply le_of_forall_pos_le_add
  intro ε he
  let d := min ε (ρ*(insetCap S.R S.Q)^2)
  have hd : 0 < d := lt_min he (mul_pos hp (sq_pos_of_pos
    (mul_pos (pow_pos S.span _) (pow_pos S.depth _))))
  have hh := expand_smooth t (thick_smooth S ρ d) (thick_pos S hp hd)
  exact (Flux.hinge_test hs hh (Flux.expand_output hs hd ρ t)
    (expand_input hl hp hd hf t)
    (thick_rate ha hv hz hp hd (min_le_right _ _) hg hc t)).trans
      (add_le_add le_rfl (min_le_left _ _))

theorem Island.hinge_focus (hk : 0 < k) (hm : 0 < S.m) (hu : S.m ≤ 1)
    (hr : 0 < r) (hh : 0 < h) (hh' : h ≤ 1)
    (hz : |deriv (sampleLabel S k) z| ≤ √(r/2)/2)
    (hw : focusedWidth S z (√(r/2)) h) :
    h/4 ≤ bentInput S k (fun x y => lowLabel (r/4) (x*y-sampleLabel S k z)) := by
  have hp := sqrt_pos_of_pos (show 0 < r/2 by positivity)
  have hc := (lowLabel_cont (r/4)).comp
    ((label_continuous S k).sub (continuous_const (y := sampleLabel S k z)))
  refine (slab_floor hp hh hh' hw).trans ?_
  have hi := div_pos (show 0 < r/2 by positivity) S.span
  have he := mul_div_cancel₀ (r/2) S.span.ne'
  rw [← one_mul (S.incident _)]
  refine slab_compare zero_lt_one hp hc (fun _ _ => (lowLabel_range _ _).1) ?_
  intro x _ hx
  have ht := root_span (x := x) (z := z) hk hm hu hi (by rw [he]; exact hz)
    (by rw [he]; exact hx)
  rw [he,show r/2/2 = r/4 by ring] at ht
  exact (lowLabel_full (by positivity) ht).ge

theorem hinge_gain : HingeGainTarget := by
  intro R Q Ω K l hr hq ho hk hl
  have hC := smoothing_pos hr hq ho hk
  refine ⟨smoothing R Q Ω K*l^16,by positivity,?_⟩
  rintro S F k θ β ζ v rfl rfl ha hv hp hb hm hz hf r
  obtain ⟨hh,hg,hc⟩ := smoothing_budget ha ho hb
  have he : r = smoothing S.R S.Q Ω K*S.a/√β*l^16 := by unfold r; ring
  have hr' : 0 < r := he.symm ▸ mul_pos hh (pow_pos hl _)
  have hu (t : ℝ) : r/48*bentInput S k (fun x y => lowLabel (r/4) (x*y-t)) ≤
      F.hingeShift k t + F.hingeCost k ζ := by
    rw [he]
    exact Flux.gain_test hv hp hm hz hf hl hh hg hc t
  refine ⟨hu,?_⟩
  intro h₁ h₂ h z hh' hh'' hd hw
  refine le_trans ?_ (hu (sampleLabel S k z))
  rw [show r*h/192 = r/48*(h/4) by ring]
  exact mul_le_mul_of_nonneg_left (hinge_focus hv.1 h₁ h₂ hr' hh' hh'' hd hw) (by positivity)

end Fusion.Transport
