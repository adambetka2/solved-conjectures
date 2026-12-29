module

public import Fusion.Geometry.HotSpot
public import Fusion.Geometry.OffsetPolicy
public import Fusion.Geometry.Current

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k I s : ℝ} {Y : Type} {O : Diagnostic Y}

theorem device_radii (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) :
    0 < X.radius S D.P k ∧ X.radius S D.P k ≤ 2 * (D.P.w + D.P.b) / (1 + S.M) := by
  have ht := CoilLine.state hr.2.2.2.1 (ξ := 0) (by rw [abs_zero]; exact X.size)
  obtain ⟨c,hc⟩ := bent_cell hr.1 ht (u := 0) (by rw [abs_zero]; exact S.reach)
  obtain ⟨hl,hu⟩ := CoilLine.radius_bounds hr.1.1 hk.1 hc
  have := hr.1.1
  have := D.P.width
  have := D.P.thickness
  exact ⟨lt_of_lt_of_le (by positivity) hl,hu⟩

theorem critical_policy (ht : D.upperStrips S X K V) (hk : k ∈ Ioc 0 K)
    (he : O.exactOn X.U) (hi : I ∈ Icc 0 S.I) (hj : D.currentPass S X k I O) :
    D.automaticPeak S X K V k I O := by
  let f := X.radius S D.P k
  let t := X.offset S D.P k
  let v := I - O.threshold X S D.P k
  have hv : 0 ≤ v ∧ (0 < v ∨ 0 < D.P.p) := by
    rcases hj with h|⟨hp,h⟩
    · exact ⟨(sub_pos.mpr h).le,Or.inl (sub_pos.mpr h)⟩
    · exact ⟨sub_nonneg.mpr h,Or.inr hp⟩
  obtain ⟨hJ,C,h₀,hC,hh,hu⟩ := ht v hv.1 hv.2
  obtain ⟨hs,hd,_⟩ := focal_sensing.2 O X.U t I X.size hi.1 he
  refine ⟨_,C,h₀,hJ,hC,hh,?_⟩
  intro h hw a ha hc
  refine ⟨fun y => (hs y).le,?_⟩
  intro ξ hξ y hy
  have h : f + v ≤ |O.command t I X.U y - ξ - t| := by
    rw [show f + v = I - O.ambiguity t X.U by unfold v Diagnostic.threshold f t; ring]
    exact hd ξ hξ y hy
  exact hu k hk ξ _ hξ ((hs y).le.trans hi.2) h _ hw a ha hc

theorem critical_witness (hr : D.peakRange S X K V) (ht : D.lowerStrips S X K V s)
    (hk : k ∈ Ioc 0 K) (he : O.exactOn X.U) (hi : I ∈ Icc 0 S.I)
    (hj : ¬ D.currentPass S X k I O) : D.adversePeak S X K V k I O := by
  let f := X.radius S D.P k
  let t := X.offset S D.P k
  let z := O.ambiguity t X.U
  let v := f - max 0 (I-z)
  have hf : 0 < f := (device_radii hr hk).1
  have h : I ≤ f+z := not_lt.mp (fun h => hj (Or.inl h))
  have hv : 0 ≤ v := sub_nonneg.mpr (max_le hf.le (by linarith))
  have hc : 0 < v ∨ D.P.p = 0 := by
    by_cases hp : D.P.p = 0
    · exact Or.inr hp
    have hh : I < f+z := not_le.mp (fun h => hj (Or.inr ⟨Nat.pos_of_ne_zero hp,h⟩))
    exact Or.inl (sub_pos.mpr (max_lt hf (by linarith)))
  obtain ⟨hG,C,h₀,hC,hh,hu⟩ := ht v hv hc
  obtain ⟨y,hy⟩ := (focal_sensing.2 O X.U t I X.size hi.1 he).2.2
  refine ⟨_,C,h₀,hG,hC,hh,y,?_⟩
  intro u hᵤ
  obtain ⟨ξ,hξ,he',hz⟩ := hy u hᵤ
  have h' : |u - ξ - t| ≤ f - v := by rw [show f-v = max 0 (I-z) by unfold v; ring]; exact hz
  exact ⟨ξ,hξ,he',hu k hk ξ u hξ (hᵤ.trans hi.2) h'⟩

theorem collision_scale {G C r J L b : ℝ} (hG : 0 < G) (hC : 0 < C) (hr' : 0 < r)
    (hJ : 0 < J) (_hL : 0 < L) (hb : 0 < b) :
    ∃ h a : ℝ, h ∈ Ioc 0 r ∧ h ∈ Ioc 0 b ∧ 0 < a ∧ C*a ≤ h ∧ L*a ≤ h ∧ J*h < G*√h := by
  let h := min (min r b) ((G/(2*J))^2)
  have hh : 0 < h := by unfold h; positivity
  have he : J*h < G*√h := by
    have hu : √h ≤ G/(2*J) := (sqrt_le_iff.mpr ⟨by positivity,min_le_right _ _⟩)
    rw [le_div_iff₀ (by positivity)] at hu
    have hs : J*√h < G := by linarith
    have hw := mul_lt_mul_of_pos_right hs (sqrt_pos_of_pos hh)
    rwa [mul_assoc, ← sq, sq_sqrt hh.le] at hw
  let a := h / max C L
  have ha' : 0 < a := by unfold a; positivity
  have he' : max C L * a = h := mul_div_cancel₀ _ (by positivity : 0 < max C L).ne'
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left C L) ha'.le).trans he'.le
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right C L) ha'.le).trans he'.le
  have h₃ : h ≤ min r b := min_le_left _ _
  exact ⟨h,a,⟨hh,h₃.trans (min_le_left _ _)⟩,⟨hh,h₃.trans (min_le_right _ _)⟩,ha',h₁,h₂,he⟩

theorem excludes_peak (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K)
    (hi : I ∈ Icc 0 S.I) (ha : D.adversePeak S X K V k I O) :
    ¬D.boundedPeak S X K V k I O := by
  obtain ⟨G,C,r,hG,hC,hr',y,hy⟩ := ha
  rintro ⟨J,L,b,hJ,hL,hb,hp⟩
  obtain ⟨h,a,hr₀,hb₀,ha',h₁,h₂,he⟩ := collision_scale hG hC hr' hJ hL hb
  obtain ⟨policy,hpolicy,hu⟩ := hp h hb₀ a ha' h₂
  obtain ⟨ξ,hξ,he'',ht⟩ := hy (policy y) (hpolicy y)
  obtain ⟨hf,hs⟩ := peak_flow hr hk hξ ((hpolicy y).trans hi.2) a ha'
  obtain ⟨c,F,hf⟩ := hf
  obtain ⟨μ,hμ⟩ := (hs c F hf 1 (Or.inl rfl) h hr₀.1).1
  obtain ⟨z,_,hz⟩ := ht h hr₀ a ha' h₁ c F hf μ hμ
  have hz' := hu ξ hξ y he'' c F hf 1 (Or.inl rfl) μ hμ z
  apply (not_le.mpr he) (hz.trans (le_trans _ hz'))
  exact MeasureTheory.measureReal_mono fun _ h => ⟨h.1.le,h.2.le⟩

end Hardware

theorem critical_current : CurrentTarget := by
  intro D S X K V hr k hk Y O he I hi
  obtain ⟨_,_,_,_,_,_,h₁,h₂⟩ := peak_transfer D S X K V hr
  have hu := Hardware.critical_policy h₁ hk he hi
  have hl := Hardware.critical_witness hr h₂ hk he hi
  refine ⟨⟨fun h => by_contra fun hn => Hardware.excludes_peak hr hk hi (hl hn) h,?_⟩,hu,hl⟩
  intro h
  obtain ⟨J,C,h₀,hJ,hC,hh,ht⟩ := hu h
  exact ⟨J,C,h₀,hJ,hC,hh,fun x hx a ha hc => ⟨_,ht x hx a ha hc⟩⟩

end Fusion.Geometry
