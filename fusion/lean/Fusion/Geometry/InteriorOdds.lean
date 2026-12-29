module

public import Fusion.Geometry.IncidentPad
public import Fusion.Transport.CrossingOrder

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport

variable {S : Section} {D : Hardware} {k θ x y l s : ℝ} {c : Cell}

theorem interior_odds {b p q : ℝ} (hs : s ∈ Ioc 0 (1/4)) (hq : q ∈ Icc 0 (1/4))
    (hl : 2*s ≤ b) (hu : b ≤ 1 - 2*s)
    (h : (1-q)*(2*s)/(1-q*(2*s)) ≤ p ∧ p ≤ b/(1-q+q*b)) : s ≤ p ∧ p ≤ 1-s := by
  obtain ⟨hs₀,hs₁⟩ := hs
  obtain ⟨hq₀,hq₁⟩ := hq
  have hb : 0 ≤ b := by linarith
  have hb' : b ≤ 1 := by linarith
  have hd : 0 < 1-q+q*b := by linarith [mul_nonneg hq₀ hb]
  constructor
  · apply le_trans _ h.1
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg hq₀ (sq_nonneg s)]
  · apply le_trans h.2
    rw [div_le_iff₀ hd]
    have h₀ := mul_nonneg (sub_nonneg.mpr hq₁) (sub_nonneg.mpr hb')
    have h₁ := mul_nonneg (mul_nonneg hs₀.le hq₀) (sub_nonneg.mpr hb')
    linarith

theorem interior_share (ha : Island.admissible c k θ)
    (hl : 0 < l) (hs : s ∈ Ioc 0 (1/4))
    (hs₁ : 2*s ≤ (l/c.Q)/c.lengthCap θ l l)
    (hs₂ : 2*s ≤ (l/c.R)/c.lengthCap θ l l)
    (hx : l ≤ x) (hx' : x + l ≤ c.R) (hy : l ≤ y) (hy' : y + l ≤ c.Q) :
    s ≤ curvedShare k θ c.R c.Q 1 x y ∧
    s ≤ curvedShare k θ c.R c.Q 0 x y ∧
    ∀ σ, (σ = 1 ∨ σ = -1) → curvedShare k θ c.R c.Q σ x y ≤ 1 - s := by
  have hp := hl.trans_le hx
  have hq := hl.trans_le hy
  have hu : |x|+l ≤ c.R := by rwa [abs_of_pos hp]
  have hv : |y|+l ≤ c.Q := by rwa [abs_of_pos hq]
  obtain ⟨h₁,h₂⟩ := Interior.share_margin c ha.2.2.1 hl hl hl hl
    (hx.trans (le_abs_self _)) hu (hy.trans (le_abs_self _)) hv
  have h₃ := hs₁.trans h₁
  have h₄ := h₂.trans (sub_le_sub_left hs₂ _)
  have he := (curved_odds k θ c.R c.Q x y c.span c.depth ha.1.le ha.2.1 ha.2.2.1
    (by linarith) (by linarith)).2 0 (Or.inr (Or.inr rfl))
  have hz := Island.curvature_small ha.1.le ha.2.1 c.span c.depth
  obtain ⟨h₅,h₆⟩ := interior_odds hs ⟨hz.1,hz.2⟩ h₃ h₄
    (he.2.2.2 (2*s) (by linarith [hs.1]) h₃)
  have h₇ : curvedShare k θ c.R c.Q 1 x y = curvedShare k θ c.R c.Q 0 x y := by
    simp [curvedShare,hp]
  refine ⟨h₇.symm ▸ h₅,h₅,?_⟩
  rintro σ (rfl|rfl)
  · rwa [h₇]
  rw [curvedShare,ite_eq_right (fun h => by rcases h.2.2 with he|he <;> linarith)]
  linarith [hs.2]

def peakInput (D : Hardware) (S : Section) (X : CoilLine) (K ρ s : ℝ) : Prop :=
  ∀ k ∈ Ioc 0 K, ∀ ξ u, |ξ| ≤ X.U → |u| ≤ S.I → ∀ a (ha : 0 < a) c,
    (D.narrow a ha).bendMatch S (X.normal S ξ) (X.tangent S ξ) u c →
    ∀ x, |x-c.d| ≤ c.w+c.b →
      2*ρ ≤ |Island.sampleLabel c k x| ∧ |Island.sampleLabel c k x| + 2*ρ ≤ c.R*c.Q ∧
      s ≤ Island.sampleShare c k (D.coefficient S) 1 x ∧
      s ≤ Island.sampleShare c k (D.coefficient S) 0 x ∧
      ∀ σ, (σ = 1 ∨ σ = -1) → Island.sampleShare c k (D.coefficient S) σ x ≤ 1 - s

theorem input_reserve {X : CoilLine} {K V : ℝ} (hr : D.peakRange S X K V) :
    ∃ ρ s, ρ ∈ Ioc 0 (D.P.R*D.C.Q) ∧ s ∈ Ioc 0 (1/4) ∧ D.peakInput S X K ρ s := by
  obtain ⟨hb,_,_,he,_,l,hl,hsh⟩ := hr
  obtain ⟨h₁,h₂,hρ⟩ := pad_limits hl hsh
  let L := log (D.P.R*D.C.Q) - log (l*l) + D.coefficient S * (D.P.R^2+D.C.Q^2)/2
  have hp := D.P.span
  have hd := D.depth
  have hc := D.coefficient_pos S
  have hL : 0 < L := by
    have hh := log_lt_log (mul_pos hl hl) (mul_lt_mul h₁ h₂.le hl hp.le)
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hh) (by positivity)
  let s := min (1/4) (min ((l/D.C.Q)/L/2) ((l/D.P.R)/L/2))
  have hs : s ∈ Ioc 0 (1/4) := ⟨by unfold s; positivity,min_le_left _ _⟩
  have hh : s ≤ min ((l/D.C.Q)/L/2) ((l/D.P.R)/L/2) := min_le_right _ _
  refine ⟨l*l/2,s,hρ,hs,?_⟩
  intro k hk ξ u hξ hu a ha c hm x hx
  have hq : c.Q = D.C.Q := hm.2.2.1
  have hr' : c.R = D.P.R := hm.2.1
  have ht : (D.narrow a ha).sheltered S X K l := hsh
  obtain ⟨hx₁,hx₂,hy₁,hy₂⟩ := pad_position ht hk hξ hu hm hx
  obtain ⟨h₃,h₄⟩ := pad_product hl hx₁ hx₂ hy₁ hy₂
  have ha' := admissible_bend (narrow_fit hb ha) hk (CoilLine.state he hξ) hu hm
  have hL' : c.lengthCap (D.coefficient S) l l = L := by
    rw [Cell.lengthCap,Cell.diameterSq,hq,hr']
  refine ⟨h₃,h₄,interior_share (θ := D.coefficient S) ha' hl hs ?_ ?_ hx₁ hx₂ hy₁ hy₂⟩
  · rw [hL',hq]
    linarith [(le_min_iff.mp hh).1]
  · rw [hL',hr']
    linarith [(le_min_iff.mp hh).2]

end Fusion.Geometry.Hardware
