module

public import Fusion.Geometry.BentArms
public import Fusion.Geometry.Sensitivity
public import Fusion.Geometry.Triplet

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport

variable {K k A Z u x z s₀ s τ e E : ℝ} {S : Section} {D : Hardware} {B : Limits}
    {J : Access} {c : Cell} {F : Flux c} {d : Delivery}

theorem curved_distance (hk : k ∈ Ioc 0 K) (ht : S.state S.M A Z) (hu : |u| ≤ S.I)
    (hw : D.curveTracks S K e) (h : D.curveTrial S B k A Z u c F d) :
    |d.left - c.curvedReference k (D.coefficient S) 1| ≤ e + B.redistribution ∧
    |d.right - c.curvedReference k (D.coefficient S) (-1)| ≤ e + B.redistribution ∧
    |d.wall - (1 - c.curvedReference k (D.coefficient S) 0)| ≤ e + B.redistribution := by
  have he := hw k hk A Z u ht hu c h.1 F h.2.1
  have hl := he 1 (Or.inl rfl)
  have hr := he (-1) (Or.inr (Or.inl rfl))
  have hq := he 0 (Or.inr (Or.inr rfl))
  norm_num [Flux.observed, oriented] at hl hr hq
  have hb : load F.plus + load F.minus + F.escape = 1 := F.curved_total h.2.1
  obtain ⟨hl',hr',hq'⟩ := h.2.2
  exact ⟨abs_le.mpr ⟨by linarith [abs_le.mp hl,abs_le.mp hl'],by linarith [abs_le.mp hl,abs_le.mp hl']⟩,
    abs_le.mpr ⟨by linarith [abs_le.mp hr,abs_le.mp hr'],by linarith [abs_le.mp hr,abs_le.mp hr']⟩,
    abs_le.mpr ⟨by linarith [abs_le.mp hq,abs_le.mp hq'],by linarith [abs_le.mp hq,abs_le.mp hq']⟩⟩

theorem steady_margin (hb : D.bendFits S K) (hk : k ∈ Ioc 0 K)
    (ht : S.state S.M A Z) (hu : |u| ≤ S.I) (hw : D.curveTracks S K e)
    (hf : D.thermalTest S B K x z s₀ s τ e) (hd : D.safeMotion S K x z E)
    (he : |S.demand S.M A Z - u| ≤ E) (ho : D.curveTrial S B k A Z u c F d) :
    B.severity d ≤ -τ := by
  obtain ⟨_,_,hz,ha,hl,hr,_⟩ := hf
  have h : |c.d| ≤ E := by rw [ho.1.2.2.2.2.2.2.1]; exact he
  have hh₁ := single_curved hb hk ht hu ho.1 (σ := 1) (.inl rfl) ha.2.2.1 hz hd h
  have hh₂ := single_curved hb hk ht hu ho.1 (σ := -1) (.inr rfl) ha.2.2.1 hz hd h
  have hh₃ := both_curved hb hk ht hu ho.1 ha hz hd h
  obtain ⟨ha',hb',hc'⟩ := curved_distance hk ht hu hw ho
  exact Limits.negative_margin (by linarith only [hl,hh₁,(abs_le.mp ha').2])
    (by linarith only [hl,hh₂,(abs_le.mp hb').2]) (by linarith only [hr,hh₃,(abs_le.mp hc').2])

theorem curved_failure (hb : D.bendFits S K) (hk : k ∈ Ioc 0 K)
    (ht : S.state S.M A Z) (hu : |u| ≤ S.I) (hw : D.curveTracks S K e)
    (hf : D.thermalTest S B K x z s₀ s τ e) (hd : S.M * S.T ≤ |S.demand S.M A Z - u|) :
    D.allCurved S B k τ A Z u := by
  intro c F d ho
  obtain ⟨_,_,_,ha,_,_,he,hm⟩ := hf
  obtain ⟨_,_,_,hi,hj,_⟩ := bend_sizing ho.1
  have ht' : c.b + c.w + D.distortion K + x ≤ |c.d| := by
    rw [hi,hj,ho.1.2.2.2.2.2.2.1]
    exact he.trans hd
  obtain ⟨hl,hr,_⟩ := curved_distance hk ht hu hw ho
  apply Limits.strong_collector
  rcases curved_single_exit hb hk ht hu ho.1 ha ht' with h|h
  · left; linarith only [h,hm,(abs_le.mp hl).1]
  · right; linarith only [h,hm,(abs_le.mp hr).1]

theorem dipole_states (S : Section) : S.state S.M 0 S.T ∧ S.state S.M 0 (-S.T) := by
  simp only [Section.state,abs_of_nonneg S.nonneg,abs_zero,abs_neg,abs_of_nonneg S.tangent]
  exact ⟨⟨le_rfl,S.normal,le_rfl⟩,⟨le_rfl,S.normal,le_rfl⟩⟩

theorem fixed_collision (hb : D.bendFits S K) (hk : k ∈ Ioc 0 K) (hw : D.curveTracks S K e)
    (hf : D.thermalTest S B K x z s₀ s τ e) (hc : S.calibrated J k) (hm : S.collision J k 0 S.T) :
    ∃ p, S.records J k p 0 S.T ∧ S.records J k p 0 (-S.T) ∧
      ∀ u, |u| ≤ S.I → D.allCurved S B k τ 0 S.T u ∨ D.allCurved S B k τ 0 (-S.T) u := by
  obtain ⟨p,hp,hp'⟩ := (Section.opposite_records hc).mp hm
  rw [neg_zero] at hp'
  refine ⟨p,hp,hp',?_⟩
  intro v hv
  rcases le_total v (S.L * S.M) with h|h
  · apply Or.inl
    apply curved_failure hb hk (dipole_states S).1 hv hw hf
    apply le_trans _ (le_abs_self _)
    unfold Section.demand
    linarith
  · apply Or.inr
    apply curved_failure hb hk (dipole_states S).2 hv hw hf
    apply le_trans _ (neg_le_abs _)
    unfold Section.demand
    linarith

end Fusion.Geometry.Hardware
