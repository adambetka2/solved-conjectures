module

public import Fusion.Geometry.ScanValues
public import Fusion.Geometry.FirstReturn

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport Hardware

theorem Hardware.certification {D : Hardware} {S : Section} (B : Limits) {K V e : ℝ}
    (hb : D.bendFits S K) (hl : D.legFits S K V) (hw : D.curveTracks S K e) :
    D.certify S B K V e := by
  intro k hk J hc x z s₀ s τ hf
  have ht := D.constant_tilted S B J k
  have hs := D.constant_scan S B J k
  have hu := D.tilted_state S B J k
  have hp := D.scan_state S B J k
  have h₀ := order_chain hb hk ht hu
  have h₁ := order_chain hb hk hs hp
  have hr := sensor_rotation S J k hc
  refine ⟨?_,order_chain hb hk (ht.trans hu) (Set.Subset.refl _),
    order_chain hb hk (Set.Subset.refl _) (ht.trans hu),h₀,h₁,?_,?_,?_⟩
  · intro A Z u ht' hu'
    exact ⟨curve_exists B hb hk ht' hu',fun _ h => reception hl hk ht' hu' h⟩
  · intro hd
    obtain ⟨ha,hb'⟩ := (hr.2.1 _ rfl).2.2 hd.1
    have hu' : S.admissible (S.turnedCommand J k) := fun _ => (ha _).trans hd.1.2
    have hg : D.guarantee S B k (-τ) (S.tiltedAction J k (S.turnedCommand J k)) := by
      rintro A Z u h ⟨ε,hε,rfl⟩ c F d ho
      exact steady_margin hb hk h (hu' _) hw hf hd (hb' A Z ε h hε) ho
    exact ⟨hu',hg,csInf_le h₀.2.1 ⟨_,⟨_,hu',rfl⟩,hg⟩⟩
  · intro hj
    have he := fixed_collision hb hk hw hf hc hj
    exact ⟨he,conflict_floor hb hk he⟩
  · intro hv hd
    obtain ⟨ha,hb'⟩ := (hr.2.2 hv _ rfl).2.2 hd.1
    have hu' : S.admissible (S.threeCommand J k) := fun _ => (ha _).trans hd.1.2
    have hg : D.guarantee S B k (-τ) (S.scanAction J k (S.threeCommand J k)) := by
      rintro A Z u h ⟨p,hp',rfl⟩ c F d ho
      exact steady_margin hb hk h (hu' _) hw hf hd (hb' p A Z h hp') ho
    exact ⟨hu',hg,csInf_le h₁.2.1 ⟨_,⟨_,hu',rfl⟩,hg⟩⟩

theorem curved_decision : CurvedChoiceTarget := by
  intro D S B K V hb hl
  refine ⟨fun _ => certification B hb hl,
    fun _ _ _ h => certification B hb hl (bend_tracks hb h),?_⟩
  intro h e he
  obtain ⟨a₁,ha,hh⟩ := uniform_curve hb h he
  exact ⟨a₁,ha,fun a h₀ h₁ => certification B (narrow_fit hb h₀) hl (hh a h₀ h₁)⟩

end Fusion.Geometry
