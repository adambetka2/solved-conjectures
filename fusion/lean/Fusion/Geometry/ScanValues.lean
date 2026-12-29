module

public import Fusion.Geometry.TiltBalance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Transport

variable {K k : ℝ} {S : Section} {D : Hardware} {B : Limits} {J : Access}

theorem guaranteed_ceiling (D : Hardware) (S : Section) (B : Limits) (k : ℝ) (π : ActionSet) :
    D.guarantee S B k (B.robust 1 1 1) π := by
  intro _ _ _ _ _ c F d h
  have ht : load F.plus + load F.minus + F.escape = 1 := F.curved_total h.2.1
  have hl := load_nonneg F.plus
  have hr := load_nonneg F.minus
  have hq := F.escape_nonneg
  exact (Limits.severity_bound h.2.2).trans (max_le_max
    (max_le_max (B.hot_mono (by linarith)) (B.hot_mono (by linarith))) (B.leak_mono (by linarith)))

theorem constant_nonempty (D : Hardware) (S : Section) (B : Limits) (k : ℝ) :
    (D.curveCaps S B k S.constantPolicies).Nonempty :=
  ⟨_,_,⟨0,by simpa using S.reach,rfl⟩,guaranteed_ceiling _ _ _ _ _⟩

theorem state_bounded (B : Limits) (hb : D.bendFits S K) (hk : k ∈ Ioc 0 K) :
    BddBelow (D.curveCaps S B k S.statePolicies) := by
  refine ⟨-1,?_⟩
  rintro z ⟨π,⟨f,hf,rfl⟩,hg⟩
  obtain ⟨c,F,d,h⟩ := curve_exists B hb hk (dipole_states S).1 (hf 0 S.T)
  have he := hg 0 S.T (f 0 S.T) (dipole_states S).1 rfl c F d h
  have hv : -1 ≤ B.severity d :=
    le_max_of_le_left (le_max_of_le_left (by linarith [div_nonneg d.left_nonneg B.alpha_pos.le]))
  exact hv.trans he

theorem order_chain (hb : D.bendFits S K) (hk : k ∈ Ioc 0 K) {X : Set ActionSet}
    (hl : D.curveCaps S B k S.constantPolicies ⊆ D.curveCaps S B k X)
    (hu : D.curveCaps S B k X ⊆ D.curveCaps S B k S.statePolicies) :
    D.orderedCaps S B k X := by
  have he := D.constant_nonempty S B k
  have hh := he.mono hl
  have hd := state_bounded B hb hk
  have hi := hd.mono hu
  exact ⟨hh,hi,csInf_le_csInf hd hh hu,csInf_le_csInf hi he hl⟩

theorem constant_tilted (D : Hardware) (S : Section) (B : Limits) (J : Access) (k : ℝ) :
    D.curveCaps S B k S.constantPolicies ⊆ D.curveCaps S B k (S.tiltedPolicies J k) := by
  rintro z ⟨π,⟨v,hv,rfl⟩,hg⟩
  refine ⟨_,⟨fun _ => v,fun _ => hv,rfl⟩,?_⟩
  rintro A Z u ht ⟨e,he,rfl⟩
  exact hg A Z _ ht rfl

theorem constant_scan (D : Hardware) (S : Section) (B : Limits) (J : Access) (k : ℝ) :
    D.curveCaps S B k S.constantPolicies ⊆ D.curveCaps S B k (S.scanPolicies J k) := by
  rintro z ⟨π,⟨v,hv,rfl⟩,hg⟩
  refine ⟨_,⟨fun _ => v,fun _ => hv,rfl⟩,?_⟩
  rintro A Z u ht ⟨p,hp,rfl⟩
  exact hg A Z _ ht rfl

theorem tilted_state (D : Hardware) (S : Section) (B : Limits) (J : Access) (k : ℝ) :
    D.curveCaps S B k (S.tiltedPolicies J k) ⊆ D.curveCaps S B k S.statePolicies := by
  rintro z ⟨π,⟨f,hf,rfl⟩,hg⟩
  refine ⟨_,⟨fun A Z => f (S.rotated k A Z),fun _ _ => hf _,rfl⟩,?_⟩
  intro A Z u ht hu
  exact hg A Z u ht ⟨0,by rw [abs_zero]; exact add_nonneg J.shared J.localNoise,by rwa [add_zero]⟩

theorem scan_state (D : Hardware) (S : Section) (B : Limits) (J : Access) (k : ℝ) :
    D.curveCaps S B k (S.scanPolicies J k) ⊆ D.curveCaps S B k S.statePolicies := by
  rintro z ⟨π,⟨f,hf,rfl⟩,hg⟩
  choose p hp using S.scan_zero J k
  refine ⟨_,⟨fun A Z => f (p A Z),fun _ _ => hf _,rfl⟩,?_⟩
  intro A Z u ht hu
  exact hg A Z u ht ⟨p A Z,hp A Z,hu⟩

theorem conflict_floor {τ : ℝ} (hb : D.bendFits S K) (hk : k ∈ Ioc 0 K)
    (hp : ∃ p, S.records J k p 0 S.T ∧ S.records J k p 0 (-S.T) ∧
      ∀ u, |u| ≤ S.I → D.allCurved S B k τ 0 S.T u ∨ D.allCurved S B k τ 0 (-S.T) u) :
    τ ≤ D.curveValue S B k (S.scanPolicies J k) := by
  have he := (D.constant_nonempty S B k).mono (D.constant_scan S B J k)
  apply le_csInf he
  rintro z ⟨π,⟨f,hf,rfl⟩,hg⟩
  obtain ⟨p,h₁,h₂,hu⟩ := hp
  rcases hu (f p) (hf p) with h|h
  · have hs := (dipole_states S).1
    obtain ⟨c,F,d,ho⟩ := curve_exists B hb hk hs (hf p)
    exact (h c F d ho).trans (hg _ _ _ hs ⟨p,h₁,rfl⟩ c F d ho)
  · have hs := (dipole_states S).2
    obtain ⟨c,F,d,ho⟩ := curve_exists B hb hk hs (hf p)
    exact (h c F d ho).trans (hg _ _ _ hs ⟨p,h₂,rfl⟩ c F d ho)

end Fusion.Geometry.Hardware
