module

public import Fusion.Geometry.Peak
public import Fusion.Geometry.OffsetField
public import Fusion.Geometry.Landings
public import Fusion.Geometry.BentPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport MeasureTheory

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ξ u σ : ℝ}

theorem peak_arrival (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hξ : |ξ| ≤ X.U)
    (hu : |u| ≤ S.I) (hσ : σ = 1 ∨ σ = -1) :
    D.receives K V (X.magnet S k ξ u) σ ∧ D.registered S K V (X.magnet S k ξ u) σ := by
  obtain ⟨_,hl,hp,he,_⟩ := hr
  obtain ⟨ha,hb⟩ := physical_arrival D S K V hl k hk _ _ u σ
    (CoilLine.state he hξ) hu ((abs_eq zero_le_one).mpr hσ)
  exact ⟨ha,hb hp⟩

theorem peak_slope (hr : D.peakRange S X K V) :
    0 < D.lowerSlope S K V ∧ D.lowerSlope S K V ≤ D.upperSlope S K V := by
  obtain ⟨_,hm⟩ := peak_arrival hr (k := K) ⟨hr.1.2.1,le_rfl⟩
    (ξ := 0) (by rw [abs_zero]; exact X.size) (u := 0) (by rw [abs_zero]; exact S.reach) (.inl rfl)
  let B := X.magnet S K 0 0
  have hh : 0 ≤ D.stripHeight K V := by
    have := D.depth
    have := D.P.span
    have := D.C.growing
    have hv : 0 < V := zero_lt_one.trans hr.2.1.2.1
    unfold stripHeight legError legRange
    positivity
  have hc : B.center D.C.D 1 ∈ D.slab K V B 1 :=
    ⟨sub_le_self _ hh,le_add_of_nonneg_right hh⟩
  have hd := (hm.2.1 _ hc).2
  exact ⟨hm.1,hd.1.trans hd.2⟩

theorem resolve_landing (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hξ : |ξ| ≤ X.U)
    (hu : |u| ≤ S.I) {c : Cell} (F : Flux c) (hc : c.Q = D.C.Q) (hσ : σ = 1 ∨ σ = -1)
    {h : ℝ} (hh : 0 < h) :
    (∃ μ, D.resolved S X K V k ξ u h σ F μ) ∧
    (D.labelError V ≤ D.lowerSlope S K V * h / 2 →
      ∀ μ, D.lands V (X.magnet S k ξ u) σ F μ → D.resolved S X K V k ξ u h σ F μ) := by
  obtain ⟨hw,hm⟩ := peak_arrival hr hk hξ hu hσ
  obtain ⟨μ,hμ,he⟩ := exact_landing hw hm F hc
  constructor
  · refine ⟨μ,hμ,?_⟩
    filter_upwards [he] with z hz
    rw [hz,sub_self,abs_zero]
    exact div_nonneg (mul_nonneg hm.1.le hh.le) (by norm_num)
  · intro hε ν hν
    exact ⟨hν,hν.2.mono fun _ hz => (hw.2.1 _ _ hz).2.2.trans hε⟩

theorem peak_flow (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hξ : |ξ| ≤ X.U)
    (hu : |u| ≤ S.I) : D.hasFlow S X K V k ξ u := by
  intro a ha
  have hs := CoilLine.state hr.2.2.2.1 hξ
  have hb := narrow_fit hr.1 ha
  constructor
  · obtain ⟨c,hc⟩ := bent_cell hb hs hu
    obtain ⟨F,hF⟩ := Island.curved_exists (admissible_bend hb hk hs hu hc)
    exact ⟨c,F,hc,hF⟩
  intro c F hc σ hσ h hh
  exact resolve_landing hr hk hξ hu F hc.1.2.2.1 hσ hh

end Fusion.Geometry.Hardware
