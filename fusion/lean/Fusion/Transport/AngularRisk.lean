module

public import Fusion.Transport.AngularTable
public import Fusion.Transport.ProbeSequence
public import Fusion.Geometry.FrameShift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

open Probe Probe.Experiment

variable {B : FlightBox} {S : Cell} {E : Experiment} {F G : Flux S} {T : Table S}
    {k θ β e ω ω₀ u j p t c C m₀ s₀ L D I X w R : ℝ}

theorem exact_report (hd : E.valid B) (ht : E.reference k θ ω T) :
    accepts E S k θ ω (record T) := by
  intro e j p t he hj _
  have hv := (hd.field he (ω+j)).nominal S k θ
  refine ⟨_,T e j,hv,(ht e j he hj).2,?_⟩
  rw [record,sub_self,abs_zero]
  exact add_nonneg hd.2.2.2.2.1 (mul_nonneg (abs_nonneg _) hd.2.2.2.2.2.1)

theorem hidden.accepts_all {A : Report} (hd : E.valid B) (hb : B.contains S k θ)
    (hh : hidden E S k θ ω A) : accepts E S k θ ω A := by
  obtain ⟨u,_,_,hu⟩ := hh
  obtain ⟨T,hT⟩ := nominal_table hd hb u
  intro e j p t he hj hp
  have hf := (hT e j he hj).2
  exact ⟨_,_,(hu e j he hj).1,hf,(hu e j he hj).2 _ hf p t hp⟩

theorem risk_ceiling (hd : E.valid B) (S : Cell) (k θ : ℝ) (hi : 0 ≤ I) :
    E.Ω ∈ allowed E S k θ I ∧ risk E S k θ I ≤ E.Ω := by
  have hz : E.Ω ∈ allowed E S k θ I := ⟨hd.2.1,fun _ => 0,fun _ => by rwa [abs_zero],
    fun _ _ h _ => by simpa using h⟩
  exact ⟨hz,csInf_le ⟨0,fun _ hm => hm.1⟩ hz⟩

theorem obstruction_of_hidden (hd : E.valid B) (hb : B.contains S k θ) (hr : 0 ≤ R)
    (hh : ∀ T : Table S, E.reference k θ 0 T → ∀ ω, |ω| ≤ min E.Ω R →
      hidden E S k θ ω (record T)) :
    obstruction E S k θ R := by
  have ha (T : Table S) (ht : E.reference k θ 0 T) (ω : ℝ) (hw : |ω| ≤ min E.Ω R) :=
    (hh T ht ω hw).accepts_all hd hb
  refine ⟨fun T ht ω hw => ⟨ha T ht ω hw,hh T ht ω hw⟩,?_⟩
  intro I hi
  have hz := risk_ceiling hd S k θ hi
  have hl : Imaging.cap E I R ≤ risk E S k θ I := by
    refine le_csInf ⟨_,hz.1⟩ ?_
    rintro d ⟨_,action,hs,hp⟩
    refine max_le ?_ ?_
    · obtain ⟨T,hT⟩ := nominal_table hd hb E.Ω
      have h := hp _ _ (abs_of_nonneg hd.2.1).le (exact_report hd hT)
      linarith only [(abs_le.mp h).2,(abs_le.mp (hs (record T))).1]
    obtain ⟨T,hT⟩ := nominal_table hd hb 0
    have hu : 0 ≤ min E.Ω R := le_min hd.2.1 hr
    have he := (abs_of_nonneg hu).le
    have hn : |-(min E.Ω R)| ≤ min E.Ω R := by rwa [abs_neg]
    have h₁ := hp _ _ (he.trans (min_le_left _ _)) (ha T hT _ he)
    have h₂ := hp _ _ (hn.trans (min_le_left _ _)) (ha T hT _ hn)
    linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1]
  refine ⟨hl,hz.2,fun hx => le_antisymm hz.2 ?_⟩
  exact (min_eq_left hx).symm.le.trans ((le_max_right _ _).trans hl)


theorem obstruction_of_shift (hd : E.valid B) (hb : B.contains S k θ) (hx : 0 ≤ X)
    (hs : ∀ (u e j : ℝ), |u| ≤ X → |u| ≤ E.Ω → |j| ≤ E.Ω →
      ∀ F G : Flux S, F.turns k θ e E.β (0+j) B.Ω → G.turns k θ e E.β (u+j) B.Ω →
      ∀ p t, |p| * E.h ≤ 1 → |F.wave p t-G.wave p t| ≤ E.ε+|p| * E.ρ) :
    obstruction E S k θ (E.ζ+X) := by
  have hn := hd.2.2.2.2.2.2.1
  have hz := hd.2.2.2.2.2.2.2
  refine obstruction_of_hidden hd hb (add_nonneg hz hx) ?_
  intro T ht ω hw
  let u := trim X ω
  have hu : |u| ≤ E.Ω :=
    (Imaging.trim_diminishes hx ω).trans (hw.trans (min_le_left _ _))
  have hf : |u-ω| ≤ E.ζ := by
    rw [abs_sub_comm]
    exact trim_margin hx ((hw.trans (min_le_right _ _)).trans_eq (add_comm _ _))
      (by simpa using hz)
  refine ⟨u,hu,hf,?_⟩
  intro e j he hj
  refine ⟨fun _ => ⟨E.β,u+j,by simpa [Experiment.field] using hn,
    by simpa [Experiment.field] using hf,rfl⟩,?_⟩
  intro F hF
  exact hs u e j (trim_range hx ω) hu hj (T e j) F
    ⟨he,hd.fast.le,Imaging.shift_bound hd (by rw [abs_zero]; exact hd.2.1) hj,(ht e j he hj).2⟩
    ⟨he,hd.fast.le,Imaging.shift_bound hd hu hj,hF⟩

end Angular

end Fusion.Transport
