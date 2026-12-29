module

public import Fusion.Transport.TraceGate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open CellTest Gate

variable {S : Cell} {F : Flux S} {K : Coefficients S} {ρ θ σ : ℝ}

theorem Gate.source_gap {p c u : ℝ → ℝ} (S : Cell) (hp : Measurable p)
    (hc : Continuous c) (hu : Continuous u)
    (h : ∀ x, |x - S.d| ≤ S.w+S.b → (0 ≤ c x ∧ c x ≤ 1) ∧ (0 ≤ p x ∧ p x ≤ 1) ∧
      u x = c x * p x) :
    0 ≤ S.incident p - S.incident u ∧ S.incident p - S.incident u ≤ 1 - S.incident c := by
  have hd : Continuous (fun x => 1 - c x) := continuous_const.sub hc
  have he (x : ℝ) (hx : |x - S.d| ≤ S.w+S.b) :=
    factor_gap (h x hx).1 (h x hx).2.1 (h x hx).2.2
  obtain ⟨hl,hr⟩ := S.incident_bracket hp (fun x hx => (h x hx).2.1) hu (hu.add hd)
    (fun x hx => ⟨(he x hx).2.1,(he x hx).2.2.1⟩)
  change S.incident p ≤ S.incident (fun x => u x + (1 - c x)) at hr
  rw [S.incident_add hu hd, S.incident_sub continuous_const hc, S.incident_const] at hr
  exact ⟨sub_nonneg.mpr hl, sub_le_iff_le_add'.mpr hr⟩

theorem Gate.input_gap (hs : F.steady K) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hb : branch σ) :
    0 ≤ S.reference θ σ - input S (carriedShare S θ ρ σ) ∧
    S.reference θ σ - input S (carriedShare S θ ρ σ) ≤ 1 - input S (carriedCut S ρ) := by
  let u := fun x => carriedShare S θ ρ σ (x,S.sourceY x)
  let c := fun x => carriedCut S ρ (x,S.sourceY x)
  have ht := continuous_id.prodMk S.source_continuous
  have hc : Continuous c := (cut_continuous S ρ).comp ht
  have hu : Continuous u := (carried_test hs hθ hρ σ).cont.comp ht
  apply source_gap S (S.reference_measurable θ σ) hc hu
  intro x hx
  obtain ⟨hl,hr⟩ := S.in_cell hx
  exact ⟨cut_range S ρ x (S.sourceY x),share_range hθ S.span S.depth σ hl hr,
    by unfold c u; rw [cut_value]; exact carried_value S hθ hρ hb hl hr⟩

theorem Gate.sample_charge (S : Cell) (hρ : 0 < ρ) {z : ℝ → ℝ × ℝ} (hz : Continuous z)
    (h : ∀ x, |x-S.d| ≤ S.w+S.b → |(z x).1| ≤ S.R ∧ |(z x).2| ≤ S.Q) :
    1 - S.incident (fun x => carriedCut S ρ (z x)) ≤
      S.incident (fun x => lowLabel ρ ((z x).1 * (z x).2)) +
      S.incident (fun x => lowLabel ρ (S.R*S.Q - |(z x).1*(z x).2|)) := by
  let c := fun x => carriedCut S ρ (z x)
  let l := fun x => lowLabel ρ ((z x).1 * (z x).2)
  let r := fun x => lowLabel ρ (S.R*S.Q - |(z x).1*(z x).2|)
  have ht := hz.fst.mul hz.snd
  have hc : Continuous c := (cut_continuous S ρ).comp hz
  have hl : Continuous l := (lowLabel_cont ρ).comp ht
  have hr : Continuous r := (lowLabel_cont ρ).comp (continuous_const.sub ht.abs)
  have hd : Continuous (fun x => 1 - c x) := continuous_const.sub hc
  have hv : Continuous (fun x => l x + r x) := hl.add hr
  have he := S.incident_compare hd hv (fun x hx => by
    dsimp only [c,l,r]
    rw [show z x = ((z x).1,(z x).2) from rfl, cut_value]
    exact cutoff_charge (mul_pos S.span S.depth) hρ (label_span (h x hx).1 (h x hx).2))
  rw [S.incident_sub continuous_const hc, S.incident_const, S.incident_add hl hr] at he
  exact he

theorem Gate.input_charge (S : Cell) (hρ : 0 < ρ) :
    1 - input S (carriedCut S ρ) ≤ S.labelMass ρ + S.cornerMass ρ :=
  sample_charge S hρ (continuous_id.prodMk S.source_continuous) (fun _ hx => S.in_cell hx)

theorem Flux.collector_estimate (hθ : 0 ≤ θ) (hk : K.guided θ) (hs : F.steady K)
    (hρ : 0 < ρ) (hr : ρ ≤ S.R*S.Q) (hb : branch σ) :
    |F.observed σ - S.reference θ σ| ≤ S.labelMass ρ + S.cornerMass ρ + F.cost θ K.V ρ := by
  have hu := abs_le.mp (share_error hθ hk hs hρ hr hb)
  have hc := abs_le.mp (cut_error hθ hk hs hρ hr)
  have hp := output_gap hs hθ hρ hb
  have hq := input_gap hs hθ hρ hb
  have hi := input_charge S hρ
  have hj := (abs_nonneg _).trans (cut_error hθ hk hs hρ hr)
  have he : F.cost θ K.V ρ = penalty F K θ ρ (secondRatio (S.factor θ)) (firstRatio (S.factor θ)) +
      penalty F K θ ρ 2016 32 := by unfold cost penalty; ring
  unfold Flux.net at hu hc
  rw [he, abs_le]
  constructor <;> linarith only [hu.1,hu.2,hc.1,hp.1,hp.2,hq.1,hq.2,hi,hj]

theorem resistance_bounds : ResistanceTarget := by
  refine ⟨fun _ _ _ hg hn => Coefficients.guide_of_normalized hg hn,
    fun S _ hρ h => S.corner_zero hρ h, ?_, ?_⟩
  · intro S θ σ hθ _
    exact ⟨fun z => share_range hθ S.span S.depth σ (abs_le.mpr z.1.property)
      (abs_le.mpr z.2.property), S.reference_range hθ σ⟩
  intro S K F θ ρ hθ hk hs hρ hr
  exact ⟨Flux.radial_bound hθ hk hs, fun _ => Flux.collector_estimate hθ hk hs hρ hr⟩

end Fusion.Transport
