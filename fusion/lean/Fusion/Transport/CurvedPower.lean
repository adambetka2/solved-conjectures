module

public import Fusion.Transport.CurvedError

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open CellTest Gate Geometry Island

variable {S : Cell} {F : Flux S} {k θ Θ ρ σ : ℝ}

theorem Island.intake_gap (ha : Island.admissible S k θ) (hρ : 0 < ρ) (hb : branch σ) :
    let u := test S.R S.Q ρ σ k θ
    let d := S.curvedReference k θ σ - bentInput S k (fun x y => u (x,y))
    0 ≤ d ∧ d ≤ 1 - bentInput S k (fun x y => carriedCut S ρ (x,y)) := by
  have hc := (cut_continuous S ρ).comp (S.bent_continuous k)
  have hu := (test_smooth S.span S.depth hρ σ k θ).continuous.comp (S.bent_continuous k)
  apply source_gap S (S.curved_measurable k θ σ) hc hu
  intro x hx
  obtain ⟨hl,hr⟩ := ha.2.2.2 x hx
  refine ⟨cut_range S ρ _ _,S.curved_at ha σ hb x hx,?_⟩
  simp only [Function.comp_apply,cut_value]
  exact test_value ha hρ hb hl hr

theorem Flux.curve_estimate (ha : Island.admissible S k θ) (ht : θ ≤ Θ)
    (hs : F.curvedSteady k θ) (hρ : 0 < ρ) (hb : branch σ) :
    |F.observed σ - S.curvedReference k θ σ| ≤ S.curvedLabels k ρ + S.curvedCorners k ρ +
      2*Island.charge S.R S.Q Θ ρ*S.a^2 := by
  have hm {x y : ℝ} (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :=
    peak_bound S.span S.depth hρ ha.1.le ha.2.1 ha.2.2.1 ht hx hy
  have hu := test_smooth S.span S.depth hρ σ k θ
  have h₁ := error_bound ha ht hs hρ hu
    (fun x y h => by simp [test,fraction,h])
    (fun _ _ hx hy h => ⟨parallel_zero ha hρ hb hx hy h,(hm hx hy).2 σ hb⟩)
  have h₂ := error_bound ha ht hs hρ (cap_smooth S.R S.Q ρ)
    (fun _ _ h => h)
    (fun _ _ hx hy _ => ⟨parallel_cap _ _ _ _ _ _ _,(hm hx hy).1⟩)
  rw [cap_eq S] at h₂
  have hp := branch_gap (F.curved_total hs) hb hu.continuous (test_edge ha hρ hb) (test_wall ha hρ hb)
  have hq := intake_gap ha hρ hb
  have hi := sample_charge S hρ (S.bent_continuous k) ha.2.2.2
  change 1 - bentInput S k (fun x y => carriedCut S ρ (x,y)) ≤
    S.curvedLabels k ρ + S.curvedCorners k ρ at hi
  have hj := (abs_nonneg _).trans h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,hp.1,hp.2,hq.1,hq.2,hi,hj]

theorem curve_bounds : CurveTarget := by
  intro R Q Θ ρ _ _ _ hρ _
  let C := 2*Island.charge R Q Θ ρ
  have hc : 0 ≤ C := mul_nonneg (by norm_num) (charge_nonnegative _ _ _ hρ)
  constructor
  · refine ⟨C,hc,?_⟩
    intro S F k θ hr hq ha ht hs σ hb
    subst R Q
    exact F.curve_estimate ha ht hs hρ hb
  intro ε hε
  refine ⟨√(ε/(C+1)),by positivity,?_⟩
  intro S F k θ hr hq hw ha ht hs σ hb
  have he := (le_sqrt S.layer.le (by positivity)).mp hw
  have hd := (le_div_iff₀ (by positivity : 0 < C+1)).mp he
  have hm : C*S.a^2 ≤ ε := by linarith only [hd,sq_nonneg S.a]
  subst R Q
  exact (F.curve_estimate ha ht hs hρ hb).trans (add_le_add_right hm _)

end Fusion.Transport
