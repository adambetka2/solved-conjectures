module

public import Fusion.Transport.ContactRange
public import Fusion.Transport.ContactMoment
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Flux

open Set CellTest Island

variable {S : Cell} {F G : Flux S} {k θ C r ε : ℝ} {v w : Flow S}

private theorem side_floor (μ : FiniteMeasure (Segment r)) (f : Side r)
    {E : Set (Segment r)} (he : MeasurableSet E) (hf : ∀ x, -1 ≤ f x)
    (hh : ∀ x ∈ E, f x = 1) :
    2*(μ : Measure (Segment r)).real E-load μ ≤ ∫ x, f x ∂(μ : Measure (Segment r)) := by
  have hp (x : Segment r) : E.indicator (fun _ => (2:ℝ)) x ≤ f x+1 := by
    by_cases h : x ∈ E
    · rw [indicator_of_mem h,hh _ h]
      norm_num
    · rw [indicator_of_notMem h]
      linarith only [hf x]
  have h := integral_mono ((integrable_const _).indicator he)
    ((side_int f μ).add (integrable_const _)) hp
  simp only [Pi.add_apply] at h
  rw [integral_indicator_const _ he,integral_add (side_int f μ) (integrable_const _),
    integral_const,smul_eq_mul,smul_eq_mul] at h
  unfold load
  linarith only [h]

private theorem side_gap (μ ν : FiniteMeasure (Segment r)) (hε : 0 < ε) :
    ∃ f : Side r, ‖f‖ ≤ 1 ∧
      tvDist (μ : Measure (Segment r)) ν ≤
        (∫ x, f x ∂(μ : Measure (Segment r)))-(∫ x, f x ∂(ν : Measure (Segment r)))+4*ε := by
  let m := (μ : Measure (Segment r))
  let n := (ν : Measure (Segment r))
  obtain ⟨E,h⟩ := exists_isHahnDecomposition m n
  have hp := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨A,ha,hA,ha'⟩ := h.measurableSet.exists_isClosed_sdiff_lt (measure_ne_top n E) hp
  obtain ⟨B,hb,hB,hb'⟩ := h.measurableSet.compl.exists_isClosed_sdiff_lt
    (measure_ne_top m Eᶜ) hp
  have hd : Disjoint A B := Set.disjoint_left.mpr fun _ xa xb => (hb xb) (ha xa)
  obtain ⟨g,hg,hg',hr⟩ := exists_continuous_zero_one_of_isClosed hA hB hd
  let f : Side r := ⟨fun x => 2*g x-1,
    (continuous_const.mul g.continuous).sub continuous_const⟩
  have hf (x : Segment r) : |f x| ≤ 1 := by
    change |2*g x-1| ≤ 1
    rw [abs_le]
    constructor <;> linarith only [(hr x).1,(hr x).2]
  have h₁ := side_floor μ f hB.measurableSet (fun x => (abs_le.mp (hf x)).1)
    (fun x hx => by
      change 2*g x-1 = 1
      rw [show g x = 1 from hg' hx]; norm_num)
  have h₂ := side_floor ν (-f) hA.measurableSet
    (fun x => neg_le_neg (abs_le.mp (hf x)).2)
    (fun x hx => by
      change -(2*g x-1) = 1
      rw [show g x = 0 from hg hx]; norm_num)
  simp only [neg_apply,integral_neg] at h₂
  have h₃ : n.real (E \ A) < ε := ENNReal.toReal_lt_of_lt_ofReal ha'
  have h₄ : m.real (Eᶜ \ B) < ε := ENNReal.toReal_lt_of_lt_ofReal hb'
  rw [measureReal_sdiff ha hA.measurableSet] at h₃
  rw [measureReal_sdiff hb hB.measurableSet,measureReal_compl h.measurableSet] at h₄
  refine ⟨f,(f.norm_le zero_le_one).mpr fun x => (Real.norm_eq_abs _).le.trans (hf x),?_⟩
  change tvDist m n ≤ _
  rw [h.tvDist_eq,measureReal_compl h.measurableSet,measureReal_compl h.measurableSet]
  unfold load at h₁ h₂
  unfold m n at *
  linarith only [h₁,h₂,h₃,h₄]

theorem distance_score (F G : Flux S) (hε : 0 < ε) :
    ∃ f : Marks S, ‖f‖ ≤ 1 ∧ F.distance G ≤ F.score f - G.score f+ε := by
  have he : 0 < ε/16 := by positivity
  obtain ⟨f,hf,h₁⟩ := side_gap F.plus G.plus he
  obtain ⟨g,hg,h₂⟩ := side_gap F.minus G.minus he
  obtain ⟨h,hh,h₃⟩ := side_gap F.high G.high he
  obtain ⟨j,hj,h₄⟩ := side_gap F.low G.low he
  refine ⟨((f,g),(h,j)),max_le (max_le hf hg) (max_le hh hj),?_⟩
  simp only [distance,score,read]
  linarith only [h₁,h₂,h₃,h₄]

theorem distance_cost (hs : F.movingSteady k θ v) (hg : G.movingSteady k θ w)
    (hc : ∀ f : Marks S, exp (F.score f-C) ≤ G.score f.exponential) :
    F.distance G ^ 2 ≤ 2*C := by
  have hn := (sq_nonneg _).trans (score_cost hs hg hc (show ‖(0 : Marks S)‖ ≤ 1 by simp))
  have h : F.distance G ≤ √(2*C) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨f,hf,h⟩ := F.distance_score G hε
    exact h.trans (add_le_add (le_sqrt_of_sq_le (score_cost hs hg hc hf)) le_rfl)
  exact (pow_le_pow_left₀ (F.distance_nonneg G) h 2).trans_eq (sq_sqrt hn)

end Flux

end Fusion.Transport
