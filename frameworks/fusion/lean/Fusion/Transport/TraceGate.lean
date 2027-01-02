module

public import Fusion.Transport.DiffusionCost

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Gate

open CellTest LabelTest

variable {S : Cell} {F : Flux S} {K : Coefficients S} {ρ θ x y σ : ℝ}

theorem end_crossing {R : ℝ} (hr : 0 < R) (he : |x| = R) (θ y : ℝ) :
    crossing θ R y x = 0 := by
  rw [crossing, ← log_abs x, he, ← sq_abs x, he, div_self (by positivity : R ^ 2 ≠ 0)]
  ring

theorem on_edge (S : Cell) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hs : branch σ)
    (hx : |x| = S.R) (hy : |y| ≤ S.Q) :
    carriedShare S θ ρ σ (x,y) = carriedCut S ρ (x,y) * flag σ x := by
  rw [carried_value S hθ hρ hs hx.le hy, cut_value]
  rcases lt_or_ge |pinch (S.R*S.Q) (x*y)| (ρ/4) with h | h
  · rw [(cutoff_quiet hρ h).eq_of_nhds, zero_mul, zero_mul]
  obtain ⟨hl,hu,_⟩ := active S hθ hρ (label_span hx.le hy) h
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp (abs_pos.mp hl)
  have he := resistance_split θ S.span S.depth hp hq
  rw [end_crossing S.span hx, add_zero] at he
  have hb := resistance_pos (θ := θ) hθ hl hu
  unfold share flag
  rw [← he, div_self hb.ne']
  simp only [hl,hu,true_and]

theorem on_wall (S : Cell) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hs : branch σ)
    (hx : |x| ≤ S.R) (hy : |y| = S.Q) :
    carriedShare S θ ρ σ (x,y) = carriedCut S ρ (x,y) * 0 := by
  rw [carried_value S hθ hρ hs hx hy.le]
  simp [share, end_crossing S.depth hy]

theorem factor_gap {p c u : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1)
    (hu : u = c * p) : 0 ≤ u ∧ u ≤ p ∧ p ≤ u + (1-c) ∧ u + (1-c) ≤ 1 := by
  rw [hu]
  exact ⟨mul_nonneg hc.1 hp.1, mul_le_of_le_one_left hp.1 hc.2,
    by linarith only [mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hp.2)],
    by linarith only [mul_le_of_le_one_right hc.1 hp.2]⟩

theorem traced_gap {r : ℝ} (P : FiniteMeasure (Segment r)) {p : ℝ} {u c : ℝ → ℝ}
    (hu : Continuous u) (hc : Continuous c) (hp : 0 ≤ p ∧ p ≤ 1)
    (h : ∀ t, |t| ≤ r → (0 ≤ c t ∧ c t ≤ 1) ∧ u t = c t * p) :
    trace P u ≤ load P * p ∧ load P * p ≤ trace P u + (load P - trace P c) := by
  have hd (t : ℝ) (ht : |t| ≤ r) := factor_gap (h t ht).1 hp (h t ht).2
  have hl := trace_mono P hu (continuous_const (y := p)) (fun t ht => (hd t ht).2.1)
  have hr := trace_mono P (continuous_const (y := p))
    (hu.add (continuous_const.sub hc)) (fun t ht => (hd t ht).2.2.1)
  rw [trace_const] at hl hr
  have he : trace P (fun t => 1 - c t) = load P - trace P c := by
    simp only [sub_eq_add_neg, ← neg_one_mul (c _)]
    rw [trace_add P continuous_const (show Continuous (fun t => -1 * c t) from continuous_const.mul hc),
      trace_scale, trace_const]
    ring
  change _ ≤ trace P (fun t => u t + (1-c t)) at hr
  rw [trace_add P hu (show Continuous (fun t => 1 - c t) from continuous_const.sub hc), he] at hr
  exact ⟨hl,hr⟩

theorem flag_range (σ x : ℝ) : 0 ≤ flag σ x ∧ flag σ x ≤ 1 := by
  unfold flag
  split <;> norm_num

theorem observed_flags (F : Flux S) (hs : branch σ) :
    F.observed σ = load F.plus * flag σ S.R + load F.minus * flag σ (-S.R) := by
  have hp := S.span
  have hq := not_lt.mpr hp.le
  rcases hs with rfl | rfl | rfl <;> norm_num [Flux.observed, flag, oriented, hp, hq]

theorem cut_range (S : Cell) (ρ x y : ℝ) :
    0 ≤ carriedCut S ρ (x,y) ∧ carriedCut S ρ (x,y) ≤ 1 := by
  rw [cut_value]
  exact cutoff_range _ _ _

theorem branch_gap (he : F.total = 1) (hb : branch σ) {u : Test} (hu : Continuous u)
    (edge : ∀ {x y : ℝ}, |x| = S.R → |y| ≤ S.Q → u (x,y) = carriedCut S ρ (x,y) * flag σ x)
    (wall : ∀ {x y : ℝ}, |x| ≤ S.R → |y| = S.Q → u (x,y) = carriedCut S ρ (x,y) * 0) :
    0 ≤ F.observed σ - F.output u ∧ F.observed σ - F.output u ≤ 1 - F.output (carriedCut S ρ) := by
  have hc := cut_continuous S ρ
  have hx (x : ℝ) : Continuous fun y : ℝ => (x,y) := continuous_const.prodMk continuous_id
  have hy (y : ℝ) : Continuous fun x : ℝ => (x,y) := continuous_id.prodMk continuous_const
  have hX (P : FiniteMeasure (Segment S.Q)) (x : ℝ) (h : |x| = S.R) :=
    traced_gap P (u := fun y => u (x,y)) (c := fun y => carriedCut S ρ (x,y))
      (hu.comp (hx x)) (hc.comp (hx x)) (flag_range σ x)
      (fun y he => ⟨cut_range S ρ x y, edge h he⟩)
  have hY (P : FiniteMeasure (Segment S.R)) (y : ℝ) (h : |y| = S.Q) :=
    traced_gap P (u := fun x => u (x,y)) (c := fun x => carriedCut S ρ (x,y))
      (hu.comp (hy y)) (hc.comp (hy y)) (show (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1 from ⟨le_rfl,zero_le_one⟩)
      (fun x he => ⟨cut_range S ρ x y, wall he h⟩)
  have hp := hX F.plus S.R (abs_of_pos S.span)
  have hn := hX F.minus (-S.R) (by rw [abs_neg,abs_of_pos S.span])
  have ht := hY F.high S.Q (abs_of_pos S.depth)
  have hd := hY F.low (-S.Q) (by rw [abs_neg,abs_of_pos S.depth])
  unfold Flux.total Flux.escape at he
  rw [observed_flags F hb]
  unfold Flux.output
  constructor <;> linarith only [hp.1,hp.2,hn.1,hn.2,ht.1,ht.2,hd.1,hd.2,he]

theorem output_gap (hs : F.steady K) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hb : branch σ) :
    0 ≤ F.observed σ - F.output (carriedShare S θ ρ σ) ∧
    F.observed σ - F.output (carriedShare S θ ρ σ) ≤ 1 - F.output (carriedCut S ρ) :=
  branch_gap (Flux.balance hs) hb (carried_test hs hθ hρ σ).cont
    (on_edge S hθ hρ hb) (on_wall S hθ hρ hb)

end Gate

end Fusion.Transport
