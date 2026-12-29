module

public import Fusion.Transport.BandBudget

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry Gate

variable {S : Cell} {F : Flux S} {k θ Θ ρ σ δ : ℝ} {f : ℝ → ℝ}

theorem face_congr {r : ℝ} (P : FiniteMeasure (Segment r)) {f g : ℝ → ℝ}
    (h : ∀ t, |t| ≤ r → f t = g t) : trace P f = trace P g :=
  integral_congr_ae (Filter.Eventually.of_forall fun t => h t (abs_le.mpr t.property))

theorem face_output (F : Flux S) (ha : admissible S k θ) (hρ : 0 < ρ)
    (hb : σ = 1 ∨ σ = -1) (f : ℝ → ℝ) :
    F.output (marked (test S.R S.Q ρ σ k θ) f) =
      trace (oriented F.plus F.minus σ)
        (fun y => carriedCut S ρ (σ*S.R,y) * f (σ*S.R*y)) := by
  let u := test S.R S.Q ρ σ k θ
  have he (P : FiniteMeasure (Segment S.Q)) (x : ℝ) (hx : |x| = S.R) :
      trace P (fun y => marked u f (x,y)) =
        trace P (fun y => carriedCut S ρ (x,y) * flag σ x * f (x*y)) :=
    face_congr P fun y hy => by rw [marked,show u (x,y) = _ from test_edge ha hρ (branch_sign hb) hx hy]
  have hw (P : FiniteMeasure (Segment S.R)) (y : ℝ) (hy : |y| = S.Q) :
      trace P (fun x => marked u f (x,y)) = 0 := by
    refine (face_congr P (g := fun _ => 0) ?_).trans (by rw [trace_const,mul_zero])
    intro x hx
    rw [marked,show u (x,y) = _ from test_wall ha hρ (branch_sign hb) hx hy,mul_zero,zero_mul]
  change F.output (marked u f) = _
  rw [Flux.output,he F.plus S.R (abs_of_pos S.span),he F.minus (-S.R)
    (by rw [abs_neg,abs_of_pos S.span]),hw F.high S.Q (abs_of_pos S.depth),
    hw F.low (-S.Q) (by rw [abs_neg,abs_of_pos S.depth]),add_zero,add_zero]
  have hp := S.span
  have hn := not_lt.mpr hp.le
  rcases hb with rfl | rfl <;> norm_num [oriented,flag,hp,hn,trace_const]

theorem face_gap (ha : admissible S k θ) (hs : F.curvedSteady k θ) (hρ : 0 < ρ)
    (hb : σ = 1 ∨ σ = -1) (hf : Continuous f) (hv : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    let d := trace (oriented F.plus F.minus σ) (fun y => f (σ*S.R*y)) -
      F.output (marked (test S.R S.Q ρ σ k θ) f)
    0 ≤ d ∧ d ≤ 1-F.output (carriedCut S ρ) := by
  have he := branch_gap (F.curved_total hs) (branch_sign hb)
    (test_smooth S.span S.depth hρ σ k θ).continuous (test_edge ha hρ (branch_sign hb))
      (test_wall ha hρ (branch_sign hb))
  have hg := face_output F ha hρ hb (fun _ => 1)
  have heq : marked (test S.R S.Q ρ σ k θ) (fun _ => 1) = test S.R S.Q ρ σ k θ :=
    funext fun _ => mul_one _
  rw [heq] at hg
  simp only [mul_one] at hg
  rw [hg] at he
  have hz : σ ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  simp only [Flux.observed,hz,ite_false] at he
  let P := oriented F.plus F.minus σ
  let g (y : ℝ) := f (σ*S.R*y)
  let c (y : ℝ) := carriedCut S ρ (σ*S.R,y)
  have hc : Continuous c := (cut_continuous S ρ).comp (continuous_const.prodMk continuous_id)
  have hm : Continuous g := hf.comp (continuous_const.mul continuous_id)
  have hl := trace_mono P (hc.mul hm) hm fun y _ =>
    mul_le_of_le_one_left (hv _).1 (cut_range S ρ (σ*S.R) y).2
  have hu := trace_mono P (hm.add hc) ((hc.mul hm).add (continuous_const (y := 1))) fun y _ =>
    show g y+c y ≤ c y*g y+1 by
      have hh : c y ≤ 1 := (cut_range S ρ (σ*S.R) y).2
      have ht : g y ≤ 1 := (hv _).2
      linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr ht)]
  change trace P (fun y => g y+c y) ≤ trace P (fun y => c y*g y+1) at hu
  rw [trace_add P hm hc,trace_add P (f := fun y => c y*g y) (hc.mul hm) (continuous_const (y := 1)),trace_const,mul_one] at hu
  dsimp only
  rw [face_output F ha hρ hb]
  refine ⟨sub_nonneg.mpr hl,le_trans ?_ he.2⟩
  change trace P g - trace P (fun y => c y * g y) ≤ load P - trace P c
  linarith only [hu]

theorem mark_estimate (ha : admissible S k θ) (ht : θ ≤ Θ) (hs : F.curvedSteady k θ)
    (hρ : 0 < ρ) (hb : σ = 1 ∨ σ = -1) (hδ : 0 < δ)
    (hf : ContDiff ℝ 2 f) (hv : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    (hd : ∀ t, |deriv f t| ≤ 4*(1/(S.R*δ)) ∧ |deriv (deriv f) t| ≤ 38*(1/(S.R*δ))^2) :
    |trace (oriented F.plus F.minus σ) (fun y => f (σ*S.R*y)) - predicted S k θ σ f| ≤
      S.curvedLabels k ρ + S.curvedCorners k ρ + stripCharge S.R S.Q Θ ρ*(1+S.Q/δ)^2*S.a^2 := by
  have h₁ := mark_budget ha ht hs hρ hb hδ hf fun t => ⟨by
    rw [abs_of_nonneg (hv t).1]
    exact (hv t).2,hd t⟩
  have h₂ := error_bound ha ht hs hρ (cap_smooth S.R S.Q ρ) (fun _ _ h => h)
    (fun _ _ hx hy _ => ⟨parallel_cap _ _ _ _ _ _ _,
      (peak_bound S.span S.depth hρ ha.1.le ha.2.1 ha.2.2.1 ht hx hy).1⟩)
  rw [cap_eq S] at h₂
  have hp := face_gap ha hs hρ hb hf.continuous hv
  have hq := marked_gap ha hρ (branch_sign hb) hf.continuous hv
  have hi := sample_charge S hρ (S.bent_continuous k) ha.2.2.2
  change 1 - bentInput S k (fun x y => carriedCut S ρ (x,y)) ≤
    S.curvedLabels k ρ + S.curvedCorners k ρ at hi
  have hj := (abs_nonneg _).trans h₂
  have hh := le_mul_of_one_le_right hj (span_scale S.depth hδ).1
  dsimp only at h₁
  rw [abs_le] at h₁ h₂ ⊢
  unfold stripCharge
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,hp.1,hp.2,hq.1,hq.2,hi,hj,hh]

end Island

end Fusion.Transport
