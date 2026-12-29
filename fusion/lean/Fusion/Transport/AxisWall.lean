module

public import Fusion.Transport.AxisFlag

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Axis

open Gate CellTest

variable {S : Cell} {K : Coefficients S} {F : Flux S} {ρ θ Θ σ x y : ℝ}

theorem output_estimate (F : Flux S) {u v : Test} (hu : Continuous u) (hv : Continuous v)
    (hb : branch σ)
    (hx : ∀ x y, |x| = S.R → |y| ≤ S.Q → |u (x,y) - flag σ x| ≤ v (x,y))
    (hy : ∀ x y, |x| ≤ S.R → |y| = S.Q → |u (x,y)| ≤ v (x,y)) :
    |F.output u - F.observed σ| ≤ F.output v := by
  have he {r b : ℝ} (P : FiniteMeasure (Segment r)) (f : ℝ → ℝ × ℝ) (hf : Continuous f)
      (hm : ∀ t, |t| ≤ r → |u (f t) - b| ≤ v (f t)) :
      |trace P (fun t => u (f t)) - load P*b| ≤ trace P (fun t => v (f t)) := by
    have hc : Continuous (fun t => u (f t) - b) := (hu.comp hf).sub continuous_const
    have hh := trace_mono P hc.abs (show Continuous (fun t => v (f t)) from hv.comp hf) hm
    rw [← trace_const]
    unfold trace
    rw [← integral_sub (trace_integrable P (show Continuous (fun t => u (f t)) from hu.comp hf))
      (integrable_const b)]
    exact abs_integral_le_integral_abs.trans hh
  have hp := he (b := flag σ S.R) F.plus (fun y => (S.R,y))
    (continuous_const.prodMk continuous_id) (fun _ => hx _ _ (abs_of_pos S.span))
  have hn := he (b := flag σ (-S.R)) F.minus (fun y => (-S.R,y))
    (continuous_const.prodMk continuous_id) (fun _ => hx _ _ (by rw [abs_neg,abs_of_pos S.span]))
  have ht := he (b := 0) F.high (fun x => (x,S.Q))
    (continuous_id.prodMk continuous_const) (fun x h => by rw [sub_zero]; exact hy x _ h (abs_of_pos S.depth))
  have hd := he (b := 0) F.low (fun x => (x,-S.Q))
    (continuous_id.prodMk continuous_const) (fun x h => by
      rw [sub_zero]
      exact hy x (-S.Q) h (by rw [abs_neg,abs_of_pos S.depth]))
  simp only [abs_le,mul_zero,sub_zero] at hp hn ht hd
  rw [observed_flags F hb, abs_le]
  unfold Flux.output
  constructor <;> linarith

theorem hybrid_face (S : Cell) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hb : branch σ)
    (hx : |x| = S.R) (hy : |y| ≤ S.Q) :
    hybrid S θ ρ σ (x,y) = flag σ x := by
  simp only [hybrid,filled,Pi.add_apply,Pi.sub_apply,filled_edge S hb hx,
    on_edge S hθ hρ hb hx hy,flag_value S hρ hb hx.le hy,cut_value,sub_self,add_zero]

theorem hybrid_wall (S : Cell) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hcut : ρ = S.a*S.Q*S.N/4)
    (hb : branch σ) (hx : |x| ≤ S.R) (hy : |y| = S.Q) :
    |hybrid S θ ρ σ (x,y)| ≤ 3 * loss S x + cap (S.R*S.Q) ρ (x*y) := by
  simp only [hybrid,filled,Pi.add_apply,Pi.sub_apply,on_wall S hθ hρ hb hx hy,
    mul_zero,flag_value S hρ hb hx hy.le]
  have hl : lowLabel ρ (x*y) ≤ 2*loss S x := by
    rcases le_total (2*ρ) |x*y| with h | h
    · rw [lowLabel_zero hρ h]
      exact mul_nonneg (by norm_num) (loss_nonneg hx)
    · rw [abs_mul,hy] at h
      have hh : |x| ≤ S.a*S.N/2 := by
        apply le_of_mul_le_mul_right _ S.depth
        linarith only [h,hcut]
      exact (lowLabel_range _ _).2.trans (loss_large hh)
  have he := label_span hx hy.le
  have hc := cutoff_charge (mul_pos S.span S.depth) hρ he
  have hm := (cap_limits hρ he).1
  have hb' := abs_le.mp (blend_bound hb hx)
  have hf := flag_range σ x
  have hu := sub_nonneg.mpr (cutoff_range (S.R*S.Q) ρ (x*y)).2
  rw [abs_le]
  constructor <;> linarith only [hc,hl,hm,hb'.1,hb'.2,loss_nonneg hx,
    cap_nonneg (S.R*S.Q) ρ (x*y),mul_nonneg hu hf.1,mul_le_of_le_one_right hu hf.2]

theorem corner_intake (S : Cell) (hρ : 0 < ρ) :
    input S (corners S ρ) ≤ 2*S.cornerMass (4*ρ) := by
  let f := fun x => lowLabel (4*ρ) (S.R*S.Q - |x*S.sourceY x|)
  have hf : Continuous f := (lowLabel_cont _).comp
    (continuous_const.sub (continuous_id.mul S.source_continuous).abs)
  have hc : Continuous (fun x => corners S ρ (x,S.sourceY x)) :=
    (corners_cont S ρ).comp (continuous_id.prodMk S.source_continuous)
  unfold input
  change _ ≤ 2 * S.incident f
  rw [← S.incident_scale]
  exact S.incident_compare hc (show Continuous (fun x => 2 * f x) from continuous_const.mul hf)
    (fun x hx => (cap_limits hρ (label_span (S.in_cell hx).1 (S.in_cell hx).2)).2)

theorem hybrid_output (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) (hρ : 0 < ρ) (hcut : ρ = S.a*S.Q*S.N/4) (hb : branch σ) :
    |F.output (hybrid S θ ρ σ) - F.observed σ| ≤
      3 * (S.incident (loss S) + 6*Θ*reserve S.R S.Q Θ/S.N) +
        (2*S.cornerMass (4*ρ) + 2016*reserve S.R S.Q Θ*(S.a/ρ)^2) := by
  have hl : Continuous ((3 : ℝ) • deficit S) := continuous_const.mul (deficit_cont S)
  have hc := corners_cont S ρ
  have hu := hybrid_cont hs hθ hρ σ
  have he := output_estimate F hu (hl.add hc) hb (fun x y hx hy => by
    rw [hybrid_face S hθ hρ hb hx hy, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (loss_nonneg hx.le)) (cap_nonneg _ _ _))
    (fun _ _ => hybrid_wall S hθ hρ hcut hb)
  rw [Flux.output_add F hl hc, Flux.output_scale] at he
  refine he.trans (add_le_add (mul_le_mul_of_nonneg_left (deficit_error hθ ht hk hv hs) (by norm_num)) ?_)
  have hf := (abs_le.mp (cap_error hθ ht hk hv hs hρ)).2
  rw [Flux.net] at hf
  linarith only [hf,corner_intake S hρ]

end Axis

end Fusion.Transport
