module

public import Fusion.Transport.LabelTests
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace LabelTest

open CellTest Polynomial Set

variable {S : Cell} {F : Flux S} {K : Coefficients S} {f g φ : ℝ → ℝ} {e : ℝ}

private theorem lift_error (S : Cell) (P : ℝ[X]) (hf : Differentiable ℝ f) (he : 0 ≤ e)
    (h : ∀ t, |t| ≤ S.R * S.Q → |deriv f t - P.eval t| ≤ e) :
    ∃ Q : ℝ[X], Q.derivative = P ∧ ∀ t, |t| ≤ S.R * S.Q →
      |f t - Q.eval t| ≤ e * (S.R * S.Q) := by
  have ha := mul_pos S.span S.depth
  obtain ⟨R, hr⟩ : ∃ R : ℝ[X], R.derivative = P := by
    clear h
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
        obtain ⟨p', rfl⟩ := hp
        obtain ⟨q', rfl⟩ := hq
        exact ⟨p' + q', map_add _ _ _⟩
    | monomial n a =>
        refine ⟨monomial (n+1) (a / ((n+1 : ℕ) : ℝ)), ?_⟩
        rw [derivative_monomial, Nat.add_sub_cancel, div_mul_cancel₀ _ (by positivity)]
  let Q : ℝ[X] := R + C (f 0 - R.eval 0)
  have hq : Q.derivative = P := by simp [Q, hr]
  have h₀ : Q.eval 0 = f 0 := by simp [Q]
  refine ⟨Q, hq, fun t ht => ?_⟩
  let d (x : ℝ) := f x - Q.eval x
  have hd (x : ℝ) : HasDerivAt d (deriv f x - P.eval x) x := by
    rw [← hq]
    exact (hf x).hasDerivAt.sub (Q.hasDerivAt x)
  have hn := (convex_Icc (-(S.R * S.Q)) (S.R * S.Q)).norm_image_sub_le_of_norm_deriv_le
    (f := d) (C := e) (fun x _ => (hd x).differentiableAt)
    (fun x hx => by rw [(hd x).deriv, Real.norm_eq_abs]; exact h x (abs_le.mpr hx))
    (show (0 : ℝ) ∈ Icc (-(S.R * S.Q)) (S.R * S.Q) from ⟨by linarith, ha.le⟩) (abs_le.mp ht)
  simpa only [d, h₀, sub_self, sub_zero, Real.norm_eq_abs] using
    hn.trans (mul_le_mul_of_nonneg_left (show ‖t - 0‖ ≤ S.R * S.Q by simpa using ht) he)

private theorem label_polynomial (S : Cell) (hφ : ContDiff ℝ 2 φ) (he : 0 < e) :
    ∃ P : ℝ[X], ∀ t, |t| ≤ S.R * S.Q →
      |φ t - P.eval t| ≤ e ∧ |deriv φ t - P.derivative.eval t| ≤ e ∧
        |deriv (deriv φ) t - P.derivative.derivative.eval t| ≤ e := by
  let A := S.R * S.Q
  have ha : 0 < A := mul_pos S.span S.depth
  obtain ⟨d,hd,hd'⟩ := exists_pos_mul_lt he (1 + A + A ^ 2)
  have hq := deriv_smooth hφ
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn (-A) A (deriv (deriv φ))
    (hq.continuous_deriv le_rfl).continuousOn d hd
  have hb (t : ℝ) (ht : |t| ≤ A) : |deriv (deriv φ) t - P.eval t| ≤ d := by
    rw [abs_sub_comm]
    exact (hP t (abs_le.mp ht)).le
  obtain ⟨Q, h₁, hQ⟩ := lift_error S P (hq.differentiable one_ne_zero) hd.le hb
  obtain ⟨R, h₂, hR⟩ := lift_error S Q (hφ.differentiable (by decide)) (mul_pos hd ha).le hQ
  refine ⟨R, fun t ht => ?_⟩
  rw [h₂, h₁]
  have hh : d * A ≤ e ∧ d * A * A ≤ e ∧ d ≤ e := by
    have := mul_pos hd ha
    have := mul_pos hd (sq_pos_of_pos ha)
    constructor
    · nlinarith
    · constructor <;> nlinarith
  exact ⟨(hR t ht).trans hh.2.1, (hQ t ht).trans hh.1, (hb t ht).trans hh.2.2⟩

private theorem tag_cont (S : Cell) (hφ : Continuous φ) :
    Continuous (fun z : Rect S => φ (z.1.val * z.2.val)) :=
  hφ.comp (continuous_fst.subtypeVal.mul continuous_snd.subtypeVal)

private theorem tagged {d : Rect S → ℝ} (hd : Integrable d (F.heat : Measure (Rect S)))
    (hφ : Continuous φ) :
    Integrable (fun z : Rect S => φ (z.1.val * z.2.val) * d z) (F.heat : Measure (Rect S)) := by
  have hc := tag_cont S hφ
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact hd.bdd_mul hc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => hB z trivial)

private theorem label_integrals (hs : F.steady K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    Integrable (slopeCost K f g) (F.heat : Measure (Rect S)) ∧
    Integrable (curvature S f g) (F.heat : Measure (Rect S)) := by
  have hi := (hs _ _ (march_smooth hf) (march_smooth hg)).1
  have ht := tagged (hs _ _ hf hg).1 continuous_id
  have hh : slopeCost K f g = K.operate (march f) (march g) -
      (fun z => id (z.1.val * z.2.val) * K.operate f g z) := by
    funext z
    rw [Pi.sub_apply, march_law K hf hg, id_eq, add_sub_cancel_left]
  rw [hh]
  have hc : Continuous (curvature S f g) :=
    (continuous_const.mul
      ((continuous_fst.subtypeVal.pow 2).add (continuous_snd.subtypeVal.pow 2))).mul
        ((hf.continuous.comp continuous_fst.subtypeVal).mul
          (hg.continuous.comp continuous_snd.subtypeVal))
  exact ⟨hi.sub ht, hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

private theorem delta_mix {p q r u v w a b c : ℝ} (ha : |p - u| ≤ e) (hb : |q - v| ≤ e)
    (hc : |r - w| ≤ e) :
    |p*a + q*b + r*c - (u*a + v*b + w*c)| ≤ e * (|a| + |b| + |c|) := by
  rw [show p*a + q*b + r*c - (u*a + v*b + w*c) =
    ((p-u)*a + (q-v)*b) + (r-w)*c by ring]
  refine (abs_add_le _ _).trans ?_
  rw [mul_add]
  apply add_le_add
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

theorem weighted_product (hs : F.steady K) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hφ : ContDiff ℝ 2 φ) :
    F.Tests (carried φ f g) (mix K φ (deriv φ) (deriv (deriv φ)) f g) := by
  have hm := (hs f g hf hg).1
  obtain ⟨hi, hj⟩ := label_integrals hs hf hg
  have h₁ := deriv_smooth hφ
  have ht := ((tagged hm hφ.continuous).add (tagged hi h₁.continuous)).add
    (tagged hj (h₁.continuous_deriv le_rfl))
  have hu := (tensor_smooth hf hg).continuous
  have hc : Continuous (carried φ f g) :=
    (hφ.continuous.comp (continuous_fst.mul continuous_snd)).mul hu
  have hv : Continuous (fun z : Rect S => f z.1 * g z.2) :=
    hu.comp (continuous_fst.subtypeVal.prodMk continuous_snd.subtypeVal)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  refine Flux.Tests.close hs hc ht B ((hm.abs.add hi.abs).add hj.abs) ?_
  intro ε hε
  obtain ⟨P, hp⟩ := label_polynomial S hφ hε
  refine ⟨_, _, polynomial hs P f g hf hg, fun z => ?_⟩
  have hz := label_span (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)
  obtain ⟨h, h', h''⟩ := hp _ hz
  constructor
  · simp only [carried, point, ← sub_mul]
    rw [abs_mul]
    exact mul_le_mul h (by simpa only [Real.norm_eq_abs] using hB z trivial)
      (abs_nonneg _) hε.le
  · exact delta_mix h h' h''

end LabelTest

end Fusion.Transport
