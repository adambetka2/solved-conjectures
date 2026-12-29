module

public import Fusion.Geometry.ShiftCharge
public import Fusion.Geometry.ExitConcentration

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Beam

open Set Real Transport Island

open MeasureTheory CellTest Probe

variable {B : FlightBox} {c : Cell} {F G : Flux c}
    {k θ β e ω ω' x y u v p b t h δ C q s m : ℝ}

def centered (f : ℝ → ℝ) (m : ℝ) : Test := fun z => f (z.1*z.2)-f m

theorem centered_continuous {f : ℝ → ℝ} (hf : Continuous f) (m : ℝ) :
    Continuous (centered f m) :=
  (hf.comp (continuous_fst.mul continuous_snd)).sub continuous_const

theorem centered_mean (ht : F.turns k θ e β ω B.Ω) {f : ℝ → ℝ} (hf : Continuous f) (m : ℝ) :
    F.score (Marks.restrict c (centered_continuous hf m)) = F.output (carried f)-f m := by
  have he : centered f m = carried f + (fun _ => -f m) := by
    funext z
    exact sub_eq_add_neg _ _
  rw [F.score_restrict,he,F.output_add (show Continuous (carried f) from hf.comp (continuous_fst.mul continuous_snd))
    continuous_const,Flux.moving_const ht.2.2.2,sub_eq_add_neg]

theorem centered_power {f : ℝ → ℝ} (hf : Continuous f) (m : ℝ) (F : Flux c) :
    F.score (power (Marks.restrict c (centered_continuous hf m))) =
      F.output (fun z => (centered f m z)^2) := rfl

theorem gauge_square (hd : 0 < δ) (hw : 0 < s) (x : ℝ) :
    x^2 ≤ 2*s^2/δ^2 *exp (δ/s* |x|) := by
  have hi : (δ/s* |x|)^2/2 ≤ exp (δ/s* |x|) := by
    simpa using pow_div_factorial_le_exp _ (by positivity : 0 ≤ δ/s* |x|) 2
  rw [mul_pow,sq_abs,div_pow] at hi
  field_simp at hi ⊢
  linarith only [hi]

theorem centered_square (ht : F.turns k θ e β ω B.Ω)
    (hd : 0 < δ) (hw : 0 < s)
    (hm : F.output (gauge (δ/s) m (carried id)) ≤ C)
    (L : NNReal) (f : ℝ → ℝ) (hf : LipschitzWith L f) (u : ℝ) :
    F.score (power (Marks.restrict c (centered_continuous hf.continuous u))) ≤
      (L:ℝ)^2*(4*C/δ^2*s^2+2*(m-u)^2) := by
  let g := gauge (δ/s) m (carried id)
  have hg : Continuous g := gauge_continuous (continuous_fst.mul continuous_snd) _ _
  have hv := (centered_continuous hf.continuous u).pow 2
  let a := (L:ℝ)^2*(4*s^2/δ^2)
  let b := (L:ℝ)^2*(2*(m-u)^2)
  rw [centered_power hf.continuous]
  refine (F.output_compare hv ((hg.const_smul a).add (continuous_const (y := b))) ?_).trans ?_
  · intro x y _ _
    have hi := hf.dist_le_mul (x*y) u
    rw [Real.dist_eq,Real.dist_eq] at hi
    have hu := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs,mul_pow,sq_abs] at hu
    change (f (x*y)-f u)^2 ≤ a*exp (δ/s* |x*y-m|)+b
    unfold a b
    have hi' := mul_le_mul_of_nonneg_left (gauge_square hd hw (x*y-m)) (sq_nonneg (L:ℝ))
    simp only [div_eq_mul_inv] at hi' ⊢
    linarith only [hu,hi',
      mul_nonneg (sq_nonneg (L:ℝ)) (sq_nonneg (x*y-m-(m-u)))]
  rw [F.output_add (hg.const_smul _) continuous_const,F.output_scale,Flux.moving_const ht.2.2.2]
  refine (add_le_add (mul_le_mul_of_nonneg_left hm (show 0 ≤ a by unfold a; positivity)) le_rfl).trans_eq ?_
  unfold a b
  ring

def spanFee (B : FlightBox) (δ A : ℝ) : ℝ :=
  8*A/δ^2+2*(B.R^2+B.Q^2)^2

theorem spanFee_pos (B : FlightBox) {A : ℝ} (hd : 0 < δ) (ha : 0 < A) :
    0 < spanFee B δ A := by
  unfold spanFee
  positivity

theorem focus_distance (hc : B.contains c k θ) (he : |e| = 1) (hb : 0 < β) (ω ω' : ℝ) :
    |focus c k e β ω'-focus c k e β ω| ≤ (B.R^2+B.Q^2)*(|ω-ω'|/β) := by
  obtain ⟨hl,hr⟩ := hc.2.2.2.1.2.2.2 c.d (at_middle c)
  have hi := receiver_ceiling he hl hr
  rw [Cell.diameterSq,hc.1,hc.2.1] at hi
  unfold focus
  rw [add_sub_add_left_eq_sub,← sub_div,← sub_mul,← mul_sub,abs_div,abs_mul,abs_mul,he,
    one_mul,abs_sub_comm,abs_of_pos hb,mul_comm (B.R^2+B.Q^2),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (abs_nonneg _)) hb.le

theorem square_allowance {L A S d z : ℝ} (hd : 0 < δ) (ha : 0 < A)
    (hs : 0 < s) (ht : 0 ≤ d) (hh : |z| ≤ S*d) :
    L^2*(4*A/δ^2*s^2+2*(m-m)^2)+L^2*(4*A/δ^2*s^2+2*z^2) ≤
      (8*A/δ^2+2*S^2)*(L*(s+d))^2 := by
  have hp := sq_le_sq.mpr (hh.trans (le_abs_self _))
  rw [mul_pow S] at hp
  have hi := hp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht (le_add_of_nonneg_left hs.le) 2) (sq_nonneg _))
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le (le_add_of_nonneg_right ht) 2)
    (by positivity : 0 ≤ 8*A/δ^2)
  have hj : (4*A/δ^2*s^2+2*(m-m)^2)+(4*A/δ^2*s^2+2*z^2) ≤
      (8*A/δ^2+2*S^2)*(s+d)^2 := by
    simp only [div_eq_mul_inv] at hu ⊢
    linarith only [hu,hi]
  rw [← mul_add,mul_pow, mul_left_comm (8*A/δ^2+2*S^2)]
  exact mul_le_mul_of_nonneg_left hj (sq_nonneg _)

end Fusion.Geometry.Beam
