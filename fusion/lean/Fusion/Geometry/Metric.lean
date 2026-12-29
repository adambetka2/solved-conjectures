module

public import Fusion.Geometry.Chart
public import Fusion.Geometry.Probe
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real

variable {g R Q X Y : ℝ}

theorem penalty_nonneg (hg : 0 < g) : 0 ≤ penalty g R Q := by
  unfold penalty
  positivity

theorem penalty_lt_one (hg : 0 < g) : penalty g R Q < 1 := by
  unfold penalty
  exact (div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos hg])

theorem metric_loss (hg : 0 < g) (X Y : ℝ) : 1 - weight g X Y = penalty g X Y := by
  unfold weight penalty
  field_simp
  ring

theorem metric_bounds (hg : 0 < g) (hx : |X| ≤ R) (hy : |Y| ≤ Q) :
    1 - penalty g R Q ≤ weight g X Y ∧ weight g X Y ≤ 1 ∧ |variation g X Y| ≤ 2 * penalty g R Q := by
  have hc : penalty g X Y ≤ penalty g R Q := by
    have hu : X ^ 2 + Y ^ 2 ≤ R ^ 2 + Q ^ 2 :=
      add_le_add (sq_le_sq.mpr (hx.trans (le_abs_self _))) (sq_le_sq.mpr (hy.trans (le_abs_self _)))
    unfold penalty
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg g)]
  have he := metric_loss hg X Y
  have hn : 0 ≤ weight g X Y := by unfold weight; positivity
  have hw : weight g X Y ≤ 1 := by linarith [penalty_nonneg (R := X) (Q := Y) hg]
  refine ⟨by linarith, hw, ?_⟩
  have hd : 0 < g ^ 2 + X ^ 2 + Y ^ 2 := by positivity
  have ha : |X ^ 2 - Y ^ 2| ≤ X ^ 2 + Y ^ 2 :=
    abs_sub_le_iff.mpr ⟨by nlinarith [sq_nonneg Y],by nlinarith [sq_nonneg X]⟩
  unfold variation
  rw [abs_div, abs_of_pos hd, abs_mul, abs_mul, abs_neg, abs_of_nonneg hn,
    abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  calc
    _ ≤ 2 * 1 * (X ^ 2 + Y ^ 2) / (g ^ 2 + X ^ 2 + Y ^ 2) := by gcongr
    _ = 2 * penalty g X Y := by unfold penalty; ring
    _ ≤ _ := by gcongr

theorem variation_upper (hg : 0 < g) (hx : |X| ≤ R) (hy : |Y| ≤ Q) :
    |variation g X Y| ≤ peakVariation g R Q := by
  let z := max R Q
  let u := max (X ^ 2) (Y ^ 2)
  have hu : 0 ≤ u := (sq_nonneg X).trans (le_max_left _ _)
  have hu' : u ≤ X ^ 2 + Y ^ 2 := max_le (by nlinarith [sq_nonneg Y]) (by nlinarith [sq_nonneg X])
  have hzu : u ≤ z ^ 2 := max_le
    (sq_le_sq.mpr ((hx.trans (le_max_left _ _)).trans (le_abs_self z)))
    (sq_le_sq.mpr ((hy.trans (le_max_right _ _)).trans (le_abs_self z)))
  have ha : |X ^ 2 - Y ^ 2| ≤ u := abs_sub_le_iff.mpr
    ⟨le_max_of_le_left (by nlinarith [sq_nonneg Y]),le_max_of_le_right (by nlinarith [sq_nonneg X])⟩
  have hd : 0 < g ^ 2 + X ^ 2 + Y ^ 2 := by positivity
  have hformula : |variation g X Y| =
      2 * g ^ 2 * |X ^ 2 - Y ^ 2| / (g ^ 2 + X ^ 2 + Y ^ 2) ^ 2 := by
    unfold variation weight
    rw [abs_div, abs_of_pos hd, abs_mul, abs_mul, abs_neg, abs_of_pos (show 0 < g^2 / _ by positivity),
      abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    field_simp
  rw [hformula]
  calc
    _ ≤ 2 * g ^ 2 * u / (g ^ 2 + u) ^ 2 := by
      have hd' : g ^ 2 + u ≤ g ^ 2 + X ^ 2 + Y ^ 2 := by linarith
      gcongr
    _ ≤ peakVariation g R Q := by
      change _ ≤ 2 * g ^ 2 * (min g z) ^ 2 / (g ^ 2 + (min g z) ^ 2) ^ 2
      rcases le_total g z with hgz | hzg
      · rw [min_eq_left hgz]
        field_simp
        nlinarith [sq_nonneg (g ^ 2 - u)]
      · rw [min_eq_right hzg]
        have hz : 0 ≤ z := (abs_nonneg X).trans (hx.trans (le_max_left _ _))
        have hz' : z ^ 2 ≤ g ^ 2 := by nlinarith
        have hprod := mul_le_mul (hzu.trans hz') hz' (sq_nonneg z) (sq_nonneg g)
        field_simp
        nlinarith only [mul_nonneg (sub_nonneg.mpr hzu) (sub_nonneg.mpr hprod)]

theorem metric_extrema : MetricTarget := by
  intro g R Q hg hR hQ
  let z := min g (max R Q)
  have hz : 0 ≤ z := le_min hg.le (le_max_of_le_left hR)
  have hpeak : ∃ X Y, |X| ≤ R ∧ |Y| ≤ Q ∧ peakVariation g R Q = |variation g X Y| := by
    have hh : z ≤ max R Q := min_le_right _ _
    have hv : peakVariation g R Q = 2 * g ^ 2 * z ^ 2 / (g ^ 2 + z ^ 2) ^ 2 := rfl
    rcases le_total R Q with h | h
    · rw [max_eq_right h] at hh
      refine ⟨0,z, by simpa using hR,(abs_of_nonneg hz).le.trans hh,?_⟩
      rw [hv, variation,weight]
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero,zero_sub, neg_mul, mul_neg,
        neg_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * (g^2 / (g^2 + z^2)) * z^2 / (g^2 + z^2))]
      field_simp
    · rw [max_eq_left h] at hh
      refine ⟨z,0,(abs_of_nonneg hz).le.trans hh,by simpa using hQ,?_⟩
      rw [hv,variation,weight]
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,sub_zero,neg_mul,neg_div,abs_neg]
      rw [abs_of_nonneg (by positivity)]
      field_simp
  refine ⟨⟨penalty_nonneg hg,penalty_lt_one hg⟩,
    ⟨⟨R,Q,(abs_of_nonneg hR).le,(abs_of_nonneg hQ).le,(metric_loss hg R Q).symm⟩,?_⟩,
    ⟨hpeak,?_⟩,?_,?_⟩
  · rintro d ⟨X,Y,hx,hy,rfl⟩
    exact sub_le_comm.mp (metric_bounds hg hx hy).1
  · rintro d ⟨X,Y,hx,hy,rfl⟩
    exact variation_upper hg hx hy
  · change 2 * g ^ 2 * z ^ 2 / (g ^ 2 + z ^ 2) ^ 2 ≤ 1 / 2
    field_simp
    nlinarith [sq_nonneg (g ^ 2 - z ^ 2)]
  · obtain ⟨X,Y,hx,hy,he⟩ := hpeak
    exact he.le.trans (metric_bounds hg hx hy).2.2

theorem chart_derivative (hg : 0 < g) (X Y : ℝ) :
    HasDerivAt (fun t => weight g (X+t*X) (Y-t*Y)) (variation g X Y) 0 := by
  have hx : HasDerivAt (fun t => X + t * X) X 0 := by
    simpa using HasDerivAt.const_add X (HasDerivAt.mul_const (hasDerivAt_id (0:ℝ)) X)
  have hy : HasDerivAt (fun t => Y - t * Y) (-Y) 0 := by
    simpa using HasDerivAt.const_sub Y (HasDerivAt.mul_const (hasDerivAt_id (0:ℝ)) Y)
  have hdxy := ((hx.pow 2).const_add (g ^ 2)).add (hy.pow 2)
  have hd : 0 < g ^ 2 + X ^ 2 + Y ^ 2 := by positivity
  have h := (hasDerivAt_const (0:ℝ) (g ^ 2)).div hdxy (by simpa using hd.ne')
  convert h using 1
  · rfl
  unfold variation weight
  simp only [Pi.add_apply, Pi.pow_apply, zero_mul, add_zero, sub_zero, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  field_simp
  ring

theorem magnetic_chart : ChartTarget := by
  constructor
  · intro m A Z u x y ℓ hℓ X Y g U V
    have hg : 0 < g := by unfold g layer; positivity
    have hX : U + m * V = X := (section_response m A Z u x y ℓ 0 0 1).1
    have hY : V - m * U = -Y := by
      unfold V U Y normalField tangentField stable axial shear
      field_simp
      ring
    refine ⟨hX,hY,?_,?_⟩
    · have hnorm : g ^ 2 = ℓ ^ 2 * (1 + m ^ 2) :=
        (section_response m A Z u x y ℓ 0 0 1).2.2.2.1
      have hsum : g ^ 2 + X ^ 2 + Y ^ 2 = (1 + m ^ 2) * (ℓ ^ 2 + U ^ 2 + V ^ 2) := by
        rw [hnorm, ← hX, show Y = -(V - m * U) by linarith]
        ring
      rw [weight, hsum, hnorm]
      field_simp
    · have hx (t : ℝ) : coordinate m A Z u (x+t*U) (y+t*V) = X + t * X := by
        calc
          _ = X + t * (U + m * V) := by unfold X coordinate; ring
          _ = _ := by rw [hX]
      have hy (t : ℝ) : stable m A Z u (x+t*U) (y+t*V) = Y - t * Y := by
        calc
          _ = Y + t * (V - m * U) := by unfold Y stable; ring
          _ = _ := by rw [hY]; ring
      simp_rw [hx,hy]
      exact chart_derivative hg X Y
  · intro S m A Z u x b w hs hx d
    constructor
    · rw [show coordinate m A Z u x S.L = d + x by unfold coordinate d residual; ring, add_assoc]
      exact (abs_add_le _ _).trans (add_le_add le_rfl hx)
    · rw [show stable m A Z u x S.L =
        ((1 - m ^ 2) * S.L + m * d) - (1 + m ^ 2) * Z - m * x by
          unfold stable d residual
          ring]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_)) ?_)
      · rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + m ^ 2)]
        exact mul_le_mul_of_nonneg_left hs.2.2 (by positivity)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

end Fusion.Geometry
