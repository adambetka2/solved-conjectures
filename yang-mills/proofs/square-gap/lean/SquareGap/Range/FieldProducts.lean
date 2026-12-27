module

public import SquareGap.Range.TangentBounds
public import SquareGap.FieldClasses

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.NonabelianRigidity
open Results.YMLiteral4DSU2

namespace Results.YMSquareBound.Range

def highSlope (s : ℝ) : ℝ := -(20 * (s ^ 2 + 60 * s + 1440)) / (3 * (s ^ 2 + 80 * s + 960) ^ 2)

lemma highMean_diff {s : ℝ} (h : 0 ≤ s) : HasDerivAt highMean (highSlope s) s := by
  have d := hasDerivAt_id' s
  have p := ((d.pow 2).add (d.const_mul 240)).add_const 5760
  have q := (((d.pow 2).add (d.const_mul 80)).add_const 960).const_mul 24
  refine (p.div q (by dsimp; positivity)).congr_deriv ?_
  unfold highSlope
  dsimp
  field_simp
  ring

lemma highSlope_neg {s : ℝ} (h : 0 ≤ s) : highSlope s < 0 := by
  unfold highSlope
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

lemma highMean_anti : AntitoneOn highMean (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := highSlope) (convex_Ici _)
    (fun s hs => (highMean_diff hs).continuousAt.continuousWithinAt)
    (fun s hs => (highMean_diff (interior_subset hs)).hasDerivWithinAt)
    fun s hs => (highSlope_neg (interior_subset hs)).le

lemma lowMean_anti : AntitoneOn lowMean (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold lowMean
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hxy)
    (show 0 ≤ x * y + 30 * (x + y) + 2400 by positivity)]

lemma highSlope_price {s : ℝ} (h : 0 ≤ s) : 0 ≤ highMean s + 2 * s * highSlope s := by
  have e : highMean s + 2 * s * highSlope s =
      (s ^ 4 + 6720 * s ^ 2 + 230400 * s + 5529600) / (24 * (s ^ 2 + 80 * s + 960) ^ 2) := by
    unfold highMean highSlope
    field_simp
    ring
  rw [e]
  positivity

lemma scaled_mean (y : ℝ) : MonotoneOn (fun x => x * highMean (x ^ 2 + y ^ 2)) (Ici 0) := by
  have D (x : ℝ) : HasDerivAt (fun z => z * highMean (z ^ 2 + y ^ 2))
      (highMean (x ^ 2 + y ^ 2) + 2 * x ^ 2 * highSlope (x ^ 2 + y ^ 2)) x := by
    have d := hasDerivAt_id' x
    have a := (highMean_diff (show 0 ≤ x ^ 2 + y ^ 2 by positivity)).comp x ((d.pow 2).add_const (y ^ 2))
    exact (d.mul a).congr_deriv (by dsimp; ring)
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x _ => (D x).continuousAt.continuousWithinAt)
    (fun x _ => (D x).differentiableAt.differentiableWithinAt) fun x _ => ?_
  rw [(D x).deriv]
  have h : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  linarith only [highSlope_price h, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) (highSlope_neg h).le]

lemma drop_high {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    drop b r ≤ b * r * highMean (r ^ 2 + b ^ 2) := by
  rcases (show 0 ≤ r ^ 2 + b ^ 2 by positivity).eq_or_lt with hz | hp
  · have : r = 0 := by nlinarith
    rw [this, drop]; simp
  have m := (mean_bounds (Real.sqrt_nonneg (r ^ 2 + b ^ 2))).2
  rw [Real.sq_sqrt hp.le] at m
  have k := Real.sqrt_pos.mpr hp
  have q : su2Mean √(r ^ 2 + b ^ 2) / √(r ^ 2 + b ^ 2) ≤ highMean (r ^ 2 + b ^ 2) :=
    (div_le_iff₀ k).mpr (by rw [mul_comm]; exact m)
  calc drop b r = b * r * (su2Mean √(r ^ 2 + b ^ 2) / √(r ^ 2 + b ^ 2)) := by
        unfold drop psiSU2'
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left q (mul_nonneg hb hr)

lemma drop_max {b r B R : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hbB : b ≤ B) (hrR : r ≤ R) :
    drop b r ≤ B * R * highMean (R ^ 2 + B ^ 2) := by
  have m := scaled_mean b hr (hr.trans hrR) hrR
  have n := scaled_mean R hb (hb.trans hbB) hbB
  simp only [add_comm (b ^ 2) (R ^ 2), add_comm (B ^ 2) (R ^ 2)] at n
  linarith only [drop_high hb hr, mul_le_mul_of_nonneg_left m hb, mul_le_mul_of_nonneg_left n (hr.trans hrR)]

lemma drop_linear {b r R : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hrR : r ≤ R) :
    drop b r ≤ b * (R * highMean (R ^ 2)) := by
  have m := scaled_mean 0 hr (hr.trans hrR) hrR
  simp only [sq, zero_mul, add_zero] at m
  have a : r * highMean (r ^ 2) ≤ R * highMean (R ^ 2) := by simpa [sq] using m
  have k := highMean_anti (show r ^ 2 ∈ Ici (0 : ℝ) from sq_nonneg r)
    (show r ^ 2 + b ^ 2 ∈ Ici (0 : ℝ) from by change (0 : ℝ) ≤ _; positivity) (le_add_of_nonneg_right (sq_nonneg b))
  exact (drop_high hb hr).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left k hr).trans a) hb)

lemma curve_decay {x : ℝ} (h : 0 ≤ x) : 0 ≤ (16 + x) * curveSlope x + 2 * upperCurve x := by
  have e : (16 + x) * curveSlope x + 2 * upperCurve x =
      x * (x ^ 5 + 160 * x ^ 4 + 4160 * x ^ 3 + 291840 * x ^ 2 + 11059200 * x + 132710400) /
        (1152 * (x ^ 2 + 80 * x + 960) ^ 3) := by
    unfold curveSlope upperCurve
    field_simp
    ring
  rw [e]
  positivity

lemma scaled_curve : MonotoneOn (fun s => (16 + s) ^ 2 * upperCurve s) (Ici 0) := by
  have d (x : ℝ) (h : 0 ≤ x) : HasDerivAt (fun s => (16 + s) ^ 2 * upperCurve s)
      ((16 + x) * ((16 + x) * curveSlope x + 2 * upperCurve x)) x := by
    have e := ((((hasDerivAt_id' x).const_add 16).pow 2).mul (upperCurve_diff h))
    exact e.congr_deriv (by dsimp; ring)
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
  have h : 0 ≤ x := interior_subset hx
  rw [(d x h).deriv]
  exact mul_nonneg (by positivity) (curve_decay h)

lemma scale_comparison {x y a b : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 0 ≤ a)
    (he : a * (16 + y) ≤ b * (16 + x)) :
    upperCurve x * a ^ 2 ≤ upperCurve y * b ^ 2 := by
  have h := scaled_curve hx (hx.trans hxy) hxy
  have hy := hx.trans hxy
  have k := pow_le_pow_left₀ (mul_nonneg ha (show 0 ≤ 16 + y by positivity)) he 2
  have t := mul_le_mul_of_nonneg_right h (sq_nonneg a)
  have s := mul_le_mul_of_nonneg_right k (upperCurve_pos hy).le
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (16 + x) ^ 2 by positivity)
  linarith only [s, t]

lemma scale_mean_curve {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 4) (hz : 0 ≤ z) :
    upperCurve (x ^ 2 + z) * x ^ 2 ≤ upperCurve (y ^ 2 + z) * y ^ 2 := by
  apply scale_comparison (by positivity) (by gcongr) hx
  have t : x * y ≤ 16 := by nlinarith [mul_le_mul (hxy.trans hy) hy (hx.trans hxy) (by norm_num : (0 : ℝ) ≤ 4)]
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 16 + z - x * y by linarith)]

lemma scale_shift_curve {x y B : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 4) :
    upperCurve (max (x - B) 0 ^ 2) * x ^ 2 ≤ upperCurve (max (y - B) 0 ^ 2) * y ^ 2 := by
  apply scale_comparison (sq_nonneg _) (by gcongr) hx
  have gen {a : ℝ} (ha : a ≤ y) (h0 : 0 ≤ a) :
      a * (16 + (y - B) ^ 2) ≤ y * (16 + (a - B) ^ 2) := by
    have ay : a * y ≤ 16 := by nlinarith [mul_le_mul (ha.trans hy) hy (h0.trans ha) (by norm_num : (0 : ℝ) ≤ 4)]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 16 + B ^ 2 - a * y by nlinarith)]
  rcases le_total y B with e|e
  · rw [max_eq_right (sub_nonpos.mpr e), max_eq_right (sub_nonpos.mpr (hxy.trans e))]
    gcongr
  rw [max_eq_left (sub_nonneg.mpr e)]
  rcases le_total B x with e'|e'
  · rw [max_eq_left (sub_nonneg.mpr e')]
    exact gen hxy hx
  · rw [max_eq_right (sub_nonpos.mpr e')]
    exact (mul_le_mul_of_nonneg_right e' (by positivity : 0 ≤ 16 + (y - B) ^ 2)).trans (by
      simpa only [sub_self] using gen e (hx.trans e'))

lemma scaled_product {b B r R : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hB : B ≤ 4)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hR : R ≤ 4) :
    upperCurve (r ^ 2 + b ^ 2) * (b * r) ^ 2 ≤ upperCurve (R ^ 2 + B ^ 2) * (B * R) ^ 2 := by
  have m := scale_mean_curve hr hrR hR (sq_nonneg b)
  have n := scale_mean_curve hb hbB hB (sq_nonneg R)
  rw [add_comm (b ^ 2), add_comm (B ^ 2)] at n
  linarith only [mul_le_mul_of_nonneg_right m (sq_nonneg b), mul_le_mul_of_nonneg_right n (sq_nonneg R)]

def peakCurve (B R : ℝ) : ℝ := averageCurve (R ^ 2 + B ^ 2) (max (R - B) 0 ^ 2)

def sideCurve (B R : ℝ) : ℝ := averageCurve (R ^ 2) (max (R - B) 0 ^ 2)

lemma shifted_product {b B r R : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hB : B ≤ 4)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hR : R ≤ 4) :
    upperCurve ((r - b) ^ 2) * r ^ 2 ≤ upperCurve (max (R - B) 0 ^ 2) * R ^ 2 := by
  have H : (r - b) ^ 2 ≤ 64 := by
    have := hbB.trans hB
    have := hrR.trans hR
    nlinarith [mul_nonneg (show 0 ≤ 8 - (r - b) by linarith) (show 0 ≤ 8 + (r - b) by linarith)]
  have L : max (r - B) 0 ^ 2 ≤ (r - b) ^ 2 := by
    rcases le_total r B with h|h
    · simpa only [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (r - b)
    · rw [max_eq_left (sub_nonneg.mpr h)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) 2
  have c := upperCurve_anti ⟨sq_nonneg _, L.trans H⟩ ⟨sq_nonneg _, H⟩ L
  exact (mul_le_mul_of_nonneg_right c (sq_nonneg r)).trans (scale_shift_curve hr hrR hR)

lemma peak_product {b B r R : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hB : B ≤ 4)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hR : R ≤ 4) :
    averageCurve (r ^ 2 + b ^ 2) ((r - b) ^ 2) * (b * r) ^ 2 ≤ peakCurve B R * (B * R) ^ 2 := by
  have h := shifted_product hb hbB hB hr hrR hR
  have k := mul_le_mul h (pow_le_pow_left₀ hb hbB 2) (sq_nonneg _) (mul_nonneg (upperCurve_pos (sq_nonneg _)).le (sq_nonneg _))
  unfold peakCurve averageCurve
  linarith only [k, scaled_product hb hbB hB hr hrR hR]

lemma side_product {b B r R : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hB : B ≤ 4)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hR : R ≤ 4) :
    averageCurve (r ^ 2 + b ^ 2) ((r - b) ^ 2) * r ^ 2 ≤ sideCurve B R * R ^ 2 := by
  have h := shifted_product hb hbB hB hr hrR hR
  have h1 : r ^ 2 + b ^ 2 ≤ 64 := by
    linarith only [pow_le_pow_left₀ hr (hrR.trans hR) 2, pow_le_pow_left₀ hb (hbB.trans hB) 2]
  have k := upperCurve_anti (show r ^ 2 ∈ Icc (0 : ℝ) 64 from ⟨sq_nonneg _, by linarith [sq_nonneg b]⟩)
    (show r ^ 2 + b ^ 2 ∈ Icc (0 : ℝ) 64 from ⟨by positivity, h1⟩) (le_add_of_nonneg_right (sq_nonneg b))
  have a := scale_mean_curve hr hrR hR le_rfl
  simp only [add_zero] at a
  unfold sideCurve averageCurve
  linarith only [h, a, mul_le_mul_of_nonneg_right k (sq_nonneg r)]

end Results.YMSquareBound.Range
