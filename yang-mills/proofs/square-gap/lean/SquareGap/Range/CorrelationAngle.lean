module

public import SquareGap.TwoLinks

@[expose] public section
noncomputable section
set_option autoImplicit false

open YMMassGap Results.YMPlaquetteGap

namespace Results.YMSquareBound.Range
namespace Angle

variable {S T : Fun (Fin 2)} {r e c : ℝ}

def cov (S X Y : Fun (Fin 2)) : ℝ :=
  (heatBath S).form X Y - (heatBath S).form X 1 * (heatBath S).form Y 1

def var (S X : Fun (Fin 2)) : ℝ := cov S X X

lemma shift (S X : Fun (Fin 2)) (a : ℝ) :
    (heatBath S).form (X - a • 1) (X - a • 1) = var S X + ((heatBath S).form X 1 - a) ^ 2 := by
  set B := heatBath S
  have unit : B.form 1 1 = 1 := B.form_one
  have flip : B.form 1 X = B.form X 1 := B.symm _ _
  unfold var cov
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, unit, flip]
  ring

lemma pos (S X : Fun (Fin 2)) : 0 ≤ var S X := by
  have h := (heatBath S).nonneg (X - (heatBath S).form X 1 • 1)
  rwa [shift, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at h

lemma root (S X Y : Fun (Fin 2)) : cov S X Y ^ 2 ≤ var S X * var S Y := by
  set B := heatBath S
  have unit : B.form 1 1 = 1 := B.form_one
  have flip : B.form 1 Y = B.form Y 1 := B.symm _ _
  have h := B.sq_le (X - B.form X 1 • 1) (Y - B.form Y 1 • 1)
  rw [shift, shift, sub_self, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, add_zero] at h
  have eq : B.form (X - B.form X 1 • 1) (Y - B.form Y 1 • 1) = cov S X Y := by
    unfold cov
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, unit, flip]
    ring
  rwa [eq] at h

lemma quad (S X Y : Fun (Fin 2)) (s t : ℝ) :
    var S (s • X + t • Y) = s ^ 2 * var S X + t ^ 2 * var S Y + 2 * (s * t) * cov S X Y := by
  unfold var cov
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    (heatBath S).symm Y X]
  ring

lemma exp_ratio (he : 0 ≤ e) : (1 - e) * Real.exp e ≤ (1 + e) * Real.exp (-e) := by
  let f (x : ℝ) := (1 + x) * Real.exp (-x) - (1 - x) * Real.exp x
  have deriv (x : ℝ) : HasDerivAt f (x * (Real.exp x - Real.exp (-x))) x := by
    convert (((hasDerivAt_id' x).const_add 1).mul (hasDerivAt_id' x).neg.exp).sub
      (((hasDerivAt_id' x).const_sub 1).mul (Real.hasDerivAt_exp x)) using 1
    simp only [Pi.neg_apply]
    ring
  have m : Monotone f := monotone_of_hasDerivAt_nonneg deriv fun x => by
    change 0 ≤ x * (Real.exp x - Real.exp (-x))
    rcases le_total 0 x with hx|hx
    · exact mul_nonneg hx (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos hx (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))
  have h := m he
  simp only [f, neg_zero, Real.exp_zero, add_zero, sub_zero, mul_one, sub_self] at h
  exact sub_nonneg.mp h

lemma bounds (near : ∀ w, |T w - S w - c| ≤ e) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ X, Real.exp (-e) * var S X ≤ var T X * Z ∧
      var T X * Z ≤ Real.exp e * var S X := by
  let R : Fun (Fin 2) := ⟨fun w => Real.exp (T w - S w - c), ((T.continuous.sub S.continuous).sub continuous_const).rexp⟩
  let Z := gibbsExpect S R
  have limits (w) : Real.exp (-e) ≤ R w ∧ R w ≤ Real.exp e := by
    obtain ⟨a, b⟩ := abs_le.mp (near w)
    exact ⟨Real.exp_le_exp.mpr a, Real.exp_le_exp.mpr b⟩
  have mono {F G : Fun (Fin 2)} (h : ∀ w, F w ≤ G w) : gibbsExpect S F ≤ gibbsExpect S G := by
    have d := expect_nonneg S (H := (G - F : Fun (Fin 2))) fun w => sub_nonneg.mpr (h w)
    rw [← form_one, map_sub, LinearMap.sub_apply, form_one, form_one] at d
    exact sub_nonneg.mp d
  have z : 0 < Z := by
    have h := mono (F := Real.exp (-e) • (1 : Fun (Fin 2))) (G := R) fun w => by
      change Real.exp (-e) * 1 ≤ _
      rw [mul_one]
      exact (limits w).1
    have unit : (heatBath S).form 1 (heatBath S).one = 1 := (heatBath S).form_one
    rw [← form_one, map_smul, LinearMap.smul_apply, unit, smul_eq_mul, mul_one] at h
    exact (Real.exp_pos _).trans_le h
  have sample (F : Fun (Fin 2)) : (heatBath T).form F F * Z = gibbsExpect S (F * F * R : Fun (Fin 2)) := by
    change gibbsExpect T (F * F : Fun (Fin 2)) * Z = _
    rw [expect_ratio (c := c) (S := S)]
    exact div_mul_cancel₀ _ z.ne'
  refine ⟨Z, z, fun X => ⟨?_, ?_⟩⟩
  · set F := X - (heatBath T).form X 1 • (1 : Fun (Fin 2))
    have low := mono (F := Real.exp (-e) • (F * F)) (G := F * F * R) fun w => by
      change Real.exp (-e) * (F w * F w) ≤ F w * F w * R w
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (limits w).1 (mul_self_nonneg _)
    rw [← form_one, map_smul, LinearMap.smul_apply, form_one, smul_eq_mul, ← sample] at low
    change Real.exp (-e) * (heatBath S).form F F ≤ _ at low
    unfold F at low
    rw [shift, shift, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at low
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (Real.exp_pos _).le) low
  · set F := X - (heatBath S).form X 1 • (1 : Fun (Fin 2))
    have high := mono (F := F * F * R) (G := Real.exp e • (F * F)) fun w => by
      change F w * F w * R w ≤ Real.exp e * (F w * F w)
      rw [mul_comm (Real.exp e)]
      exact mul_le_mul_of_nonneg_left (limits w).2 (mul_self_nonneg _)
    rw [← sample, ← form_one, map_smul, LinearMap.smul_apply, form_one, smul_eq_mul] at high
    change _ ≤ Real.exp e * (heatBath S).form F F at high
    unfold F at high
    rw [shift, shift, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at high
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) z.le) high

lemma pair_upper {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (h : p ^ 2 ≤ r ^ 2 * (x * y)) (s t : ℝ) :
    2 * (s * t) * p ≤ r * (s ^ 2 * x + t ^ 2 * y) := by
  let a := s ^ 2 * x
  let b := t ^ 2 * y
  have lp : 0 ≤ r * (a + b) := by unfold a b; positivity
  apply le_trans (le_abs_self _)
  apply (sq_le_sq₀ (abs_nonneg _) lp).mp
  rw [sq_abs]
  calc
    _ = 4 * (s * t) ^ 2 * p ^ 2 := by ring
    _ ≤ 4 * (s * t) ^ 2 * (r ^ 2 * (x * y)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (r * (a + b)) ^ 2 := by
      have d := sq_nonneg (r * (a - b))
      unfold a b at d ⊢
      linarith only [d]

lemma pair_lower {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (cs : p ^ 2 ≤ x * y)
    (h : ∀ s t : ℝ, 2 * (s * t) * p ≤ r * (s ^ 2 * x + t ^ 2 * y)) :
    p ^ 2 ≤ r ^ 2 * (x * y) := by
  rcases hx.eq_or_lt with h0|h0
  · simpa only [← h0, zero_mul, mul_zero] using cs
  have bound : |p| ≤ r * √(x * y) := by
    rcases (mul_nonneg hx hy).eq_or_lt with h1|h1
    · have h2 := Real.abs_le_sqrt cs
      rw [← h1, Real.sqrt_zero, mul_zero]
      rwa [← h1, Real.sqrt_zero] at h2
    have d := Real.sqrt_pos.mpr h1
    apply le_of_mul_le_mul_left _ d
    rw [← mul_assoc, mul_comm _ r, mul_assoc, Real.mul_self_sqrt h1.le]
    rcases le_total 0 p with hp|hp
    · rw [abs_of_nonneg hp]
      have k := h (√y) (√x)
      rw [Real.sq_sqrt hx, Real.sq_sqrt hy, mul_comm (√y) (√x), ← Real.sqrt_mul hx] at k
      linarith only [k]
    · rw [abs_of_nonpos hp]
      have k := h (√y) (-√x)
      rw [neg_sq, Real.sq_sqrt hx, Real.sq_sqrt hy, mul_neg, mul_comm (√y) (√x), ← Real.sqrt_mul hx] at k
      linarith only [k]
  have z := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hx hy)] at z

lemma estimate {X Y : Fun (Fin 2)} (hr : 0 ≤ r) (hr1 : r < 1) (he : 0 ≤ e)
    (near : ∀ w, |T w - S w - c| ≤ e)
    (h : cov S X Y ^ 2 ≤ r ^ 2 * (var S X * var S Y)) :
    cov T X Y ^ 2 ≤ (r + e) ^ 2 * (var T X * var T Y) := by
  by_cases small : e < 1
  · obtain ⟨Z, hz, step⟩ := bounds near
    refine pair_lower (pos _ _) (pos _ _) (root _ _ _) fun s t => ?_
    have a : (1 - r) * var S (s • X + t • Y) ≤ (1 + r) * var S (s • X + (-t) • Y) := by
      rw [quad, quad, neg_sq]
      linarith only [pair_upper (pos _ _) (pos _ _) hr h s t]
    have b : (1 - e) * (1 - r) * var T (s • X + t • Y) ≤
        (1 + e) * (1 + r) * var T (s • X + (-t) • Y) := by
      apply le_of_mul_le_mul_right _ hz
      have l := sub_nonneg.mpr hr1.le
      have q := sub_nonneg.mpr small.le
      have a1 := mul_le_mul_of_nonneg_left (step (s • X + t • Y)).2 (mul_nonneg q l)
      have a2 := mul_le_mul_of_nonneg_right (exp_ratio he) (mul_nonneg l (pos S (s • X + t • Y)))
      have a3 := mul_le_mul_of_nonneg_left a (mul_nonneg (show 0 ≤ 1 + e by positivity) (Real.exp_pos (-e)).le)
      have a4 := mul_le_mul_of_nonneg_left (step (s • X + (-t) • Y)).1
        (show 0 ≤ (1 + e) * (1 + r) by positivity)
      linarith only [a1, a2, a3, a4]
    rw [quad, quad, neg_sq] at b
    rcases le_total 0 (2 * (s * t) * cov T X Y) with h0|h0
    · linarith only [b, mul_nonneg (mul_nonneg he hr) h0]
    · exact h0.trans (mul_nonneg (add_nonneg hr he) (add_nonneg
        (mul_nonneg (sq_nonneg _) (pos _ _)) (mul_nonneg (sq_nonneg _) (pos _ _))))
  · exact (root T X Y).trans <| le_mul_of_one_le_left (mul_nonneg (pos _ _) (pos _ _))
      (one_le_pow₀ (by linarith : 1 ≤ r + e))

theorem tilt (h : Linked S r) (hr : 0 ≤ r) (hr1 : r < 1) (he : 0 ≤ e)
    (near : ∀ w, |T w - S w - c| ≤ e) : Linked T (r + e) := by
  intro f g
  have one (U X : Fun (Fin 2)) : (heatBath U).form X 1 = gibbsExpect U X := form_one U X
  have eq (U : Fun (Fin 2)) (i : Fin 2) (u : Obs) :
      var U (coord i u) = gibbsExpect U (fun w => u (w i) ^ 2) - gibbsExpect U (fun w => u (w i)) ^ 2 := by
    unfold var cov
    have k : (heatBath U).form (coord i u) (coord i u) = gibbsExpect U fun w => u (w i) ^ 2 :=
      congrArg (gibbsExpect U) (funext fun w => (pow_two _).symm)
    rw [k, pow_two, one]
    rfl
  have d := estimate (X := coord 0 f) (Y := coord 1 g) hr hr1 he near (by rw [eq, eq, cov, one, one]; exact h f g)
  rw [eq, eq, cov, one, one] at d
  exact d

end Angle

end Results.YMSquareBound.Range
