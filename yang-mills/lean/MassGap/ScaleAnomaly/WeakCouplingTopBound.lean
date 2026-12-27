module

public import MassGap.ScaleAnomaly.BareWilsonUV
public import MassGap.ScaleAnomaly.PlaquetteChessboard
public import MassGap.ScaleAnomaly.CurvedHodgeDualThomson
public import Gromov.Quantum.GTG

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators RealInnerProductSpace Topology
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ClayTrack YMMassGap.Compensation
open YMMassGap.RotationShear YMMassGap.Torus YMMassGap.MultiscalePolymer
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.SmallFieldBlock
open YMMassGap.QuantumRigidity.SU2VMFPoincare
open YMMassGap.NonabelianRigidity
open YMMassGap.FrontierVerified
open Results.YMSmallFieldPeierlsUVGap

namespace YMMassGap.ScaleAnomaly

section RedBlackDecimationAndLocalPeierls

def su2DefI1 (κ : ℝ) : ℝ :=
  Real.exp (-κ) * ((2 / Real.pi) * su2Z1 κ)

lemma su2DefI1_eq_integral (κ : ℝ) :
    su2DefI1 κ = ∫ g : SU2, Real.exp (-κ * (1 - SU2.normTrace g)) ∂su2Haar := by
  unfold su2DefI1
  rw [← (su2VMNorm_and_mean_eq_weyl κ).1]
  unfold su2VMNorm singleLinkNorm su2VonMisesKernel
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only; rw [← Real.exp_add]; congr 1; ring

lemma su2DefI1_pos (κ : ℝ) : 0 < su2DefI1 κ := by
  unfold su2DefI1
  rw [← (su2VMNorm_and_mean_eq_weyl κ).1]
  exact mul_pos (Real.exp_pos _) (su2VMNorm_pos κ)

lemma su2DefI1_le_one {κ : ℝ} (hκ : 0 ≤ κ) : su2DefI1 κ ≤ 1 := by
  rw [su2DefI1_eq_integral]
  have hcont : Continuous (fun g : SU2 => Real.exp (-κ * (1 - SU2.normTrace g))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub SU2.continuous_normTrace))
  have hint : Integrable (fun g : SU2 => Real.exp (-κ * (1 - SU2.normTrace g))) su2Haar :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    (∫ g : SU2, Real.exp (-κ * (1 - SU2.normTrace g)) ∂su2Haar)
        ≤ ∫ _g : SU2, (1 : ℝ) ∂su2Haar := by
          refine integral_mono hint (integrable_const 1) fun g => ?_
          rw [Real.exp_le_one_iff]
          have hle1 : SU2.normTrace g ≤ 1 := (abs_le.mp (SU2.abs_coord_le_one g 0)).2
          nlinarith
    _ = 1 := by simp

lemma su2DefI1_anti {κ₁ κ₂ : ℝ} (h12 : κ₁ ≤ κ₂) : su2DefI1 κ₂ ≤ su2DefI1 κ₁ := by
  rw [su2DefI1_eq_integral, su2DefI1_eq_integral]
  have hi : ∀ κ : ℝ, Integrable (fun g : SU2 => Real.exp (-κ * (1 - SU2.normTrace g))) su2Haar := fun κ =>
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub SU2.continuous_normTrace))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine integral_mono (hi κ₂) (hi κ₁) fun g => ?_
  refine Real.exp_le_exp.mpr ?_
  have hle1 : SU2.normTrace g ≤ 1 := (abs_le.mp (SU2.abs_coord_le_one g 0)).2
  nlinarith

theorem su2Z1_upper_all_pos {κ : ℝ} (hκ : 0 < κ) :
    su2Z1 κ ≤ Real.sqrt 2 * Real.exp κ / (κ * Real.sqrt κ) := by
  set J0 : ℝ := ∫ x in (-1 : ℝ)..1, Real.exp (κ * x)
  set J2 : ℝ := ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * Real.exp (κ * x)
  have hint_exp : ∀ a b : ℝ,
      ∫ x in a..b, Real.exp (κ * x) = (Real.exp (κ * b) - Real.exp (κ * a)) / κ := fun a b => by
    have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t => Real.exp (κ * t) / κ) (Real.exp (κ * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => κ * t) κ x := by simpa using (hasDerivAt_id x).const_mul κ
      have h2 := (h1.exp).div_const κ
      convert h2 using 1; field_simp [hκ.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
    ring
  have hCS : (su2Z1 κ) ^ 2 ≤ J2 * J0 := by
    have hquad : ∀ t : ℝ, 0 ≤ J0 * t ^ 2 - 2 * su2Z1 κ * t + J2 := fun t => by
      have hnn : 0 ≤ ∫ x in (-1 : ℝ)..1, (t - Real.sqrt (1 - x ^ 2)) ^ 2 * Real.exp (κ * x) :=
        intervalIntegral.integral_nonneg (by norm_num) fun x _ => by positivity
      have hpt : ∀ x ∈ uIcc (-1 : ℝ) 1,
          (t - Real.sqrt (1 - x ^ 2)) ^ 2 * Real.exp (κ * x) =
          (t ^ 2 * Real.exp (κ * x) - (2 * t) * (Real.sqrt (1 - x ^ 2) * Real.exp (κ * x))) +
            (1 - x ^ 2) * Real.exp (κ * x) := fun x hx => by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x
        linear_combination hsq * Real.exp (κ * x)
      rw [intervalIntegral.integral_congr hpt] at hnn
      have hi1 : IntervalIntegrable (fun x => t ^ 2 * Real.exp (κ * x)) volume (-1) 1 :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => (2 * t) * (Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)))
          volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun x => (1 - x ^ 2) * Real.exp (κ * x)) volume (-1) 1 :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
      change 0 ≤ t ^ 2 * J0 - 2 * t * su2Z1 κ + J2 at hnn
      linarith
    have hJ0_pos : 0 < J0 := by
      dsimp only [J0]; rw [hint_exp (-1) 1]
      exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) hκ
    have hmin := hquad (su2Z1 κ / J0)
    have hsimp : J0 * (su2Z1 κ / J0) ^ 2 - 2 * su2Z1 κ * (su2Z1 κ / J0) + J2 =
        (J2 * J0 - (su2Z1 κ) ^ 2) / J0 := by field_simp [hJ0_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hJ0_le : J0 ≤ Real.exp κ / κ := by
    dsimp only [J0]; rw [hint_exp (-1) 1, mul_one]
    have : 0 < Real.exp (κ * -1) := Real.exp_pos _
    exact div_le_div_of_nonneg_right (by linarith) hκ.le
  have hJ2_le : J2 ≤ 2 * Real.exp κ / κ ^ 2 := by
    dsimp only [J2]
    let G : ℝ → ℝ := fun x => ((1 - x ^ 2) / κ + 2 * x / κ ^ 2 - 2 / κ ^ 3) * Real.exp (κ * x)
    have hG : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt G ((1 - x ^ 2) * Real.exp (κ * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => (1 - t ^ 2) / κ + 2 * t / κ ^ 2 - 2 / κ ^ 3)
          ((-2 * x) / κ + 2 / κ ^ 2) x := by
        have ha : HasDerivAt (fun t : ℝ => (1 - t ^ 2) / κ) ((-2 * x) / κ) x := by
          have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).div_const κ
          convert this using 1; ring
        have hb : HasDerivAt (fun t : ℝ => 2 * t / κ ^ 2) (2 / κ ^ 2) x := by
          have h := ((hasDerivAt_id x).const_mul (2 : ℝ)).div_const (κ ^ 2)
          simpa only [id_eq, mul_one] using h
        have hc := (ha.add hb).sub (hasDerivAt_const x (2 / κ ^ 3))
        convert hc using 1; ring
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (κ * t)) (Real.exp (κ * x) * κ) x := by
        have := ((hasDerivAt_id x).const_mul κ).exp
        simpa [mul_comm] using this
      have h3 := h1.mul h2
      convert h3 using 1; field_simp [hκ.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      ((by fun_prop : Continuous _).intervalIntegrable (-1) 1)]
    dsimp only [G]
    have hval : ((1 - (1 : ℝ) ^ 2) / κ + 2 * 1 / κ ^ 2 - 2 / κ ^ 3) * Real.exp (κ * 1) -
        ((1 - (-1 : ℝ) ^ 2) / κ + 2 * -1 / κ ^ 2 - 2 / κ ^ 3) * Real.exp (κ * -1) =
        (2 * (κ - 1) * Real.exp κ + 2 * (κ + 1) * Real.exp (-κ)) / κ ^ 3 := by
      rw [mul_one, mul_neg, mul_one]; field_simp [hκ.ne']; ring
    rw [hval]
    have hexp_dom : (κ + 1) * Real.exp (-κ) ≤ Real.exp κ := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos κ), ← Real.exp_add]
      linarith [Real.add_one_le_exp (κ + κ)]
    calc (2 * (κ - 1) * Real.exp κ + 2 * (κ + 1) * Real.exp (-κ)) / κ ^ 3
        ≤ (2 * κ * Real.exp κ) / κ ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * Real.exp κ / κ ^ 2 := by field_simp [hκ.ne']
  have hsq_le : (su2Z1 κ) ^ 2 ≤ (Real.sqrt 2 * Real.exp κ / (κ * Real.sqrt κ)) ^ 2 := by
    have hJ0_nn : 0 ≤ J0 := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => (Real.exp_pos _).le
    calc (su2Z1 κ) ^ 2 ≤ J2 * J0 := hCS
      _ ≤ (2 * Real.exp κ / κ ^ 2) * (Real.exp κ / κ) := mul_le_mul hJ2_le hJ0_le hJ0_nn (by positivity)
      _ = (Real.sqrt 2 * Real.exp κ / (κ * Real.sqrt κ)) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hκ.le]
          field_simp [hκ.ne']
  have hZnn : 0 ≤ su2Z1 κ := (su2Z1_pos κ).le
  have hRnn : 0 ≤ Real.sqrt 2 * Real.exp κ / (κ * Real.sqrt κ) := by positivity
  nlinarith [hsq_le, hZnn, hRnn]

lemma su2DefI1_upper_all_pos {κ : ℝ} (hκ : 0 < κ) :
    su2DefI1 κ ≤ (2 * Real.sqrt 2 / Real.pi) / (κ * Real.sqrt κ) := by
  unfold su2DefI1
  have h1 := mul_le_mul_of_nonneg_left (su2Z1_upper_all_pos hκ) (by positivity : (0 : ℝ) ≤ Real.exp (-κ) * (2 / Real.pi))
  have hrew : Real.exp (-κ) * ((2 / Real.pi) * su2Z1 κ) = (Real.exp (-κ) * (2 / Real.pi)) * su2Z1 κ := by ring
  rw [hrew]
  refine h1.trans_eq ?_
  have hmul : Real.exp (-κ) * Real.exp κ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-κ) * (2 / Real.pi) * (Real.sqrt 2 * Real.exp κ / (κ * Real.sqrt κ))
      = (Real.exp (-κ) * Real.exp κ) * ((2 * Real.sqrt 2 / Real.pi) / (κ * Real.sqrt κ)) := by ring
    _ = (2 * Real.sqrt 2 / Real.pi) / (κ * Real.sqrt κ) := by rw [hmul, one_mul]

theorem su2DefI1_lower_ge32 {κ : ℝ} (hκ : 32 ≤ κ) :
    (2 / Real.pi) * (9 / 10 : ℝ) / (κ * Real.sqrt κ) ≤ su2DefI1 κ := by
  have hκ_pos : 0 < κ := by linarith
  have hcont_z : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint_exp : ∀ a b : ℝ,
      ∫ x in a..b, Real.exp (κ * x) = (Real.exp (κ * b) - Real.exp (κ * a)) / κ := fun a b => by
    have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t => Real.exp (κ * t) / κ) (Real.exp (κ * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => κ * t) κ x := by simpa using (hasDerivAt_id x).const_mul κ
      have h2 := (h1.exp).div_const κ
      convert h2 using 1; field_simp [hκ_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
    ring
  have hsubint : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 4 →
      Real.sqrt (a * (2 - b / 32)) * (Real.exp (-a) - Real.exp (-b)) * (Real.exp κ / (κ * Real.sqrt κ)) ≤
        ∫ x in (1 - b / κ)..(1 - a / κ), Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) := by
    intro a b ha hab hb4
    have hle : 1 - b / κ ≤ 1 - a / κ := by
      have : a / κ ≤ b / κ := div_le_div_of_nonneg_right hab hκ_pos.le; linarith
    have hbase : Real.sqrt (a * (2 - b / 32)) / Real.sqrt κ *
        ((Real.exp (κ * (1 - a / κ)) - Real.exp (κ * (1 - b / κ))) / κ) ≤
        ∫ x in (1 - b / κ)..(1 - a / κ), Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) := by
      rw [← hint_exp (1 - b / κ) (1 - a / κ), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hle
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
        (hcont_z.intervalIntegrable _ _) fun x hx => ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [← Real.sqrt_div (by nlinarith : 0 ≤ a * (2 - b / 32))]
      refine Real.sqrt_le_sqrt ?_
      have h1mx : a / κ ≤ 1 - x := by linarith [hx.2]
      have hbk : b / κ ≤ b / 32 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hκ
      have h1px : 2 - b / 32 ≤ 1 + x := by linarith [hx.1]
      have hrew : a * (2 - b / 32) / κ = (a / κ) * (2 - b / 32) := by ring
      rw [hrew, show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
      exact mul_le_mul h1mx h1px (by linarith) (by linarith [div_nonneg ha.le hκ_pos.le])
    have hea : Real.exp (κ * (1 - a / κ)) = Real.exp κ * Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; field_simp [hκ_pos.ne']; ring
    have heb : Real.exp (κ * (1 - b / κ)) = Real.exp κ * Real.exp (-b) := by
      rw [← Real.exp_add]; congr 1; field_simp [hκ_pos.ne']; ring
    rw [hea, heb] at hbase
    refine (le_of_eq ?_).trans hbase
    ring
  set x0 : ℝ := 1 - 4 / κ
  set x1 : ℝ := 1 - 2 / κ
  set x2 : ℝ := 1 - 1 / κ
  set x3 : ℝ := 1 - (1 / 2) / κ
  set x4 : ℝ := 1 - (1 / 4) / κ
  have hord : -1 ≤ x0 ∧ x0 ≤ x1 ∧ x1 ≤ x2 ∧ x2 ≤ x3 ∧ x3 ≤ x4 ∧ x4 ≤ 1 := by
    have h4k : 4 / κ ≤ 2 := by rw [div_le_iff₀ hκ_pos]; linarith
    have h24 : 2 / κ ≤ 4 / κ := div_le_div_of_nonneg_right (by norm_num) hκ_pos.le
    have h12 : 1 / κ ≤ 2 / κ := div_le_div_of_nonneg_right (by norm_num) hκ_pos.le
    have hhalf : (1 / 2 : ℝ) / κ ≤ 1 / κ := div_le_div_of_nonneg_right (by norm_num) hκ_pos.le
    have hqtr : (1 / 4 : ℝ) / κ ≤ (1 / 2 : ℝ) / κ := div_le_div_of_nonneg_right (by norm_num) hκ_pos.le
    have hq0 : 0 ≤ (1 / 4 : ℝ) / κ := by positivity
    exact ⟨by dsimp only [x0]; linarith, by dsimp only [x0, x1]; linarith,
      by dsimp only [x1, x2]; linarith, by dsimp only [x2, x3]; linarith,
      by dsimp only [x3, x4]; linarith, by dsimp only [x4]; linarith⟩
  have hsplit : su2Z1 κ =
      (∫ x in (-1 : ℝ)..x0, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) +
      (∫ x in x0..x1, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) +
      (∫ x in x1..x2, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) +
      (∫ x in x2..x3, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) +
      (∫ x in x3..x4, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) +
      (∫ x in x4..1, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x)) := by
    unfold su2Z1
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_z.intervalIntegrable (-1) x0) (hcont_z.intervalIntegrable x0 x1)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_z.intervalIntegrable (-1) x1) (hcont_z.intervalIntegrable x1 x2)
    have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_z.intervalIntegrable (-1) x2) (hcont_z.intervalIntegrable x2 x3)
    have h4 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_z.intervalIntegrable (-1) x3) (hcont_z.intervalIntegrable x3 x4)
    have h5 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_z.intervalIntegrable (-1) x4) (hcont_z.intervalIntegrable x4 1)
    linarith
  have hnnL : 0 ≤ ∫ x in (-1 : ℝ)..x0, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) :=
    intervalIntegral.integral_nonneg hord.1 fun _ _ => by positivity
  have hnnR : 0 ≤ ∫ x in x4..1, Real.sqrt (1 - x ^ 2) * Real.exp (κ * x) :=
    intervalIntegral.integral_nonneg hord.2.2.2.2.2 fun _ _ => by positivity
  have hi4 := hsubint 2 4 (by norm_num) (by norm_num) (by norm_num)
  have hi3 := hsubint 1 2 (by norm_num) (by norm_num) (by norm_num)
  have hi2 := hsubint (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
  have hi1 := hsubint (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)

  have he_lo : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < (271829 / 100000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he1_lo : (36787 / 100000 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos 1)]; linarith
  have he1_hi : Real.exp (-1) ≤ (36789 / 100000 : ℝ) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by positivity)]; linarith
  have he2_lo : (13532 / 100000 : ℝ) ≤ Real.exp (-2) := by
    rw [show (-2 : ℝ) = (-1) + (-1) by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (-1)]
  have he2_hi : Real.exp (-2) ≤ (13535 / 100000 : ℝ) := by
    rw [show (-2 : ℝ) = (-1) + (-1) by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (-1)]
  have he4_hi : Real.exp (-4) ≤ (1832 / 100000 : ℝ) := by
    rw [show (-4 : ℝ) = (-2) + (-2) by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (-2)]
  have heh_lo : (60652 / 100000 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    have hsq : Real.exp (-(1 / 2)) ^ 2 = Real.exp (-1) := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    nlinarith [Real.exp_pos (-(1 / 2))]
  have heh_hi : Real.exp (-(1 / 2)) ≤ (60654 / 100000 : ℝ) := by
    have hsq : Real.exp (-(1 / 2)) ^ 2 = Real.exp (-1) := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    nlinarith [Real.exp_pos (-(1 / 2))]
  have heq_lo : (77879 / 100000 : ℝ) ≤ Real.exp (-(1 / 4)) := by
    have hsq : Real.exp (-(1 / 4)) ^ 2 = Real.exp (-(1 / 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    nlinarith [Real.exp_pos (-(1 / 4))]
  have hs1 : (69 / 100 : ℝ) ≤ Real.sqrt ((1 / 4 : ℝ) * (2 - (1 / 2) / 32)) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : (99 / 100 : ℝ) ≤ Real.sqrt ((1 / 2 : ℝ) * (2 - 1 / 32)) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs3 : (139 / 100 : ℝ) ≤ Real.sqrt ((1 : ℝ) * (2 - 2 / 32)) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs4 : (193 / 100 : ℝ) ≤ Real.sqrt ((2 : ℝ) * (2 - 4 / 32)) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsum_ge : (9 / 10 : ℝ) ≤
      Real.sqrt ((1 / 4 : ℝ) * (2 - (1 / 2) / 32)) * (Real.exp (-(1 / 4)) - Real.exp (-(1 / 2))) +
      Real.sqrt ((1 / 2 : ℝ) * (2 - 1 / 32)) * (Real.exp (-(1 / 2)) - Real.exp (-1)) +
      Real.sqrt ((1 : ℝ) * (2 - 2 / 32)) * (Real.exp (-1) - Real.exp (-2)) +
      Real.sqrt ((2 : ℝ) * (2 - 4 / 32)) * (Real.exp (-2) - Real.exp (-4)) := by
    have hd1 : (17225 / 100000 : ℝ) ≤ Real.exp (-(1 / 4)) - Real.exp (-(1 / 2)) := by linarith
    have hd2 : (23863 / 100000 : ℝ) ≤ Real.exp (-(1 / 2)) - Real.exp (-1) := by linarith
    have hd3 : (23252 / 100000 : ℝ) ≤ Real.exp (-1) - Real.exp (-2) := by linarith
    have hd4 : (11700 / 100000 : ℝ) ≤ Real.exp (-2) - Real.exp (-4) := by linarith
    nlinarith [Real.sqrt_nonneg ((1 / 4 : ℝ) * (2 - (1 / 2) / 32)),
      Real.sqrt_nonneg ((1 / 2 : ℝ) * (2 - 1 / 32)),
      Real.sqrt_nonneg ((1 : ℝ) * (2 - 2 / 32)),
      Real.sqrt_nonneg ((2 : ℝ) * (2 - 4 / 32))]
  have hZ_ge : (9 / 10 : ℝ) * (Real.exp κ / (κ * Real.sqrt κ)) ≤ su2Z1 κ := by
    have hmul := mul_le_mul_of_nonneg_right hsum_ge (by positivity : 0 ≤ Real.exp κ / (κ * Real.sqrt κ))
    linarith [hsplit, hnnL, hnnR, hi1, hi2, hi3, hi4]
  unfold su2DefI1
  have h1 := mul_le_mul_of_nonneg_left hZ_ge (by positivity : (0 : ℝ) ≤ Real.exp (-κ) * (2 / Real.pi))
  have hrew : Real.exp (-κ) * ((2 / Real.pi) * su2Z1 κ) = (Real.exp (-κ) * (2 / Real.pi)) * su2Z1 κ := by ring
  rw [hrew]
  refine le_trans ?_ h1
  have hmul : Real.exp (-κ) * Real.exp κ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  apply le_of_eq
  calc (2 / Real.pi) * (9 / 10 : ℝ) / (κ * Real.sqrt κ)
      = (Real.exp (-κ) * Real.exp κ) * ((2 / Real.pi) * (9 / 10 : ℝ) / (κ * Real.sqrt κ)) := by
          rw [hmul, one_mul]
    _ = Real.exp (-κ) * (2 / Real.pi) * ((9 / 10 : ℝ) * (Real.exp κ / (κ * Real.sqrt κ))) := by ring

lemma su2_four_staple_integral_eq (β : ℝ) (W1 W2 W3 W4 : SU2) :
    let v : Fin 4 → ℝ := fun c => W1.1 c + W2.1 c + W3.1 c + W4.1 c
    let R : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)
    (∫ g : SU2, Real.exp (β * (SU2.inner g W1 + SU2.inner g W2 + SU2.inner g W3 + SU2.inner g W4))
      ∂su2Haar) = su2VMNorm (β * R) := by
  intro v R
  have hv_nn : 0 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by positivity
  by_cases hR0 : R = 0
  · have hv0 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0 := by
      have hsq : R ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := Real.sq_sqrt hv_nn
      rw [hR0, zero_pow (by norm_num)] at hsq; exact hsq.symm
    have hc0 : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have hsum0 : ∀ g : SU2, SU2.inner g W1 + SU2.inner g W2 + SU2.inner g W3 + SU2.inner g W4 = 0 := by
      intro g; unfold SU2.inner
      have : g.1 0 * W1.1 0 + g.1 1 * W1.1 1 + g.1 2 * W1.1 2 + g.1 3 * W1.1 3 +
          (g.1 0 * W2.1 0 + g.1 1 * W2.1 1 + g.1 2 * W2.1 2 + g.1 3 * W2.1 3) +
          (g.1 0 * W3.1 0 + g.1 1 * W3.1 1 + g.1 2 * W3.1 2 + g.1 3 * W3.1 3) +
          (g.1 0 * W4.1 0 + g.1 1 * W4.1 1 + g.1 2 * W4.1 2 + g.1 3 * W4.1 3) =
          g.1 0 * v 0 + g.1 1 * v 1 + g.1 2 * v 2 + g.1 3 * v 3 := by dsimp only [v]; ring
      rw [this, hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2]; ring
    simp_rw [hsum0, hR0, mul_zero, Real.exp_zero]
    unfold su2VMNorm singleLinkNorm su2VonMisesKernel
    simp_rw [zero_mul, Real.exp_zero]
  · have hR_pos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
    let h : SU2 := ⟨fun c => v c / R, by
      have hsq : R ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := Real.sq_sqrt hv_nn
      field_simp [hR_pos.ne']
      linarith⟩
    have hdot : ∀ g : SU2,
        SU2.inner g W1 + SU2.inner g W2 + SU2.inner g W3 + SU2.inner g W4 =
          R * SU2.normTrace (g * h⁻¹) := by
      intro g
      rw [SU2.normTrace_mul_inv]
      unfold SU2.inner
      dsimp only [h, v]
      field_simp [hR_pos.ne']
      ring
    simp_rw [hdot, ← mul_assoc]
    have hmp : MeasurePreserving (MeasurableEquiv.mulRight h⁻¹) su2Haar su2Haar :=
      measurePreserving_mul_right su2Haar h⁻¹
    have := hmp.integral_comp' (fun u : SU2 => Real.exp (β * R * SU2.normTrace u))
    simpa [su2VMNorm, singleLinkNorm, su2VonMisesKernel] using this

lemma su2VMNorm_rpow_convex_le {r K : ℝ} (hr : 0 ≤ r) (hrK : r ≤ K) (hK : 0 < K) :
    su2VMNorm r ≤ (su2VMNorm K) ^ (r / K) := by
  have hZpos : 0 < su2VMNorm K := su2VMNorm_pos K
  have hθ0 : 0 ≤ r / K := div_nonneg hr hK.le
  have hθ1 : r / K ≤ 1 := (div_le_one hK).mpr hrK
  have hq0 : 0 ≤ 1 - r / K := by linarith
  have hpt : ∀ g : SU2,
      Real.exp (r * SU2.normTrace g) / (su2VMNorm K) ^ (r / K) ≤
        (r / K) * (Real.exp (K * SU2.normTrace g) / su2VMNorm K) + (1 - r / K) := by
    intro g
    have hrew : Real.exp (r * SU2.normTrace g) / (su2VMNorm K) ^ (r / K) =
        (Real.exp (K * SU2.normTrace g) / su2VMNorm K) ^ (r / K) * (1 : ℝ) ^ (1 - r / K) := by
      rw [Real.one_rpow, mul_one, Real.div_rpow (Real.exp_pos _).le hZpos.le,
        ← Real.exp_mul]
      congr 2; field_simp [hK.ne']
    rw [hrew]
    have ham := Real.geom_mean_le_arith_mean2_weighted hθ0 hq0
      (div_nonneg (Real.exp_pos (K * SU2.normTrace g)).le hZpos.le) zero_le_one (by ring)
    simpa only [mul_one] using ham
  have hiL : Integrable (fun g : SU2 => Real.exp (r * SU2.normTrace g) / (su2VMNorm K) ^ (r / K)) su2Haar :=
    ((Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace)).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiR1 : Integrable (fun g : SU2 => (r / K) * (Real.exp (K * SU2.normTrace g) / su2VMNorm K)) su2Haar :=
    (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace)).div_const _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiR : Integrable (fun g : SU2 => (r / K) * (Real.exp (K * SU2.normTrace g) / su2VMNorm K) + (1 - r / K)) su2Haar :=
    hiR1.add (integrable_const _)
  have hint := integral_mono hiL hiR hpt
  rw [integral_div, integral_add hiR1 (integrable_const _), integral_const_mul, integral_div] at hint
  have hZK : (∫ g : SU2, Real.exp (K * SU2.normTrace g) ∂su2Haar) / su2VMNorm K = 1 := by
    change su2VMNorm K / su2VMNorm K = 1
    exact div_self hZpos.ne'
  have h1 : (∫ _g : SU2, (1 - r / K) ∂su2Haar) = 1 - r / K := by simp
  rw [hZK, mul_one, h1, add_sub_cancel] at hint
  exact (div_le_one (Real.rpow_pos_of_pos hZpos _)).mp hint

lemma four_unit_vec_pair_bound (W1 W2 W3 W4 : SU2) :
    let v : Fin 4 → ℝ := fun c => W1.1 c + W2.1 c + W3.1 c + W4.1 c
    let R : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)
    R ≤ 4 ∧
    (1 / 2 : ℝ) * (1 - SU2.inner W1 W3) + (1 / 2 : ℝ) * (1 - SU2.inner W2 W4) ≤ 4 - R := by
  intro v R
  have hpair : ∀ a b : SU2,
      Real.sqrt ((a.1 0 + b.1 0) ^ 2 + (a.1 1 + b.1 1) ^ 2 +
          (a.1 2 + b.1 2) ^ 2 + (a.1 3 + b.1 3) ^ 2) ≤
        2 - (1 / 2 : ℝ) * (1 - SU2.inner a b) := by
    intro a b
    have hnorm : (a.1 0 + b.1 0) ^ 2 + (a.1 1 + b.1 1) ^ 2 +
        (a.1 2 + b.1 2) ^ 2 + (a.1 3 + b.1 3) ^ 2 = 2 + 2 * SU2.inner a b := by
      have ha := a.2; have hb := b.2; unfold SU2.inner; linarith
    have hib_le : SU2.inner a b ≤ 1 := by
      have ha := a.2; have hb := b.2; unfold SU2.inner
      nlinarith [sq_nonneg (a.1 0 - b.1 0), sq_nonneg (a.1 1 - b.1 1),
        sq_nonneg (a.1 2 - b.1 2), sq_nonneg (a.1 3 - b.1 3)]
    have hib_ge : -1 ≤ SU2.inner a b := by
      have ha := a.2; have hb := b.2; unfold SU2.inner
      nlinarith [sq_nonneg (a.1 0 + b.1 0), sq_nonneg (a.1 1 + b.1 1),
        sq_nonneg (a.1 2 + b.1 2), sq_nonneg (a.1 3 + b.1 3)]
    rw [hnorm, Real.sqrt_le_left (by linarith)]
    nlinarith

  set s13 : ℝ := (W1.1 0 + W3.1 0) ^ 2 + (W1.1 1 + W3.1 1) ^ 2 +
    (W1.1 2 + W3.1 2) ^ 2 + (W1.1 3 + W3.1 3) ^ 2
  set s24 : ℝ := (W2.1 0 + W4.1 0) ^ 2 + (W2.1 1 + W4.1 1) ^ 2 +
    (W2.1 2 + W4.1 2) ^ 2 + (W2.1 3 + W4.1 3) ^ 2
  have htri : R ≤ Real.sqrt s13 + Real.sqrt s24 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hcs : ((W1.1 0 + W3.1 0) * (W2.1 0 + W4.1 0) + (W1.1 1 + W3.1 1) * (W2.1 1 + W4.1 1) +
        (W1.1 2 + W3.1 2) * (W2.1 2 + W4.1 2) + (W1.1 3 + W3.1 3) * (W2.1 3 + W4.1 3)) ^ 2 ≤
        s13 * s24 := by
      set a0 := W1.1 0 + W3.1 0; set a1 := W1.1 1 + W3.1 1; set a2 := W1.1 2 + W3.1 2; set a3 := W1.1 3 + W3.1 3
      set b0 := W2.1 0 + W4.1 0; set b1 := W2.1 1 + W4.1 1; set b2 := W2.1 2 + W4.1 2; set b3 := W2.1 3 + W4.1 3
      have hlag : s13 * s24 - (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 =
          (a0 * b1 - a1 * b0) ^ 2 + (a0 * b2 - a2 * b0) ^ 2 + (a0 * b3 - a3 * b0) ^ 2 +
          (a1 * b2 - a2 * b1) ^ 2 + (a1 * b3 - a3 * b1) ^ 2 + (a2 * b3 - a3 * b2) ^ 2 := by
        dsimp only [s13, s24, a0, a1, a2, a3, b0, b1, b2, b3]; ring
      nlinarith [sq_nonneg (a0 * b1 - a1 * b0), sq_nonneg (a0 * b2 - a2 * b0),
        sq_nonneg (a0 * b3 - a3 * b0), sq_nonneg (a1 * b2 - a2 * b1),
        sq_nonneg (a1 * b3 - a3 * b1), sq_nonneg (a2 * b3 - a3 * b2)]
    have hdot_le : (W1.1 0 + W3.1 0) * (W2.1 0 + W4.1 0) + (W1.1 1 + W3.1 1) * (W2.1 1 + W4.1 1) +
        (W1.1 2 + W3.1 2) * (W2.1 2 + W4.1 2) + (W1.1 3 + W3.1 3) * (W2.1 3 + W4.1 3) ≤
        Real.sqrt s13 * Real.sqrt s24 := by
      have hsq : (Real.sqrt s13 * Real.sqrt s24) ^ 2 = s13 * s24 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      by_contra hlt
      push Not at hlt
      have hnn : 0 ≤ Real.sqrt s13 * Real.sqrt s24 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith [hcs, hsq, mul_pos (sub_pos.mpr hlt) (by linarith :
        0 < ((W1.1 0 + W3.1 0) * (W2.1 0 + W4.1 0) + (W1.1 1 + W3.1 1) * (W2.1 1 + W4.1 1) +
          (W1.1 2 + W3.1 2) * (W2.1 2 + W4.1 2) + (W1.1 3 + W3.1 3) * (W2.1 3 + W4.1 3)) +
          Real.sqrt s13 * Real.sqrt s24)]
    have hexp : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 =
        s13 + s24 + 2 * ((W1.1 0 + W3.1 0) * (W2.1 0 + W4.1 0) + (W1.1 1 + W3.1 1) * (W2.1 1 + W4.1 1) +
          (W1.1 2 + W3.1 2) * (W2.1 2 + W4.1 2) + (W1.1 3 + W3.1 3) * (W2.1 3 + W4.1 3)) := by
      dsimp only [v, s13, s24]; ring
    have hsq13 : Real.sqrt s13 ^ 2 = s13 := Real.sq_sqrt (by positivity)
    have hsq24 : Real.sqrt s24 ^ 2 = s24 := Real.sq_sqrt (by positivity)
    nlinarith
  have hp13 := hpair W1 W3
  have hp24 := hpair W2 W4
  have h13_le : SU2.inner W1 W3 ≤ 1 := by
    have ha := W1.2; have hb := W3.2; unfold SU2.inner
    nlinarith [sq_nonneg (W1.1 0 - W3.1 0), sq_nonneg (W1.1 1 - W3.1 1),
      sq_nonneg (W1.1 2 - W3.1 2), sq_nonneg (W1.1 3 - W3.1 3)]
  have h24_le : SU2.inner W2 W4 ≤ 1 := by
    have ha := W2.2; have hb := W4.2; unfold SU2.inner
    nlinarith [sq_nonneg (W2.1 0 - W4.1 0), sq_nonneg (W2.1 1 - W4.1 1),
      sq_nonneg (W2.1 2 - W4.1 2), sq_nonneg (W2.1 3 - W4.1 3)]
  exact ⟨by linarith, by linarith⟩

def redBlackDecCoupling (β : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.log (su2VMNorm (4 * β))

lemma redBlackDecCoupling_nonneg (β : ℝ) : 0 ≤ redBlackDecCoupling β := by
  unfold redBlackDecCoupling
  have hge1 : 1 ≤ su2VMNorm (4 * β) := by

    let neg1 : SU2 := ⟨fun i => if i = 0 then -1 else 0, by norm_num⟩
    have hmp : MeasurePreserving (MeasurableEquiv.mulLeft neg1) su2Haar su2Haar :=
      measurePreserving_mul_left su2Haar neg1
    have hnt : ∀ g : SU2, SU2.normTrace (neg1 * g) = -SU2.normTrace g := by
      intro g; change SU2.qmul neg1.1 g.1 0 = -g.1 0
      unfold SU2.qmul; dsimp only [neg1]; simp
    have hsym : su2VMNorm (4 * β) = ∫ g : SU2, Real.exp (-(4 * β * SU2.normTrace g)) ∂su2Haar := by
      unfold su2VMNorm singleLinkNorm su2VonMisesKernel
      rw [← hmp.integral_comp' (fun g : SU2 => Real.exp (4 * β * SU2.normTrace g))]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      change Real.exp (4 * β * SU2.normTrace (neg1 * g)) = Real.exp (-(4 * β * SU2.normTrace g))
      rw [hnt]; congr 1; ring
    have hi1 : Integrable (fun g : SU2 => Real.exp (4 * β * SU2.normTrace g)) su2Haar :=
      (Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun g : SU2 => Real.exp (-(4 * β * SU2.normTrace g))) su2Haar :=
      (Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace).neg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi12 : Integrable (fun g : SU2 => Real.exp (4 * β * SU2.normTrace g) + Real.exp (-(4 * β * SU2.normTrace g))) su2Haar :=
      hi1.add hi2
    have h2 : 2 ≤ 2 * su2VMNorm (4 * β) := by
      have hadd : 2 * su2VMNorm (4 * β) =
          ∫ g : SU2, (Real.exp (4 * β * SU2.normTrace g) + Real.exp (-(4 * β * SU2.normTrace g))) ∂su2Haar := by
        rw [integral_add hi1 hi2, ← hsym]; unfold su2VMNorm singleLinkNorm su2VonMisesKernel; ring
      rw [hadd]
      calc (2 : ℝ) = ∫ _g : SU2, (2 : ℝ) ∂su2Haar := by simp
        _ ≤ _ := integral_mono (integrable_const 2) hi12 fun g => by
            have hprod : Real.exp (4 * β * SU2.normTrace g) * Real.exp (-(4 * β * SU2.normTrace g)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            nlinarith [sq_nonneg (Real.exp (4 * β * SU2.normTrace g) - 1),
              Real.exp_pos (4 * β * SU2.normTrace g), Real.exp_pos (-(4 * β * SU2.normTrace g))]
    linarith
  exact mul_nonneg (by norm_num) (Real.log_nonneg hge1)

theorem su2_red_site_decimation_le {β : ℝ} (hβ : 0 < β) (W1 W2 W3 W4 : SU2) :
    (∫ g : SU2, Real.exp (-β * ((1 - SU2.inner g W1) + (1 - SU2.inner g W2) +
        (1 - SU2.inner g W3) + (1 - SU2.inner g W4))) ∂su2Haar) ≤
      su2DefI1 (4 * β) *
        Real.exp (-(redBlackDecCoupling β / 2) * (1 - SU2.inner W1 W3) -
          (redBlackDecCoupling β / 2) * (1 - SU2.inner W2 W4)) := by
  let v : Fin 4 → ℝ := fun c => W1.1 c + W2.1 c + W3.1 c + W4.1 c
  let R : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)
  have hfactor : (∫ g : SU2, Real.exp (-β * ((1 - SU2.inner g W1) + (1 - SU2.inner g W2) +
        (1 - SU2.inner g W3) + (1 - SU2.inner g W4))) ∂su2Haar) =
      Real.exp (-(4 * β)) * su2VMNorm (β * R) := by
    rw [← su2_four_staple_integral_eq β W1 W2 W3 W4, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  rw [hfactor]
  have h4b := four_unit_vec_pair_bound W1 W2 W3 W4
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hconv := su2VMNorm_rpow_convex_le (mul_nonneg hβ.le hR0) (by nlinarith [h4b.1]) (by linarith : 0 < 4 * β)
  have hZpos : 0 < su2VMNorm (4 * β) := su2VMNorm_pos (4 * β)
  have hrpow_eq : (su2VMNorm (4 * β)) ^ ((β * R) / (4 * β)) =
      su2VMNorm (4 * β) * Real.exp (-redBlackDecCoupling β * (4 - R)) := by
    rw [Real.rpow_def_of_pos hZpos]
    have hdiv : (β * R) / (4 * β) = R / 4 := by field_simp [hβ.ne']
    rw [hdiv]
    conv_rhs => rw [← Real.exp_log hZpos, ← Real.exp_add]
    congr 1; unfold redBlackDecCoupling; ring
  have hI1_eq : su2DefI1 (4 * β) = Real.exp (-(4 * β)) * su2VMNorm (4 * β) := by
    unfold su2DefI1; rw [(su2VMNorm_and_mean_eq_weyl (4 * β)).1]
  rw [hI1_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine hconv.trans ?_
  rw [hrpow_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hZpos.le
  have hc_nn : 0 ≤ redBlackDecCoupling β := redBlackDecCoupling_nonneg β
  nlinarith [h4b.2]

theorem peeling_haar_integral_eq
    (α : ℝ) : ∀ (m : ℕ) {E : Type*} [Fintype E] [DecidableEq E]
    (e : Fin m ↪ E) (f : Fin m → (E → SU2) → SU2),
    (∀ k, Continuous (f k)) →
    (∀ (k : Fin m) (U V : E → SU2), (∀ x, (∀ j : Fin m, j ≤ k → x ≠ e j) → U x = V x) → f k U = f k V) →
    (∫ U : E → SU2,
        Real.exp (-α * ∑ k : Fin m, (1 - SU2.normTrace (U (e k) * f k U))) ∂piHaar E) =
      (su2DefI1 α) ^ m := by
  intro m
  induction m with
  | zero =>
    intro E _ _ e f _ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero, pow_zero]
    simp [piHaar]
  | succ m ih =>
    intro E _ _ e f hf_cont hf_dep
    let e0 : E := e 0

    let p : E → Prop := fun x => x = e0
    let _instF : Fintype { x : E // p x } := Subtype.fintype p
    have hmp := measurePreserving_piSplitEquiv p
    let S := piSplitEquiv p
    let e' : Fin m ↪ { x : E // ¬p x } :=
      ⟨fun i => ⟨e i.succ, fun h => by
          have := e.injective h
          exact Fin.succ_ne_zero i this⟩,
       fun i j h => Fin.succ_injective _ (e.injective (congrArg Subtype.val h))⟩
    let pad : ({ x : E // ¬p x } → SU2) → (E → SU2) := fun V => S.symm (fun _ => 1, V)
    have hpad_cont : Continuous pad :=
      continuous_pi fun x => by
        change Continuous (fun V : { x : E // ¬p x } → SU2 =>
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => SU2) p).symm (fun _ => 1, V) x)
        by_cases hx : p x
        · have : (fun V : { x : E // ¬p x } → SU2 =>
              (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => SU2) p).symm (fun _ => 1, V) x) =
              fun _ => 1 := funext fun V => by simp [MeasurableEquiv.piEquivPiSubtypeProd, hx]
          rw [this]; exact continuous_const
        · have : (fun V : { x : E // ¬p x } → SU2 =>
              (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => SU2) p).symm (fun _ => 1, V) x) =
              fun V => V ⟨x, hx⟩ := funext fun V => by simp [MeasurableEquiv.piEquivPiSubtypeProd, hx]
          rw [this]; exact continuous_apply _
    let f' : Fin m → ({ x : E // ¬p x } → SU2) → SU2 := fun i V => f i.succ (pad V)
    let f0 : ({ x : E // ¬p x } → SU2) → SU2 := fun V => f 0 (pad V)
    have hf_agree : ∀ (k : Fin (m + 1)) (u : { x : E // p x } → SU2) (V : { x : E // ¬p x } → SU2),
        f k (S.symm (u, V)) = f k (pad V) := by
      intro k u V
      refine hf_dep k _ _ fun x hx => ?_
      have hne : ¬p x := hx 0 (Fin.zero_le k)
      simp [S, pad, piSplitEquiv, hne]
    have hU_succ : ∀ (i : Fin m) (u : { x : E // p x } → SU2) (V : { x : E // ¬p x } → SU2),
        S.symm (u, V) (e i.succ) = V (e' i) := by
      intro i u V
      have hne : ¬p (e i.succ) := (e' i).2
      change (if h : p (e i.succ) then u ⟨e i.succ, h⟩ else V ⟨e i.succ, h⟩) = V (e' i)
      simp only [hne, ↓reduceDIte]
      rfl
    have hU_0 : ∀ (u : { x : E // p x } → SU2) (V : { x : E // ¬p x } → SU2),
        S.symm (u, V) e0 = u ⟨e0, rfl⟩ := by
      intro u V; simp [S, piSplitEquiv, p]
    rw [← hmp.symm.integral_comp']
    have hrew : (fun z : ({ x : E // p x } → SU2) × ({ x : E // ¬p x } → SU2) =>
        Real.exp (-α * ∑ k : Fin (m + 1), (1 - SU2.normTrace (S.symm z (e k) * f k (S.symm z))))) =
      fun z =>
        Real.exp (-α * (1 - SU2.normTrace (z.1 ⟨e0, rfl⟩ * f0 z.2))) *
        Real.exp (-α * ∑ i : Fin m, (1 - SU2.normTrace (z.2 (e' i) * f' i z.2))) := by
      funext ⟨u, V⟩
      rw [Fin.sum_univ_succ, mul_add, Real.exp_add]
      congr 1
      · congr 1; congr 1; congr 1; congr 1
        rw [show e 0 = e0 from rfl, hU_0, hf_agree 0 u V]
      · congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hU_succ i u V, hf_agree i.succ u V]
    have hcont_z : Continuous (fun z : ({ x : E // p x } → SU2) × ({ x : E // ¬p x } → SU2) =>
        Real.exp (-α * (1 - SU2.normTrace (z.1 ⟨e0, rfl⟩ * f0 z.2))) *
        Real.exp (-α * ∑ i : Fin m, (1 - SU2.normTrace (z.2 (e' i) * f' i z.2)))) := by
      have hf0c : Continuous f0 := (hf_cont 0).comp hpad_cont
      have hf'c : ∀ i, Continuous (f' i) := fun i => (hf_cont i.succ).comp hpad_cont
      refine (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
        (SU2.continuous_normTrace.comp (((continuous_apply (⟨e0, rfl⟩ : { x : E // p x })).comp continuous_fst).mul
          (hf0c.comp continuous_snd)))))).mul ?_
      refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
        continuous_const.sub (SU2.continuous_normTrace.comp
          (((continuous_apply (e' i)).comp continuous_snd).mul ((hf'c i).comp continuous_snd)))))
    change (∫ z, Real.exp (-α * ∑ k : Fin (m + 1), (1 - SU2.normTrace (S.symm z (e k) * f k (S.symm z))))
      ∂(@piHaar { x : E // p x } (Subtype.fintype p)).prod (piHaar { x : E // ¬p x })) = _
    rw [hrew, MeasureTheory.integral_prod_symm _
      (hcont_z.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hinner : ∀ V : { x : E // ¬p x } → SU2,
        (∫ u : { x : E // p x } → SU2,
          Real.exp (-α * (1 - SU2.normTrace (u ⟨e0, rfl⟩ * f0 V))) *
          Real.exp (-α * ∑ i : Fin m, (1 - SU2.normTrace (V (e' i) * f' i V)))
          ∂@piHaar { x : E // p x } (Subtype.fintype p)) =
        su2DefI1 α * Real.exp (-α * ∑ i : Fin m, (1 - SU2.normTrace (V (e' i) * f' i V))) := by
      intro V
      rw [integral_mul_const]
      congr 1
      let eq1 : ({ x : E // p x } → SU2) ≃ᵐ SU2 :=
        { toFun := fun u => u ⟨e0, rfl⟩
          invFun := fun g _ => g
          left_inv := fun u => by funext ⟨x, hx⟩; cases hx; rfl
          right_inv := fun _ => rfl
          measurable_toFun := measurable_pi_apply _
          measurable_invFun := measurable_pi_iff.mpr fun _ => measurable_id }
      have hmp1 : MeasurePreserving eq1 (@piHaar { x : E // p x } (Subtype.fintype p)) su2Haar := by
        refine ⟨eq1.measurable, ?_⟩
        change Measure.map (Function.eval (⟨e0, rfl⟩ : { x : E // p x })) (Measure.pi fun _ => su2Haar) = su2Haar
        exact MeasureTheory.measurePreserving_eval (fun _ : { x : E // p x } => su2Haar) ⟨e0, rfl⟩ |>.map_eq
      change (∫ u : { x : E // p x } → SU2,
        (fun g : SU2 => Real.exp (-α * (1 - SU2.normTrace (g * f0 V)))) (eq1 u)
        ∂@piHaar { x : E // p x } (Subtype.fintype p)) = su2DefI1 α
      rw [hmp1.integral_comp' (fun g : SU2 => Real.exp (-α * (1 - SU2.normTrace (g * f0 V))))]
      have hmpR : MeasurePreserving (MeasurableEquiv.mulRight (f0 V)) su2Haar su2Haar :=
        measurePreserving_mul_right su2Haar (f0 V)
      change (∫ g : SU2,
        (fun u : SU2 => Real.exp (-α * (1 - SU2.normTrace u))) (MeasurableEquiv.mulRight (f0 V) g)
        ∂su2Haar) = su2DefI1 α
      rw [hmpR.integral_comp' (fun u : SU2 => Real.exp (-α * (1 - SU2.normTrace u))), su2DefI1_eq_integral]
    simp_rw [hinner]
    rw [integral_const_mul, pow_succ']
    congr 1
    refine ih e' f' (fun i => (hf_cont i.succ).comp hpad_cont) ?_
    intro k U V hUV
    refine hf_dep k.succ (pad U) (pad V) fun x hx => ?_
    have hne0 : ¬p x := hx 0 (Fin.zero_le k.succ)
    have heq := hUV ⟨x, hne0⟩ fun j hj => by
      intro hsub
      exact hx j.succ (Fin.succ_le_succ_iff.mpr hj) (congrArg Subtype.val hsub)
    simp [pad, S, piSplitEquiv, hne0, heq]

theorem su2_2d_spin_redblack_decimation_upper {L : ℕ} (hL : 2 ≤ L) [NeZero (2 * L)]
    {β : ℝ} (hβ : 0 < β)
    (L2 R2 L3 R3 : Fin (2 * L) × Fin (2 * L) → SU2) :
    (∫ S : Fin (2 * L) × Fin (2 * L) → SU2,
      Real.exp (-β * ∑ y : Fin (2 * L) × Fin (2 * L),
        ((1 - SU2.normTrace (S y * R2 y * (S (finSuccMod y.1, y.2))⁻¹ * (L2 y)⁻¹)) +
         (1 - SU2.normTrace (S y * R3 y * (S (y.1, finSuccMod y.2))⁻¹ * (L3 y)⁻¹))))
      ∂piHaar (Fin (2 * L) × Fin (2 * L))) ≤
      (su2DefI1 (4 * β)) ^ (2 * L ^ 2) * (su2DefI1 (redBlackDecCoupling β / 2)) ^ (2 * L ^ 2 - 1) := by
  let N := 2 * L
  have hN4 : 4 ≤ N := by dsimp only [N]; omega
  let isRed : Fin N × Fin N → Prop := fun y => (y.1.val + y.2.val) % 2 = 0
  let stepE : Fin N × Fin N → Fin N × Fin N := fun y => (finSuccMod y.1, y.2)
  let stepW : Fin N × Fin N → Fin N × Fin N := fun y => (finPredMod y.1, y.2)
  let stepN : Fin N × Fin N → Fin N × Fin N := fun y => (y.1, finSuccMod y.2)
  let stepS : Fin N × Fin N → Fin N × Fin N := fun y => (y.1, finPredMod y.2)
  have hred_flip : ∀ y : Fin N × Fin N,
      (isRed (stepE y) ↔ ¬isRed y) ∧ (isRed (stepW y) ↔ ¬isRed y) ∧
      (isRed (stepN y) ↔ ¬isRed y) ∧ (isRed (stepS y) ↔ ¬isRed y) := by
    intro ⟨a, b⟩
    have ha := a.isLt; have hb := b.isLt
    have hsucc : ∀ t : Fin N, (finSuccMod t).val % 2 = 1 - t.val % 2 := fun t => by
      have ht := t.isLt; change ((t.val + 1) % (2 * L)) % 2 = 1 - t.val % 2
      by_cases h : t.val + 1 = 2 * L
      · rw [h, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < 2 * L)]; omega
    have hpred : ∀ t : Fin N, (finPredMod t).val % 2 = 1 - t.val % 2 := fun t => by
      have ht := t.isLt; dsimp only [N] at ht
      change ((t.val + 2 * L - 1) % (2 * L)) % 2 = 1 - t.val % 2
      by_cases h : t.val = 0
      · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : 2 * L - 1 < 2 * L)]; omega
      · have h1 : t.val + 2 * L - 1 = (t.val - 1) + 1 * (2 * L) := by omega
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : t.val - 1 < 2 * L)]; omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [isRed, stepE, stepW, stepN, stepS]
    · have := hsucc a; omega
    · have := hpred a; omega
    · have := hsucc b; omega
    · have := hpred b; omega
  have hEW : ∀ y, stepE (stepW y) = y ∧ stepW (stepE y) = y := fun ⟨a, b⟩ =>
    ⟨Prod.ext (finSuccMod_finPredMod a) rfl, Prod.ext (finPredMod_finSuccMod a) rfl⟩
  have hNS : ∀ y, stepN (stepS y) = y ∧ stepS (stepN y) = y := fun ⟨a, b⟩ =>
    ⟨Prod.ext rfl (finSuccMod_finPredMod b), Prod.ext rfl (finPredMod_finSuccMod b)⟩

  let W_E : (Fin N × Fin N → SU2) → Fin N × Fin N → SU2 := fun S r => L2 r * S (stepE r) * (R2 r)⁻¹
  let W_W : (Fin N × Fin N → SU2) → Fin N × Fin N → SU2 := fun S r => (L2 (stepW r))⁻¹ * S (stepW r) * R2 (stepW r)
  let W_N : (Fin N × Fin N → SU2) → Fin N × Fin N → SU2 := fun S r => L3 r * S (stepN r) * (R3 r)⁻¹
  let W_S : (Fin N × Fin N → SU2) → Fin N × Fin N → SU2 := fun S r => (L3 (stepS r))⁻¹ * S (stepS r) * R3 (stepS r)

  have hsum_red : ∀ S : Fin N × Fin N → SU2,
      (∑ y : Fin N × Fin N,
        ((1 - SU2.normTrace (S y * R2 y * (S (stepE y))⁻¹ * (L2 y)⁻¹)) +
         (1 - SU2.normTrace (S y * R3 y * (S (stepN y))⁻¹ * (L3 y)⁻¹)))) =
      ∑ r : { y : Fin N × Fin N // isRed y },
        ((1 - SU2.inner (S r.1) (W_E S r.1)) + (1 - SU2.inner (S r.1) (W_W S r.1)) +
         (1 - SU2.inner (S r.1) (W_N S r.1)) + (1 - SU2.inner (S r.1) (W_S S r.1))) := by
    intro S
    rw [Finset.sum_add_distrib]
    have hE_eq : ∀ r : Fin N × Fin N,
        SU2.normTrace (S r * R2 r * (S (stepE r))⁻¹ * (L2 r)⁻¹) = SU2.inner (S r) (W_E S r) := by
      intro r; rw [← SU2.normTrace_mul_inv]; dsimp only [W_E]
      congr 1; group
    have hW_eq : ∀ r : Fin N × Fin N,
        SU2.normTrace (S (stepW r) * R2 (stepW r) * (S r)⁻¹ * (L2 (stepW r))⁻¹) =
          SU2.inner (S r) (W_W S r) := by
      intro r
      rw [← SU2.normTrace_mul_inv, ← SU2.normTrace_inv, ← SU2.normTrace_conj (L2 (stepW r))⁻¹]
      dsimp only [W_W]; congr 1; group
    have hN_eq : ∀ r : Fin N × Fin N,
        SU2.normTrace (S r * R3 r * (S (stepN r))⁻¹ * (L3 r)⁻¹) = SU2.inner (S r) (W_N S r) := by
      intro r; rw [← SU2.normTrace_mul_inv]; dsimp only [W_N]
      congr 1; group
    have hS_eq : ∀ r : Fin N × Fin N,
        SU2.normTrace (S (stepS r) * R3 (stepS r) * (S r)⁻¹ * (L3 (stepS r))⁻¹) =
          SU2.inner (S r) (W_S S r) := by
      intro r
      rw [← SU2.normTrace_mul_inv, ← SU2.normTrace_inv, ← SU2.normTrace_conj (L3 (stepS r))⁻¹]
      dsimp only [W_S]; congr 1; group
    have hhoriz : (∑ y : Fin N × Fin N, (1 - SU2.normTrace (S y * R2 y * (S (stepE y))⁻¹ * (L2 y)⁻¹))) =
        ∑ r : { y : Fin N × Fin N // isRed y },
          ((1 - SU2.inner (S r.1) (W_E S r.1)) + (1 - SU2.inner (S r.1) (W_W S r.1))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isRed]
      have h1 : (∑ y ∈ Finset.univ.filter isRed, (1 - SU2.normTrace (S y * R2 y * (S (stepE y))⁻¹ * (L2 y)⁻¹))) =
          ∑ r : { y : Fin N × Fin N // isRed y }, (1 - SU2.inner (S r.1) (W_E S r.1)) := by
        rw [Finset.sum_subtype (Finset.univ.filter isRed) (p := isRed) (fun y => by simp)]
        refine Finset.sum_congr rfl fun r _ => by rw [hE_eq]
      have h2 : (∑ y ∈ Finset.univ.filter (fun y => ¬isRed y),
            (1 - SU2.normTrace (S y * R2 y * (S (stepE y))⁻¹ * (L2 y)⁻¹))) =
          ∑ r : { y : Fin N × Fin N // isRed y }, (1 - SU2.inner (S r.1) (W_W S r.1)) := by
        rw [Finset.sum_subtype (Finset.univ.filter (fun y => ¬isRed y)) (p := fun y => ¬isRed y) (fun y => by simp)]
        let eb : { y : Fin N × Fin N // ¬isRed y } ≃ { y : Fin N × Fin N // isRed y } :=
          { toFun := fun ⟨y, hy⟩ => ⟨stepE y, ((hred_flip y).1).mpr hy⟩
            invFun := fun ⟨r, hr⟩ => ⟨stepW r, fun h => (((hred_flip r).2.1).mp h) hr⟩
            left_inv := fun ⟨y, _⟩ => Subtype.ext (hEW y).2
            right_inv := fun ⟨r, _⟩ => Subtype.ext (hEW r).1 }
        refine Fintype.sum_equiv eb _ _ fun ⟨y, _⟩ => ?_
        simp only [eb, Equiv.coe_fn_mk]
        rw [← hW_eq (stepE y), (hEW y).2]
      rw [h1, h2, ← Finset.sum_add_distrib]
    have hvert : (∑ y : Fin N × Fin N, (1 - SU2.normTrace (S y * R3 y * (S (stepN y))⁻¹ * (L3 y)⁻¹))) =
        ∑ r : { y : Fin N × Fin N // isRed y },
          ((1 - SU2.inner (S r.1) (W_N S r.1)) + (1 - SU2.inner (S r.1) (W_S S r.1))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isRed]
      have h1 : (∑ y ∈ Finset.univ.filter isRed, (1 - SU2.normTrace (S y * R3 y * (S (stepN y))⁻¹ * (L3 y)⁻¹))) =
          ∑ r : { y : Fin N × Fin N // isRed y }, (1 - SU2.inner (S r.1) (W_N S r.1)) := by
        rw [Finset.sum_subtype (Finset.univ.filter isRed) (p := isRed) (fun y => by simp)]
        refine Finset.sum_congr rfl fun r _ => by rw [hN_eq]
      have h2 : (∑ y ∈ Finset.univ.filter (fun y => ¬isRed y),
            (1 - SU2.normTrace (S y * R3 y * (S (stepN y))⁻¹ * (L3 y)⁻¹))) =
          ∑ r : { y : Fin N × Fin N // isRed y }, (1 - SU2.inner (S r.1) (W_S S r.1)) := by
        rw [Finset.sum_subtype (Finset.univ.filter (fun y => ¬isRed y)) (p := fun y => ¬isRed y) (fun y => by simp)]
        let eb : { y : Fin N × Fin N // ¬isRed y } ≃ { y : Fin N × Fin N // isRed y } :=
          { toFun := fun ⟨y, hy⟩ => ⟨stepN y, ((hred_flip y).2.2.1).mpr hy⟩
            invFun := fun ⟨r, hr⟩ => ⟨stepS r, fun h => (((hred_flip r).2.2.2).mp h) hr⟩
            left_inv := fun ⟨y, _⟩ => Subtype.ext (hNS y).2
            right_inv := fun ⟨r, _⟩ => Subtype.ext (hNS r).1 }
        refine Fintype.sum_equiv eb _ _ fun ⟨y, _⟩ => ?_
        simp only [eb, Equiv.coe_fn_mk]
        rw [← hS_eq (stepN y), (hNS y).2]
      rw [h1, h2, ← Finset.sum_add_distrib]
    rw [hhoriz, hvert, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring

  let Sp := piSplitEquiv isRed
  have hmpSp := measurePreserving_piSplitEquiv isRed
  rw [← hmpSp.symm.integral_comp']
  let padB : ({ y : Fin N × Fin N // ¬isRed y } → SU2) → (Fin N × Fin N → SU2) :=
    fun B => Sp.symm (fun _ => 1, B)
  have hW_depB : ∀ (R_sp : { y : Fin N × Fin N // isRed y } → SU2)
      (B : { y : Fin N × Fin N // ¬isRed y } → SU2) (r : { y : Fin N × Fin N // isRed y }),
      W_E (Sp.symm (R_sp, B)) r.1 = W_E (padB B) r.1 ∧
      W_W (Sp.symm (R_sp, B)) r.1 = W_W (padB B) r.1 ∧
      W_N (Sp.symm (R_sp, B)) r.1 = W_N (padB B) r.1 ∧
      W_S (Sp.symm (R_sp, B)) r.1 = W_S (padB B) r.1 := by
    intro R_sp B ⟨r, hr⟩
    have hE : ¬isRed (stepE r) := fun h => (((hred_flip r).1).mp h) hr
    have hW : ¬isRed (stepW r) := fun h => (((hred_flip r).2.1).mp h) hr
    have hN : ¬isRed (stepN r) := fun h => (((hred_flip r).2.2.1).mp h) hr
    have hS : ¬isRed (stepS r) := fun h => (((hred_flip r).2.2.2).mp h) hr
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [W_E, W_W, W_N, W_S, padB, Sp, piSplitEquiv, hE, hW, hN, hS]
  have hcont_RB : Continuous (fun z : ({ y : Fin N × Fin N // isRed y } → SU2) ×
        ({ y : Fin N × Fin N // ¬isRed y } → SU2) =>
      Real.exp (-β * ∑ y : Fin N × Fin N,
        ((1 - SU2.normTrace (Sp.symm z y * R2 y * (Sp.symm z (stepE y))⁻¹ * (L2 y)⁻¹)) +
         (1 - SU2.normTrace (Sp.symm z y * R3 y * (Sp.symm z (stepN y))⁻¹ * (L3 y)⁻¹))))) := by
    have hSp_cont : ∀ y, Continuous (fun z : ({ y : Fin N × Fin N // isRed y } → SU2) ×
        ({ y : Fin N × Fin N // ¬isRed y } → SU2) => Sp.symm z y) := fun y => by
      by_cases hy : isRed y
      · have : (fun z : ({ y : Fin N × Fin N // isRed y } → SU2) ×
            ({ y : Fin N × Fin N // ¬isRed y } → SU2) => Sp.symm z y) =
            fun z => z.1 ⟨y, hy⟩ := funext fun ⟨R_sp, B⟩ => by simp [Sp, piSplitEquiv, hy]
        rw [this]; exact (continuous_apply _).comp continuous_fst
      · have : (fun z : ({ y : Fin N × Fin N // isRed y } → SU2) ×
            ({ y : Fin N × Fin N // ¬isRed y } → SU2) => Sp.symm z y) =
            fun z => z.2 ⟨y, hy⟩ := funext fun ⟨R_sp, B⟩ => by simp [Sp, piSplitEquiv, hy]
        rw [this]; exact (continuous_apply _).comp continuous_snd
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun y _ =>
      (continuous_const.sub (SU2.continuous_normTrace.comp
        ((((hSp_cont y).mul continuous_const).mul (ContinuousInv.continuous_inv.comp (hSp_cont (stepE y)))).mul continuous_const))).add
      (continuous_const.sub (SU2.continuous_normTrace.comp
        ((((hSp_cont y).mul continuous_const).mul (ContinuousInv.continuous_inv.comp (hSp_cont (stepN y)))).mul continuous_const)))))
  change (∫ z, Real.exp (-β * ∑ y : Fin N × Fin N,
        ((1 - SU2.normTrace (Sp.symm z y * R2 y * (Sp.symm z (stepE y))⁻¹ * (L2 y)⁻¹)) +
         (1 - SU2.normTrace (Sp.symm z y * R3 y * (Sp.symm z (stepN y))⁻¹ * (L3 y)⁻¹))))
      ∂(piHaar { y : Fin N × Fin N // isRed y }).prod (piHaar { y : Fin N × Fin N // ¬isRed y })) ≤ _
  rw [MeasureTheory.integral_prod_symm _
    (hcont_RB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]

  have hcard_red : Fintype.card { y : Fin N × Fin N // isRed y } = 2 * L ^ 2 := by
    let eRed : { y : Fin N × Fin N // isRed y } ≃ Bool × Fin L × Fin L :=
      { toFun := fun ⟨⟨a, b⟩, _⟩ =>
          (decide (a.val % 2 = 1), ⟨a.val / 2, by have := a.isLt; dsimp only [N] at *; omega⟩,
            ⟨b.val / 2, by have := b.isLt; dsimp only [N] at *; omega⟩)
        invFun := fun ⟨par, i, j⟩ =>
          ⟨(⟨2 * i.val + if par then 1 else 0, by have := i.isLt; dsimp only [N]; split_ifs <;> omega⟩,
            ⟨2 * j.val + if par then 1 else 0, by have := j.isLt; dsimp only [N]; split_ifs <;> omega⟩),
           by dsimp only [isRed]; split_ifs <;> omega⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ => by
          apply Subtype.ext; dsimp only [isRed] at h
          refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
          · by_cases ha : a.val % 2 = 1 <;> simp [ha] <;> omega
          · by_cases ha : a.val % 2 = 1 <;> simp [ha] <;> omega
        right_inv := by
          rintro ⟨par, i, j⟩
          cases par
          · refine Prod.ext (by simp) (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
          · refine Prod.ext (by simp) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
            · change (2 * i.val + 1) / 2 = i.val; omega
            · change (2 * j.val + 1) / 2 = j.val; omega }
    rw [Fintype.card_congr eRed, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring

  let r0 : Fin N × Fin N := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c1 : ℝ := redBlackDecCoupling β
  have hc1_nn : 0 ≤ c1 := redBlackDecCoupling_nonneg β
  let redBound : { y : Fin N × Fin N // isRed y } → ({ y : Fin N × Fin N // ¬isRed y } → SU2) → ℝ :=
    fun r B =>
      if r.1 = r0 then
        Real.exp (-(c1 / 2) * (1 - SU2.inner (W_E (padB B) r.1) (W_N (padB B) r.1)) -
          (c1 / 2) * (1 - SU2.inner (W_W (padB B) r.1) (W_S (padB B) r.1)))
      else
        Real.exp (-(c1 / 2) * (1 - SU2.inner (W_E (padB B) r.1) (W_W (padB B) r.1)) -
          (c1 / 2) * (1 - SU2.inner (W_N (padB B) r.1) (W_S (padB B) r.1)))
  have hinner_le : ∀ B : { y : Fin N × Fin N // ¬isRed y } → SU2,
      (∫ R_sp : { y : Fin N × Fin N // isRed y } → SU2,
        Real.exp (-β * ∑ y : Fin N × Fin N,
          ((1 - SU2.normTrace (Sp.symm (R_sp, B) y * R2 y * (Sp.symm (R_sp, B) (stepE y))⁻¹ * (L2 y)⁻¹)) +
           (1 - SU2.normTrace (Sp.symm (R_sp, B) y * R3 y * (Sp.symm (R_sp, B) (stepN y))⁻¹ * (L3 y)⁻¹))))
        ∂piHaar { y : Fin N × Fin N // isRed y }) ≤
      (su2DefI1 (4 * β)) ^ (2 * L ^ 2) * ∏ r : { y : Fin N × Fin N // isRed y }, redBound r B := by
    intro B
    let g_red : { y : Fin N × Fin N // isRed y } → SU2 → ℝ := fun r u =>
      Real.exp (-β * ((1 - SU2.inner u (W_E (padB B) r.1)) + (1 - SU2.inner u (W_W (padB B) r.1)) +
        (1 - SU2.inner u (W_N (padB B) r.1)) + (1 - SU2.inner u (W_S (padB B) r.1))))
    have hprod_eq : ∀ R_sp : { y : Fin N × Fin N // isRed y } → SU2,
        Real.exp (-β * ∑ y : Fin N × Fin N,
          ((1 - SU2.normTrace (Sp.symm (R_sp, B) y * R2 y * (Sp.symm (R_sp, B) (stepE y))⁻¹ * (L2 y)⁻¹)) +
           (1 - SU2.normTrace (Sp.symm (R_sp, B) y * R3 y * (Sp.symm (R_sp, B) (stepN y))⁻¹ * (L3 y)⁻¹)))) =
        ∏ r : { y : Fin N × Fin N // isRed y }, g_red r (R_sp r) := by
      intro R_sp
      rw [hsum_red, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hSr : Sp.symm (R_sp, B) r.1 = R_sp r := by simp [Sp, piSplitEquiv, r.2]
      have hd := hW_depB R_sp B r
      dsimp only [g_red]
      rw [hSr, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
    simp_rw [hprod_eq]
    have hg_cont : ∀ r, Continuous (g_red r) := fun r => by
      dsimp only [g_red]
      exact Real.continuous_exp.comp (continuous_const.mul
        ((((continuous_const.sub (SU2.continuous_inner.comp (continuous_id.prodMk continuous_const))).add
          (continuous_const.sub (SU2.continuous_inner.comp (continuous_id.prodMk continuous_const)))).add
          (continuous_const.sub (SU2.continuous_inner.comp (continuous_id.prodMk continuous_const)))).add
          (continuous_const.sub (SU2.continuous_inner.comp (continuous_id.prodMk continuous_const)))))
    change (∫ R_sp, ∏ r, g_red r (R_sp r) ∂links su2Haar { y : Fin N × Fin N // isRed y }) ≤ _
    rw [integral_links_prod su2Haar g_red hg_cont, ← hcard_red, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine prod_le_prod_real Finset.univ _ _
      (fun r _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun r _ => ?_
    dsimp only [g_red, redBound]
    by_cases hr0 : r.1 = r0
    · simp only [hr0, ↓reduceIte]
      exact su2_red_site_decimation_le hβ (W_E (padB B) r0) (W_W (padB B) r0) (W_N (padB B) r0) (W_S (padB B) r0)
    · simp only [hr0, ↓reduceIte]
      have hperm : ∀ u : SU2,
          (1 - SU2.inner u (W_E (padB B) r.1)) + (1 - SU2.inner u (W_W (padB B) r.1)) +
          (1 - SU2.inner u (W_N (padB B) r.1)) + (1 - SU2.inner u (W_S (padB B) r.1)) =
          (1 - SU2.inner u (W_E (padB B) r.1)) + (1 - SU2.inner u (W_N (padB B) r.1)) +
          (1 - SU2.inner u (W_W (padB B) r.1)) + (1 - SU2.inner u (W_S (padB B) r.1)) := fun _ => by ring
      simp_rw [hperm]
      exact su2_red_site_decimation_le hβ (W_E (padB B) r.1) (W_N (padB B) r.1) (W_W (padB B) r.1) (W_S (padB B) r.1)

  have hL2 : L * L = L ^ 2 := by ring
  have hL2_ge4 : 4 ≤ L ^ 2 := by nlinarith
  let blackIdx : Fin (2 * L ^ 2) → { y : Fin N × Fin N // ¬isRed y } := fun k =>
    if h : k.val < L ^ 2 then
      let idx := L ^ 2 - 1 - k.val
      let i := idx / L
      let j := idx % L
      ⟨(⟨2 * i + 1, by
          have hi : i < L := Nat.div_lt_of_lt_mul (by dsimp only [idx]; rw [hL2]; omega)
          dsimp only [N]; omega⟩,
        ⟨2 * j, by
          have hj : j < L := Nat.mod_lt _ (by omega)
          dsimp only [N]; omega⟩),
       by dsimp only [isRed]; omega⟩
    else
      let idx := k.val - L ^ 2
      let i := idx / L
      let j := idx % L
      ⟨(⟨2 * i, by
          have hi : i < L := Nat.div_lt_of_lt_mul (by have := k.isLt; dsimp only [idx]; rw [hL2]; omega)
          dsimp only [N]; omega⟩,
        ⟨2 * j + 1, by
          have hj : j < L := Nat.mod_lt _ (by omega)
          dsimp only [N]; omega⟩),
       by dsimp only [isRed]; omega⟩
  have hblackIdx_inj : Function.Injective blackIdx := by
    intro k1 k2 h
    have hval := congrArg Subtype.val h
    have hx := congrArg (fun p : Fin N × Fin N => p.1.val) hval
    have hy := congrArg (fun p : Fin N × Fin N => p.2.val) hval
    by_cases h1 : k1.val < L ^ 2 <;> by_cases h2 : k2.val < L ^ 2
    · simp only [blackIdx, h1, h2, ↓reduceDIte] at hx hy
      have hd1 : (L ^ 2 - 1 - k1.val) / L = (L ^ 2 - 1 - k2.val) / L := by omega
      have hm1 : (L ^ 2 - 1 - k1.val) % L = (L ^ 2 - 1 - k2.val) % L := by omega
      have heq1 : L ^ 2 - 1 - k1.val = L ^ 2 - 1 - k2.val := by
        rw [← Nat.div_add_mod (L ^ 2 - 1 - k1.val) L, ← Nat.div_add_mod (L ^ 2 - 1 - k2.val) L, hd1, hm1]
      exact Fin.ext (by omega)
    · simp only [blackIdx, h1, h2, ↓reduceDIte] at hx; omega
    · simp only [blackIdx, h1, h2, ↓reduceDIte] at hx; omega
    · simp only [blackIdx, h1, h2, ↓reduceDIte] at hx hy
      have hd1 : (k1.val - L ^ 2) / L = (k2.val - L ^ 2) / L := by omega
      have hm1 : (k1.val - L ^ 2) % L = (k2.val - L ^ 2) % L := by omega
      have heq1 : k1.val - L ^ 2 = k2.val - L ^ 2 := by
        rw [← Nat.div_add_mod (k1.val - L ^ 2) L, ← Nat.div_add_mod (k2.val - L ^ 2) L, hd1, hm1]
      exact Fin.ext (by omega)
  let eTree : Fin (2 * L ^ 2 - 1) ↪ { y : Fin N × Fin N // ¬isRed y } :=
    ⟨fun k => blackIdx ⟨k.val, by have := k.isLt; omega⟩,
     fun k1 k2 h => Fin.ext (congrArg (Fin.val : Fin (2 * L ^ 2) → ℕ) (hblackIdx_inj h))⟩
  have hL_corner : L * (L - 1) + (L - 1) = L ^ 2 - 1 := by
    zify [show 1 ≤ L by omega, show 1 ≤ L ^ 2 by omega]; linarith
  let parIdx : Fin (2 * L ^ 2 - 1) → Fin (2 * L ^ 2) := fun k =>
    if h : k.val < L ^ 2 then
      let idx := L ^ 2 - 1 - k.val
      if idx % L > 0 then ⟨k.val + 1, by omega⟩
      else if hq : idx / L > 0 then ⟨k.val + L, by
        have hdiv : L * (idx / L) + idx % L = idx := Nat.div_add_mod idx L
        have hmul : L * 1 ≤ L * (idx / L) := Nat.mul_le_mul_left L (by omega)
        have : L ≤ idx := by omega
        dsimp only [idx] at this; omega⟩
      else ⟨L ^ 2, by omega⟩
    else
      let idx := k.val - L ^ 2
      if hj : idx % L + 1 < L then ⟨k.val + 1, by have := k.isLt; omega⟩
      else ⟨k.val + L, by
        have hlt := k.isLt
        have hdiv : L * (idx / L) + idx % L = idx := Nat.div_add_mod idx L
        have hrem : idx % L = L - 1 := by
          have := Nat.mod_lt idx (by omega : 0 < L); dsimp only [idx] at *; omega
        have hi : idx / L + 1 < L := by
          by_contra hge
          have hmul : L * (L - 1) ≤ L * (idx / L) := Nat.mul_le_mul_left L (by omega)
          dsimp only [idx] at *; omega
        have hmul2 : L * (idx / L + 1) ≤ L * (L - 1) := Nat.mul_le_mul_left L (by omega)
        have h4 : L * (idx / L + 1) = L * (idx / L) + L := by ring
        dsimp only [idx] at *; omega⟩
  have hpar_gt : ∀ k : Fin (2 * L ^ 2 - 1), k.val < (parIdx k).val := by
    intro k; dsimp only [parIdx]
    split_ifs <;> dsimp only <;> omega
  let rMid : Fin (2 * L ^ 2 - 1) → { y : Fin N × Fin N // isRed y } := fun k =>
    if h : k.val < L ^ 2 then
      let idx := L ^ 2 - 1 - k.val
      let i := idx / L; let j := idx % L
      if hj : j > 0 then
        ⟨(⟨2 * i + 1, by have : i < L := Nat.div_lt_of_lt_mul (by dsimp only [idx]; rw [hL2]; omega); dsimp only [N]; omega⟩,
          ⟨2 * j - 1, by have : j < L := Nat.mod_lt _ (by omega); dsimp only [N]; omega⟩),
         by dsimp only [isRed]; omega⟩
      else if hi : i > 0 then
        ⟨(⟨2 * i, by have : i < L := Nat.div_lt_of_lt_mul (by dsimp only [idx]; rw [hL2]; omega); dsimp only [N]; omega⟩,
          ⟨0, by omega⟩),
         by dsimp only [isRed]; omega⟩
      else ⟨r0, by dsimp only [isRed, r0]⟩
    else
      let idx := k.val - L ^ 2
      let i := idx / L; let j := idx % L
      if hj : j + 1 < L then
        ⟨(⟨2 * i, by have : i < L := Nat.div_lt_of_lt_mul (by have := k.isLt; dsimp only [idx]; rw [hL2]; omega); dsimp only [N]; omega⟩,
          ⟨2 * j + 2, by dsimp only [N]; omega⟩),
         by dsimp only [isRed]; omega⟩
      else
        ⟨(⟨2 * i + 1, by
            have hlt := k.isLt; have hdiv : L * i + j = idx := Nat.div_add_mod idx L
            have hrem : j = L - 1 := by have := Nat.mod_lt idx (by omega : 0 < L); dsimp only [j, idx] at *; omega
            have hi : i + 1 < L := by
              by_contra hge
              have hmul : L * (L - 1) ≤ L * i := Nat.mul_le_mul_left L (by omega)
              dsimp only [idx] at *; omega
            dsimp only [N]; omega⟩,
          ⟨2 * L - 1, by dsimp only [N]; omega⟩),
         by dsimp only [isRed]; omega⟩
  let bSel : Fin (2 * L ^ 2 - 1) → Bool := fun k =>
    if h : k.val < L ^ 2 then
      let idx := L ^ 2 - 1 - k.val
      if idx % L > 0 then true else false
    else
      let idx := k.val - L ^ 2
      if idx % L + 1 < L then true else false

  have hmid_inj : Function.Injective (fun k : Fin (2 * L ^ 2 - 1) => (rMid k, bSel k)) := by
    intro k1 k2 heq
    have hrv := congrArg (fun p => p.1.1) heq
    have hx := congrArg (fun p : Fin N × Fin N => p.1.val) hrv
    have hy := congrArg (fun p : Fin N × Fin N => p.2.val) hrv
    have hb := congrArg Prod.snd heq
    have hlt1 := k1.isLt; have hlt2 := k2.isLt
    by_cases h1 : k1.val < L ^ 2 <;> by_cases h2 : k2.val < L ^ 2
    · by_cases hj1 : (L ^ 2 - 1 - k1.val) % L > 0 <;> by_cases hj2 : (L ^ 2 - 1 - k2.val) % L > 0
      · simp only [rMid, h1, h2, hj1, hj2, ↓reduceDIte] at hx hy
        have hd : (L ^ 2 - 1 - k1.val) / L = (L ^ 2 - 1 - k2.val) / L := by omega
        have hm : (L ^ 2 - 1 - k1.val) % L = (L ^ 2 - 1 - k2.val) % L := by omega
        have : L ^ 2 - 1 - k1.val = L ^ 2 - 1 - k2.val := by
          rw [← Nat.div_add_mod (L ^ 2 - 1 - k1.val) L, ← Nat.div_add_mod (L ^ 2 - 1 - k2.val) L, hd, hm]
        exact Fin.ext (by omega)
      · simp only [bSel, h1, h2, hj1, hj2, ↓reduceDIte, ↓reduceIte, Bool.true_eq_false] at hb
      · simp only [bSel, h1, h2, hj1, hj2, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true] at hb
      · by_cases hi1 : (L ^ 2 - 1 - k1.val) / L > 0 <;> by_cases hi2 : (L ^ 2 - 1 - k2.val) / L > 0
        · simp only [rMid, h1, h2, hj1, hj2, hi1, hi2, ↓reduceDIte] at hx
          have hd : (L ^ 2 - 1 - k1.val) / L = (L ^ 2 - 1 - k2.val) / L := by omega
          have hm : (L ^ 2 - 1 - k1.val) % L = (L ^ 2 - 1 - k2.val) % L := by omega
          have : L ^ 2 - 1 - k1.val = L ^ 2 - 1 - k2.val := by
            rw [← Nat.div_add_mod (L ^ 2 - 1 - k1.val) L, ← Nat.div_add_mod (L ^ 2 - 1 - k2.val) L, hd, hm]
          exact Fin.ext (by omega)
        · simp only [rMid, r0, h1, h2, hj1, hj2, hi1, hi2, ↓reduceDIte] at hx; omega
        · simp only [rMid, r0, h1, h2, hj1, hj2, hi1, hi2, ↓reduceDIte] at hx; omega
        · have hq1 : (L ^ 2 - 1 - k1.val) / L = 0 := Nat.eq_zero_of_not_pos hi1
          have hr1 : (L ^ 2 - 1 - k1.val) % L = 0 := Nat.eq_zero_of_not_pos hj1
          have hq2 : (L ^ 2 - 1 - k2.val) / L = 0 := Nat.eq_zero_of_not_pos hi2
          have hr2 : (L ^ 2 - 1 - k2.val) % L = 0 := Nat.eq_zero_of_not_pos hj2
          have hidx1 : L ^ 2 - 1 - k1.val = 0 := by
            rw [← Nat.div_add_mod (L ^ 2 - 1 - k1.val) L, hq1, hr1]; simp
          have hidx2 : L ^ 2 - 1 - k2.val = 0 := by
            rw [← Nat.div_add_mod (L ^ 2 - 1 - k2.val) L, hq2, hr2]; simp
          exact Fin.ext (by omega)
    · by_cases hj1 : (L ^ 2 - 1 - k1.val) % L > 0 <;> by_cases hj2 : (k2.val - L ^ 2) % L + 1 < L
      · simp only [rMid, h1, h2, hj1, hj2, ↓reduceDIte] at hx; omega
      · simp only [bSel, h1, h2, hj1, hj2, ↓reduceDIte, ↓reduceIte, Bool.true_eq_false] at hb
      · simp only [bSel, h1, h2, hj1, hj2, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true] at hb
      · by_cases hi1 : (L ^ 2 - 1 - k1.val) / L > 0
        · simp only [rMid, h1, h2, hj1, hj2, hi1, ↓reduceDIte] at hx; omega
        · simp only [rMid, r0, h1, h2, hj1, hj2, hi1, ↓reduceDIte] at hx; omega
    · by_cases hj1 : (k1.val - L ^ 2) % L + 1 < L <;> by_cases hj2 : (L ^ 2 - 1 - k2.val) % L > 0
      · simp only [rMid, h1, h2, hj1, hj2, ↓reduceDIte] at hx; omega
      · simp only [bSel, h1, h2, hj1, hj2, ↓reduceDIte, ↓reduceIte, Bool.true_eq_false] at hb
      · simp only [bSel, h1, h2, hj1, hj2, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true] at hb
      · by_cases hi2 : (L ^ 2 - 1 - k2.val) / L > 0
        · simp only [rMid, h1, h2, hj1, hj2, hi2, ↓reduceDIte] at hx; omega
        · simp only [rMid, r0, h1, h2, hj1, hj2, hi2, ↓reduceDIte] at hx; omega
    · by_cases hj1 : (k1.val - L ^ 2) % L + 1 < L <;> by_cases hj2 : (k2.val - L ^ 2) % L + 1 < L
      · simp only [rMid, h1, h2, hj1, hj2, ↓reduceDIte] at hx hy
        have hd : (k1.val - L ^ 2) / L = (k2.val - L ^ 2) / L := by omega
        have hm : (k1.val - L ^ 2) % L = (k2.val - L ^ 2) % L := by omega
        have : k1.val - L ^ 2 = k2.val - L ^ 2 := by
          rw [← Nat.div_add_mod (k1.val - L ^ 2) L, ← Nat.div_add_mod (k2.val - L ^ 2) L, hd, hm]
        exact Fin.ext (by omega)
      · simp only [bSel, h1, h2, hj1, hj2, ↓reduceDIte, ↓reduceIte, Bool.true_eq_false] at hb
      · simp only [bSel, h1, h2, hj1, hj2, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true] at hb
      · simp only [rMid, h1, h2, hj1, hj2, ↓reduceDIte] at hx
        have hd : (k1.val - L ^ 2) / L = (k2.val - L ^ 2) / L := by omega
        have hrem1 : (k1.val - L ^ 2) % L = L - 1 := by have := Nat.mod_lt (k1.val - L ^ 2) (by omega : 0 < L); omega
        have hrem2 : (k2.val - L ^ 2) % L = L - 1 := by have := Nat.mod_lt (k2.val - L ^ 2) (by omega : 0 < L); omega
        have : k1.val - L ^ 2 = k2.val - L ^ 2 := by
          rw [← Nat.div_add_mod (k1.val - L ^ 2) L, ← Nat.div_add_mod (k2.val - L ^ 2) L, hd, hrem1, hrem2]
        exact Fin.ext (by omega)

  let bondInner : { y : Fin N × Fin N // isRed y } → Bool → ({ y : Fin N × Fin N // ¬isRed y } → SU2) → ℝ :=
    fun r b B =>
      if r.1 = r0 then
        if b then SU2.inner (W_W (padB B) r.1) (W_S (padB B) r.1)
        else SU2.inner (W_E (padB B) r.1) (W_N (padB B) r.1)
      else
        if b then SU2.inner (W_N (padB B) r.1) (W_S (padB B) r.1)
        else SU2.inner (W_E (padB B) r.1) (W_W (padB B) r.1)
  have hredBound_eq : ∀ r B,
      redBound r B =
        Real.exp (-(c1 / 2) * (1 - bondInner r false B)) *
        Real.exp (-(c1 / 2) * (1 - bondInner r true B)) := by
    intro r B
    dsimp only [redBound, bondInner]
    by_cases hr0 : r.1 = r0 <;> simp only [hr0, ↓reduceIte, Bool.false_eq_true, ← Real.exp_add] <;>
      congr 1 <;> ring
  have hprod_redBound_le : ∀ B : { y : Fin N × Fin N // ¬isRed y } → SU2,
      (∏ r : { y : Fin N × Fin N // isRed y }, redBound r B) ≤
      Real.exp (-(c1 / 2) * ∑ k : Fin (2 * L ^ 2 - 1), (1 - bondInner (rMid k) (bSel k) B)) := by
    intro B
    simp_rw [hredBound_eq]
    have hpair_prod : (∏ r : { y : Fin N × Fin N // isRed y },
          Real.exp (-(c1 / 2) * (1 - bondInner r false B)) *
          Real.exp (-(c1 / 2) * (1 - bondInner r true B))) =
        ∏ p : { y : Fin N × Fin N // isRed y } × Bool,
          Real.exp (-(c1 / 2) * (1 - bondInner p.1 p.2 B)) := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun r _ => by rw [Fintype.prod_bool, mul_comm]
    rw [hpair_prod, Finset.mul_sum, Real.exp_sum]
    let img : Finset ({ y : Fin N × Fin N // isRed y } × Bool) :=
      Finset.univ.image (fun k : Fin (2 * L ^ 2 - 1) => (rMid k, bSel k))
    have hsplit_img : (∏ p : { y : Fin N × Fin N // isRed y } × Bool,
          Real.exp (-(c1 / 2) * (1 - bondInner p.1 p.2 B))) =
        (∏ p ∈ img, Real.exp (-(c1 / 2) * (1 - bondInner p.1 p.2 B))) *
        (∏ p ∈ Finset.univ \ img, Real.exp (-(c1 / 2) * (1 - bondInner p.1 p.2 B))) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [hsplit_img]
    have hrest_le : (∏ p ∈ Finset.univ \ img, Real.exp (-(c1 / 2) * (1 - bondInner p.1 p.2 B))) ≤ 1 := by
      refine prod_le_one_real _ _ (fun _ _ => (Real.exp_pos _).le) fun p _ => ?_
      rw [Real.exp_le_one_iff]
      have hbi_le : bondInner p.1 p.2 B ≤ 1 := by
        have hle1 : ∀ a b : SU2, SU2.inner a b ≤ 1 := fun a b => by
          have ha := a.2; have hb := b.2; unfold SU2.inner
          nlinarith [sq_nonneg (a.1 0 - b.1 0), sq_nonneg (a.1 1 - b.1 1),
            sq_nonneg (a.1 2 - b.1 2), sq_nonneg (a.1 3 - b.1 3)]
        dsimp only [bondInner]; split_ifs <;> exact hle1 _ _
      nlinarith
    have himg_eq : (∏ p ∈ img, Real.exp (-(c1 / 2) * (1 - bondInner p.1 p.2 B))) =
        ∏ k : Fin (2 * L ^ 2 - 1), Real.exp (-(c1 / 2) * (1 - bondInner (rMid k) (bSel k) B)) := by
      dsimp only [img]
      rw [Finset.prod_image (fun a _ b _ h => hmid_inj h)]
    rw [himg_eq]
    have hpos : 0 ≤ ∏ k : Fin (2 * L ^ 2 - 1), Real.exp (-(c1 / 2) * (1 - bondInner (rMid k) (bSel k) B)) :=
      Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    nlinarith

  have hinner_to_tr : ∀ a1 g1 b1 a2 g2 b2 : SU2,
      SU2.inner (a1 * g1 * b1) (a2 * g2 * b2) =
        SU2.normTrace (g1 * (b1 * b2⁻¹ * g2⁻¹ * a2⁻¹ * a1)) := by
    intro a1 g1 b1 a2 g2 b2
    rw [← SU2.normTrace_mul_inv, ← SU2.normTrace_conj a1⁻¹]
    congr 1; group
  have hinner_to_tr_symm : ∀ a1 g1 b1 a2 g2 b2 : SU2,
      SU2.inner (a2 * g2 * b2) (a1 * g1 * b1) =
        SU2.normTrace (g1 * (b1 * b2⁻¹ * g2⁻¹ * a2⁻¹ * a1)) := by
    intro a1 g1 b1 a2 g2 b2
    have hcomm : SU2.inner (a2 * g2 * b2) (a1 * g1 * b1) = SU2.inner (a1 * g1 * b1) (a2 * g2 * b2) := by
      unfold SU2.inner; ring
    rw [hcomm, hinner_to_tr]

  let fTree : Fin (2 * L ^ 2 - 1) → ({ y : Fin N × Fin N // ¬isRed y } → SU2) → SU2 := fun k B =>
    let r := (rMid k).1
    let gPar := B (blackIdx (parIdx k))
    if h : k.val < L ^ 2 then
      let idx := L ^ 2 - 1 - k.val
      if idx % L > 0 then

        (R3 r)⁻¹ * (R3 (stepS r))⁻¹ * gPar⁻¹ * L3 (stepS r) * L3 r
      else if idx / L > 0 then

        (R2 r)⁻¹ * (R2 (stepW r))⁻¹ * gPar⁻¹ * L2 (stepW r) * L2 r
      else

        (R2 r0)⁻¹ * R3 r0 * gPar⁻¹ * (L3 r0)⁻¹ * L2 r0
    else
      let idx := k.val - L ^ 2
      if idx % L + 1 < L then

        R3 (stepS r) * R3 r * gPar⁻¹ * (L3 r)⁻¹ * (L3 (stepS r))⁻¹
      else

        R2 (stepW r) * R2 r * gPar⁻¹ * (L2 r)⁻¹ * (L2 (stepW r))⁻¹
  have hbond_eq_fTree : ∀ (k : Fin (2 * L ^ 2 - 1)) (B : { y : Fin N × Fin N // ¬isRed y } → SU2),
      bondInner (rMid k) (bSel k) B = SU2.normTrace (B (eTree k) * fTree k B) := by
    intro k B
    have hlt := k.isLt
    have hpad_get : ∀ y : { y : Fin N × Fin N // ¬isRed y }, padB B y.1 = B y := fun y => by
      simp [padB, Sp, piSplitEquiv, y.2]
    have hsucc_lt : ∀ (a : ℕ) (ha : a + 1 < N), finSuccMod (⟨a, by omega⟩ : Fin N) = ⟨a + 1, ha⟩ := by
      intro a ha; apply Fin.ext; change (a + 1) % N = a + 1; exact Nat.mod_eq_of_lt ha
    have hpred_pos : ∀ (a : ℕ) (h0 : 0 < a) (ha : a < N),
        finPredMod (⟨a, ha⟩ : Fin N) = ⟨a - 1, by omega⟩ := by
      intro a h0 ha; apply Fin.ext
      change (a + N - 1) % N = a - 1
      have h1 : a + N - 1 = (a - 1) + 1 * N := by omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    by_cases h1 : k.val < L ^ 2
    · have hi_lt : (L ^ 2 - 1 - k.val) / L < L := Nat.div_lt_of_lt_mul (by rw [hL2]; omega)
      have hj_lt : (L ^ 2 - 1 - k.val) % L < L := Nat.mod_lt _ (by omega)
      by_cases hj : (L ^ 2 - 1 - k.val) % L > 0
      ·
        have hrne : (rMid k).1 ≠ r0 := by
          intro heq
          have hx := congrArg (fun p : Fin N × Fin N => p.1.val) heq
          simp only [rMid, r0, h1, hj, ↓reduceDIte] at hx; omega
        have hstepN : stepN (rMid k).1 = (eTree k).1 := by
          simp only [rMid, eTree, Function.Embedding.coeFn_mk, blackIdx, h1, hj, ↓reduceDIte, stepN]
          refine Prod.ext rfl ?_
          rw [hsucc_lt (2 * ((L ^ 2 - 1 - k.val) % L) - 1) (by dsimp only [N]; omega)]
          exact Fin.ext (by dsimp only; omega)
        have hstepS : stepS (rMid k).1 = (blackIdx (parIdx k)).1 := by
          have hdiv := Nat.div_add_mod (L ^ 2 - 1 - k.val) L
          have hk1 : k.val + 1 < L ^ 2 := by omega
          have hidx1 : L ^ 2 - 1 - (k.val + 1) = (L ^ 2 - 1 - k.val) - 1 := by omega
          have hd1 : ((L ^ 2 - 1 - k.val) - 1) / L = (L ^ 2 - 1 - k.val) / L := by
            have : (L ^ 2 - 1 - k.val) - 1 = ((L ^ 2 - 1 - k.val) % L - 1) + L * ((L ^ 2 - 1 - k.val) / L) := by omega
            rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          have hm1 : ((L ^ 2 - 1 - k.val) - 1) % L = (L ^ 2 - 1 - k.val) % L - 1 := by
            have : (L ^ 2 - 1 - k.val) - 1 = ((L ^ 2 - 1 - k.val) % L - 1) + L * ((L ^ 2 - 1 - k.val) / L) := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          simp only [rMid, parIdx, blackIdx, h1, hj, hk1, ↓reduceDIte, ↓reduceIte, stepS]
          refine Prod.ext (Fin.ext ?_) ?_
          · change 2 * ((L ^ 2 - 1 - k.val) / L) + 1 = 2 * ((L ^ 2 - 1 - (k.val + 1)) / L) + 1; rw [hidx1, hd1]
          · rw [hpred_pos (2 * ((L ^ 2 - 1 - k.val) % L) - 1) (by omega) (by dsimp only [N]; omega)]
            apply Fin.ext; change 2 * ((L ^ 2 - 1 - k.val) % L) - 1 - 1 = 2 * ((L ^ 2 - 1 - (k.val + 1)) % L)
            rw [hidx1, hm1]; omega
        have hbs : bSel k = true := by simp [bSel, h1, hj]
        dsimp only [bondInner, fTree]
        simp only [hrne, hbs, h1, hj, ↓reduceDIte, ↓reduceIte]
        dsimp only [W_N, W_S]
        rw [hstepN, hstepS, hpad_get (eTree k), hpad_get (blackIdx (parIdx k)), hinner_to_tr]
        congr 2; group
      · by_cases hi : (L ^ 2 - 1 - k.val) / L > 0
        ·
          have hrne : (rMid k).1 ≠ r0 := by
            intro heq
            have hx := congrArg (fun p : Fin N × Fin N => p.1.val) heq
            simp only [rMid, r0, h1, hj, hi, ↓reduceDIte] at hx; omega
          have hstepE : stepE (rMid k).1 = (eTree k).1 := by
            simp only [rMid, eTree, Function.Embedding.coeFn_mk, blackIdx, h1, hj, hi, ↓reduceDIte, stepE]
            refine Prod.ext ?_ (Fin.ext (by change 0 = 2 * ((L ^ 2 - 1 - k.val) % L); omega))
            rw [hsucc_lt (2 * ((L ^ 2 - 1 - k.val) / L)) (by dsimp only [N]; omega)]
          have hstepW : stepW (rMid k).1 = (blackIdx (parIdx k)).1 := by
            have hdiv := Nat.div_add_mod (L ^ 2 - 1 - k.val) L
            have hidx_eq : L ^ 2 - 1 - k.val = L * ((L ^ 2 - 1 - k.val) / L) := by omega
            have hmul : L * 1 ≤ L * ((L ^ 2 - 1 - k.val) / L) := Nat.mul_le_mul_left L (by omega)
            have hkL : k.val + L < L ^ 2 := by omega
            have hidxL : L ^ 2 - 1 - (k.val + L) = L * ((L ^ 2 - 1 - k.val) / L - 1) := by
              have : L * ((L ^ 2 - 1 - k.val) / L - 1) + L = L * ((L ^ 2 - 1 - k.val) / L) := by
                zify [show 1 ≤ (L ^ 2 - 1 - k.val) / L by omega]; ring
              omega
            have hdL : (L ^ 2 - 1 - (k.val + L)) / L = (L ^ 2 - 1 - k.val) / L - 1 := by
              rw [hidxL, Nat.mul_div_cancel_left _ (by omega)]
            have hmL : (L ^ 2 - 1 - (k.val + L)) % L = 0 := by
              rw [hidxL, Nat.mul_mod_right]
            simp only [rMid, parIdx, blackIdx, h1, hj, hi, hkL, ↓reduceDIte, ↓reduceIte, stepW]
            refine Prod.ext ?_ (Fin.ext (by change 0 = 2 * ((L ^ 2 - 1 - (k.val + L)) % L); rw [hmL]))
            rw [hpred_pos (2 * ((L ^ 2 - 1 - k.val) / L)) (by omega) (by dsimp only [N]; omega)]
            apply Fin.ext; change 2 * ((L ^ 2 - 1 - k.val) / L) - 1 = 2 * ((L ^ 2 - 1 - (k.val + L)) / L) + 1
            rw [hdL]; omega
          have hbs : bSel k = false := by simp [bSel, h1, hj]
          dsimp only [bondInner, fTree]
          simp only [hrne, hbs, h1, hj, hi, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
          dsimp only [W_E, W_W]
          rw [hstepE, hstepW, hpad_get (eTree k), hpad_get (blackIdx (parIdx k)), hinner_to_tr]
          congr 2; group
        ·
          have hr_eq : (rMid k).1 = r0 := by simp only [rMid, h1, hj, hi, ↓reduceDIte]
          have hstepE : stepE r0 = (eTree k).1 := by
            simp only [r0, eTree, Function.Embedding.coeFn_mk, blackIdx, h1, ↓reduceDIte, stepE]
            refine Prod.ext ?_ (Fin.ext (by change 0 = 2 * ((L ^ 2 - 1 - k.val) % L); omega))
            rw [hsucc_lt 0 (by omega)]
            exact Fin.ext (by change 1 = 2 * ((L ^ 2 - 1 - k.val) / L) + 1; omega)
          have hstepN : stepN r0 = (blackIdx (parIdx k)).1 := by
            have hnlt : ¬(L ^ 2 < L ^ 2) := Nat.lt_irrefl _
            simp only [r0, parIdx, blackIdx, h1, hj, hi, hnlt, ↓reduceDIte, ↓reduceIte, stepN]
            refine Prod.ext (Fin.ext (by change 0 = 2 * ((L ^ 2 - L ^ 2) / L); simp)) ?_
            rw [hsucc_lt 0 (by omega)]
            exact Fin.ext (by change 1 = 2 * ((L ^ 2 - L ^ 2) % L) + 1; simp)
          have hbs : bSel k = false := by simp [bSel, h1, hj]
          dsimp only [bondInner, fTree]
          simp only [hr_eq, hbs, h1, hj, hi, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
          dsimp only [W_E, W_N]
          rw [hstepE, hstepN, hpad_get (eTree k), hpad_get (blackIdx (parIdx k)), hinner_to_tr]
          congr 2; group
    · have hi_lt : (k.val - L ^ 2) / L < L := Nat.div_lt_of_lt_mul (by rw [hL2]; omega)
      have hj_lt : (k.val - L ^ 2) % L < L := Nat.mod_lt _ (by omega)
      by_cases hj : (k.val - L ^ 2) % L + 1 < L
      ·
        have hrne : (rMid k).1 ≠ r0 := by
          intro heq
          have hy := congrArg (fun p : Fin N × Fin N => p.2.val) heq
          simp only [rMid, r0, h1, hj, ↓reduceDIte] at hy; omega
        have hstepS : stepS (rMid k).1 = (eTree k).1 := by
          simp only [rMid, eTree, Function.Embedding.coeFn_mk, blackIdx, h1, hj, ↓reduceDIte, stepS]
          refine Prod.ext rfl ?_
          rw [hpred_pos (2 * ((k.val - L ^ 2) % L) + 2) (by omega) (by dsimp only [N]; omega)]
          exact Fin.ext (by dsimp only; omega)
        have hstepN : stepN (rMid k).1 = (blackIdx (parIdx k)).1 := by
          have hn1 : ¬(k.val + 1 < L ^ 2) := by omega
          have hdiv := Nat.div_add_mod (k.val - L ^ 2) L
          have hidx1 : k.val + 1 - L ^ 2 = (k.val - L ^ 2) + 1 := by omega
          have hd1 : ((k.val - L ^ 2) + 1) / L = (k.val - L ^ 2) / L := by
            have : (k.val - L ^ 2) + 1 = ((k.val - L ^ 2) % L + 1) + L * ((k.val - L ^ 2) / L) := by omega
            rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          have hm1 : ((k.val - L ^ 2) + 1) % L = (k.val - L ^ 2) % L + 1 := by
            have : (k.val - L ^ 2) + 1 = ((k.val - L ^ 2) % L + 1) + L * ((k.val - L ^ 2) / L) := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          simp only [rMid, parIdx, blackIdx, h1, hj, hn1, ↓reduceDIte, stepN]
          refine Prod.ext (Fin.ext ?_) ?_
          · change 2 * ((k.val - L ^ 2) / L) = 2 * ((k.val + 1 - L ^ 2) / L); rw [hidx1, hd1]
          · rw [hsucc_lt (2 * ((k.val - L ^ 2) % L) + 2) (by dsimp only [N]; omega)]
            apply Fin.ext; change 2 * ((k.val - L ^ 2) % L) + 2 + 1 = 2 * ((k.val + 1 - L ^ 2) % L) + 1
            rw [hidx1, hm1]; omega
        have hbs : bSel k = true := by simp [bSel, h1, hj]
        dsimp only [bondInner, fTree]
        simp only [hrne, hbs, h1, hj, ↓reduceDIte, ↓reduceIte]
        dsimp only [W_N, W_S]
        rw [hstepS, hstepN, hpad_get (eTree k), hpad_get (blackIdx (parIdx k)), hinner_to_tr_symm]
        congr 2; group
      ·
        have hrem : (k.val - L ^ 2) % L = L - 1 := by omega
        have hdiv := Nat.div_add_mod (k.val - L ^ 2) L
        have hi1 : (k.val - L ^ 2) / L + 1 < L := by
          by_contra hge
          have hmul : L * (L - 1) ≤ L * ((k.val - L ^ 2) / L) := Nat.mul_le_mul_left L (by omega)
          omega
        have hrne : (rMid k).1 ≠ r0 := by
          intro heq
          have hx := congrArg (fun p : Fin N × Fin N => p.1.val) heq
          simp only [rMid, r0, h1, hj, ↓reduceDIte] at hx; omega
        have hstepW : stepW (rMid k).1 = (eTree k).1 := by
          simp only [rMid, eTree, Function.Embedding.coeFn_mk, blackIdx, h1, hj, ↓reduceDIte, stepW]
          refine Prod.ext ?_ (Fin.ext (by change 2 * L - 1 = 2 * ((k.val - L ^ 2) % L) + 1; omega))
          rw [hpred_pos (2 * ((k.val - L ^ 2) / L) + 1) (by omega) (by dsimp only [N]; omega)]
          exact Fin.ext (by dsimp only; omega)
        have hstepE : stepE (rMid k).1 = (blackIdx (parIdx k)).1 := by
          have hnL : ¬(k.val + L < L ^ 2) := by omega
          have hidxL : k.val + L - L ^ 2 = (L - 1) + L * ((k.val - L ^ 2) / L + 1) := by
            have : L * ((k.val - L ^ 2) / L + 1) = L * ((k.val - L ^ 2) / L) + L := by ring
            omega
          have hdL : (k.val + L - L ^ 2) / L = (k.val - L ^ 2) / L + 1 := by
            rw [hidxL, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
          have hmL : (k.val + L - L ^ 2) % L = L - 1 := by
            rw [hidxL, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          simp only [rMid, parIdx, blackIdx, h1, hj, hnL, ↓reduceDIte, stepE]
          refine Prod.ext ?_ (Fin.ext (by change 2 * L - 1 = 2 * ((k.val + L - L ^ 2) % L) + 1; rw [hmL]; omega))
          rw [hsucc_lt (2 * ((k.val - L ^ 2) / L) + 1) (by dsimp only [N]; omega)]
          apply Fin.ext; change 2 * ((k.val - L ^ 2) / L) + 1 + 1 = 2 * ((k.val + L - L ^ 2) / L)
          rw [hdL]; omega
        have hbs : bSel k = false := by simp [bSel, h1, hj]
        dsimp only [bondInner, fTree]
        simp only [hrne, hbs, h1, hj, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
        dsimp only [W_E, W_W]
        rw [hstepW, hstepE, hpad_get (eTree k), hpad_get (blackIdx (parIdx k)), hinner_to_tr_symm]
        congr 2; group
  have hfTree_cont : ∀ k, Continuous (fTree k) := fun k => by
    dsimp only [fTree]
    split_ifs <;>
      exact (((continuous_const.mul (ContinuousInv.continuous_inv.comp (continuous_apply _))).mul
        continuous_const).mul continuous_const)
  have hfTree_dep : ∀ (k : Fin (2 * L ^ 2 - 1)) (U V : { y : Fin N × Fin N // ¬isRed y } → SU2),
      (∀ x, (∀ j : Fin (2 * L ^ 2 - 1), j ≤ k → x ≠ eTree j) → U x = V x) →
      fTree k U = fTree k V := by
    intro k U V hUV
    have hpar_eq : U (blackIdx (parIdx k)) = V (blackIdx (parIdx k)) := by
      refine hUV (blackIdx (parIdx k)) fun j hj heq => ?_
      have hv := congrArg Fin.val (hblackIdx_inj heq)
      have hgt := hpar_gt k
      have hjle : j.val ≤ k.val := hj
      dsimp only [eTree] at hv; omega
    dsimp only [fTree]; rw [hpar_eq]
  have hpeel := peeling_haar_integral_eq (c1 / 2) (2 * L ^ 2 - 1) eTree fTree hfTree_cont hfTree_dep
  have hint_L : Integrable (fun B : { y : Fin N × Fin N // ¬isRed y } → SU2 =>
      ∫ R_sp : { y : Fin N × Fin N // isRed y } → SU2,
        Real.exp (-β * ∑ y : Fin N × Fin N,
          ((1 - SU2.normTrace (Sp.symm (R_sp, B) y * R2 y * (Sp.symm (R_sp, B) (stepE y))⁻¹ * (L2 y)⁻¹)) +
           (1 - SU2.normTrace (Sp.symm (R_sp, B) y * R3 y * (Sp.symm (R_sp, B) (stepN y))⁻¹ * (L3 y)⁻¹))))
        ∂piHaar { y : Fin N × Fin N // isRed y }) (piHaar { y : Fin N × Fin N // ¬isRed y }) :=
    (hcont_RB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_right
  have hint_R : Integrable (fun B : { y : Fin N × Fin N // ¬isRed y } → SU2 =>
      (su2DefI1 (4 * β)) ^ (2 * L ^ 2) *
        Real.exp (-(c1 / 2) * ∑ k : Fin (2 * L ^ 2 - 1), (1 - SU2.normTrace (B (eTree k) * fTree k B))))
      (piHaar { y : Fin N × Fin N // ¬isRed y }) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum Finset.univ fun k _ => continuous_const.sub
        (SU2.continuous_normTrace.comp ((continuous_apply (eTree k)).mul (hfTree_cont k))))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    (∫ B, ∫ R_sp,
        Real.exp (-β * ∑ y : Fin N × Fin N,
          ((1 - SU2.normTrace (Sp.symm (R_sp, B) y * R2 y * (Sp.symm (R_sp, B) (stepE y))⁻¹ * (L2 y)⁻¹)) +
           (1 - SU2.normTrace (Sp.symm (R_sp, B) y * R3 y * (Sp.symm (R_sp, B) (stepN y))⁻¹ * (L3 y)⁻¹))))
        ∂piHaar { y : Fin N × Fin N // isRed y } ∂piHaar { y : Fin N × Fin N // ¬isRed y })
        ≤ ∫ B, (su2DefI1 (4 * β)) ^ (2 * L ^ 2) *
            Real.exp (-(c1 / 2) * ∑ k : Fin (2 * L ^ 2 - 1), (1 - SU2.normTrace (B (eTree k) * fTree k B)))
            ∂piHaar { y : Fin N × Fin N // ¬isRed y } := by
          refine integral_mono hint_L hint_R fun B => ?_
          refine (hinner_le B).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (su2DefI1_pos _).le _)
          simp_rw [← hbond_eq_fTree]
          exact hprod_redBound_le B
    _ = (su2DefI1 (4 * β)) ^ (2 * L ^ 2) * (su2DefI1 (c1 / 2)) ^ (2 * L ^ 2 - 1) := by
          rw [integral_const_mul, hpeel]

theorem su2_2d_pure_gauge_upper {N : ℕ} (hN : 2 ≤ N) [NeZero N] {β : ℝ} (hβ : 0 ≤ β) :
    (∫ U : (Fin N × Fin N) × Bool → SU2,
      Real.exp (-β * ∑ y : Fin N × Fin N,
        (1 - SU2.normTrace (U (y, false) * U ((finSuccMod y.1, y.2), true) *
          (U ((y.1, finSuccMod y.2), false))⁻¹ * (U (y, true))⁻¹)))
      ∂piHaar ((Fin N × Fin N) × Bool)) ≤
      (su2DefI1 β) ^ (N ^ 2 - 1) := by

  let m := N ^ 2 - 1
  have hm_eq : m = (N - 1) + N * (N - 1) := by
    dsimp only [m]
    zify [show 1 ≤ N by omega, show 1 ≤ N ^ 2 by nlinarith]; ring
  let pSite : Fin m → Fin N × Fin N := fun k =>
    if h : k.val < N - 1 then
      (⟨k.val, by omega⟩, ⟨N - 1, by omega⟩)
    else
      let idx := k.val - (N - 1)
      (⟨idx % N, Nat.mod_lt _ (by omega)⟩, ⟨idx / N, by
        have hlt := k.isLt
        have : idx < (N - 1) * N := by dsimp only [idx]; rw [mul_comm]; omega
        have := Nat.div_lt_of_lt_mul (by rwa [mul_comm] : idx < N * (N - 1))
        omega⟩)
  let eLink : Fin m ↪ (Fin N × Fin N) × Bool :=
    ⟨fun k => (pSite k, decide (k.val < N - 1)),
     fun k1 k2 h => by
       have hb := congrArg Prod.snd h
       have hs := congrArg Prod.fst h
       have hx := congrArg (fun p : Fin N × Fin N => p.1.val) hs
       have hy := congrArg (fun p : Fin N × Fin N => p.2.val) hs
       by_cases h1 : k1.val < N - 1 <;> by_cases h2 : k2.val < N - 1
       · simp only [pSite, h1, h2, ↓reduceDIte] at hx; exact Fin.ext hx
       · simp only [h1, h2, decide_true, decide_false, Bool.true_eq_false] at hb
       · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true] at hb
       · simp only [pSite, h1, h2, ↓reduceDIte] at hx hy
         have : k1.val - (N - 1) = k2.val - (N - 1) := by
           rw [← Nat.div_add_mod (k1.val - (N - 1)) N, ← Nat.div_add_mod (k2.val - (N - 1)) N, hx, hy]
         exact Fin.ext (by omega)⟩
  have hpSite_inj : Function.Injective pSite := by
    intro k1 k2 h
    have hx := congrArg (fun p : Fin N × Fin N => p.1.val) h
    have hy := congrArg (fun p : Fin N × Fin N => p.2.val) h
    by_cases h1 : k1.val < N - 1 <;> by_cases h2 : k2.val < N - 1
    · simp only [pSite, h1, h2, ↓reduceDIte] at hx; exact Fin.ext hx
    · simp only [pSite, h1, h2, ↓reduceDIte] at hy
      have hlt2 : k2.val < (N - 1) + N * (N - 1) := hm_eq ▸ k2.isLt
      have hcomm : N * (N - 1) = (N - 1) * N := mul_comm N (N - 1)
      have hdiv2 : (k2.val - (N - 1)) / N < N - 1 :=
        Nat.div_lt_of_lt_mul (by omega)
      omega
    · simp only [pSite, h1, h2, ↓reduceDIte] at hy
      have hlt1 : k1.val < (N - 1) + N * (N - 1) := hm_eq ▸ k1.isLt
      have hcomm : N * (N - 1) = (N - 1) * N := mul_comm N (N - 1)
      have hdiv1 : (k1.val - (N - 1)) / N < N - 1 :=
        Nat.div_lt_of_lt_mul (by omega)
      omega
    · simp only [pSite, h1, h2, ↓reduceDIte] at hx hy
      have : k1.val - (N - 1) = k2.val - (N - 1) := by
        rw [← Nat.div_add_mod (k1.val - (N - 1)) N, ← Nat.div_add_mod (k2.val - (N - 1)) N, hx, hy]
      exact Fin.ext (by omega)
  let fPlaq : Fin m → (((Fin N × Fin N) × Bool) → SU2) → SU2 := fun k U =>
    let y := pSite k
    if k.val < N - 1 then

      U ((y.1, finSuccMod y.2), false) * (U ((finSuccMod y.1, y.2), true))⁻¹ * (U (y, false))⁻¹
    else

      U ((finSuccMod y.1, y.2), true) * (U ((y.1, finSuccMod y.2), false))⁻¹ * (U (y, true))⁻¹
  have hplaq_eq : ∀ (k : Fin m) (U : (Fin N × Fin N) × Bool → SU2),
      SU2.normTrace (U (pSite k, false) * U ((finSuccMod (pSite k).1, (pSite k).2), true) *
          (U (((pSite k).1, finSuccMod (pSite k).2), false))⁻¹ * (U (pSite k, true))⁻¹) =
        SU2.normTrace (U (eLink k) * fPlaq k U) := by
    intro k U
    by_cases hk : k.val < N - 1
    · have heL : eLink k = (pSite k, true) := by
        change (pSite k, decide (k.val < N - 1)) = (pSite k, true); simp only [hk, decide_true]
      rw [heL]; dsimp only [fPlaq]; simp only [hk, ↓reduceIte]
      rw [← SU2.normTrace_inv]
      congr 1; simp only [mul_inv_rev, inv_inv, mul_assoc]
    · have heL : eLink k = (pSite k, false) := by
        change (pSite k, decide (k.val < N - 1)) = (pSite k, false); simp only [hk, decide_false]
      rw [heL]; dsimp only [fPlaq]; simp only [hk, ↓reduceIte]
      congr 1; simp only [mul_assoc]
  have hf_cont : ∀ k, Continuous (fPlaq k) := fun k => by
    dsimp only [fPlaq]; split_ifs
    · exact (((continuous_apply (((pSite k).1, finSuccMod (pSite k).2), false)).mul
        (ContinuousInv.continuous_inv.comp (continuous_apply ((finSuccMod (pSite k).1, (pSite k).2), true)))).mul
        (ContinuousInv.continuous_inv.comp (continuous_apply (pSite k, false))))
    · exact (((continuous_apply ((finSuccMod (pSite k).1, (pSite k).2), true)).mul
        (ContinuousInv.continuous_inv.comp (continuous_apply (((pSite k).1, finSuccMod (pSite k).2), false)))).mul
        (ContinuousInv.continuous_inv.comp (continuous_apply (pSite k, true))))
  have hf_dep : ∀ (k : Fin m) (U V : (Fin N × Fin N) × Bool → SU2),
      (∀ x, (∀ j : Fin m, j ≤ k → x ≠ eLink j) → U x = V x) → fPlaq k U = fPlaq k V := by
    intro k U V hUV
    have heLink_eq : ∀ j : Fin m, eLink j = (pSite j, decide (j.val < N - 1)) := fun _ => rfl
    have hsucc_lt : ∀ (a : ℕ) (ha : a + 1 < N), (finSuccMod (⟨a, by omega⟩ : Fin N)).val = a + 1 := by
      intro a ha; change (a + 1) % N = a + 1; exact Nat.mod_eq_of_lt ha
    dsimp only [fPlaq]
    by_cases hk : k.val < N - 1
    · simp only [hk, ↓reduceIte]
      have h1 : ∀ j : Fin m, j ≤ k → (((pSite k).1, finSuccMod (pSite k).2), false) ≠ eLink j := by
        intro j hj heq
        rw [heLink_eq j] at heq
        have hjlt : j.val < N - 1 := lt_of_le_of_lt hj hk
        have hb := congrArg Prod.snd heq
        simp only [hjlt, decide_true, Bool.false_eq_true] at hb
      have h2 : ∀ j : Fin m, j ≤ k → ((finSuccMod (pSite k).1, (pSite k).2), true) ≠ eLink j := by
        intro j hj heq
        rw [heLink_eq j] at heq
        have hjlt : j.val < N - 1 := lt_of_le_of_lt hj hk
        have hx := congrArg (fun p : (Fin N × Fin N) × Bool => p.1.1.val) heq
        simp only [pSite, hk, hjlt, ↓reduceDIte] at hx
        rw [hsucc_lt k.val (by omega)] at hx
        have : j.val ≤ k.val := hj; omega
      have h3 : ∀ j : Fin m, j ≤ k → (pSite k, false) ≠ eLink j := by
        intro j hj heq
        rw [heLink_eq j] at heq
        have hjlt : j.val < N - 1 := lt_of_le_of_lt hj hk
        have hb := congrArg Prod.snd heq
        simp only [hjlt, decide_true, Bool.false_eq_true] at hb
      rw [hUV _ h1, hUV _ h2, hUV _ h3]
    · simp only [hk, ↓reduceIte]
      have hbk_lt : (k.val - (N - 1)) / N < N - 1 := by
        have hlt : k.val < (N - 1) + N * (N - 1) := hm_eq ▸ k.isLt
        have hcomm : N * (N - 1) = (N - 1) * N := mul_comm N (N - 1)
        exact Nat.div_lt_of_lt_mul (by omega)
      have h1 : ∀ j : Fin m, j ≤ k → ((finSuccMod (pSite k).1, (pSite k).2), true) ≠ eLink j := by
        intro j _ heq
        rw [heLink_eq j] at heq
        by_cases hjlt : j.val < N - 1
        · have hy := congrArg (fun p : (Fin N × Fin N) × Bool => p.1.2.val) heq
          simp only [pSite, hk, hjlt, ↓reduceDIte] at hy; omega
        · have hb := congrArg Prod.snd heq
          simp only [hjlt, decide_false, Bool.true_eq_false] at hb
      have h2 : ∀ j : Fin m, j ≤ k → (((pSite k).1, finSuccMod (pSite k).2), false) ≠ eLink j := by
        intro j hj heq
        rw [heLink_eq j] at heq
        by_cases hjlt : j.val < N - 1
        · have hb := congrArg Prod.snd heq
          simp only [hjlt, decide_true, Bool.false_eq_true] at hb
        · have hy := congrArg (fun p : (Fin N × Fin N) × Bool => p.1.2.val) heq
          simp only [pSite, hk, hjlt, ↓reduceDIte] at hy
          rw [hsucc_lt ((k.val - (N - 1)) / N) (by omega)] at hy
          have hle_div : (j.val - (N - 1)) / N ≤ (k.val - (N - 1)) / N :=
            Nat.div_le_div_right (by have : j.val ≤ k.val := hj; omega)
          omega
      have h3 : ∀ j : Fin m, j ≤ k → (pSite k, true) ≠ eLink j := by
        intro j _ heq
        rw [heLink_eq j] at heq
        by_cases hjlt : j.val < N - 1
        · have hy := congrArg (fun p : (Fin N × Fin N) × Bool => p.1.2.val) heq
          simp only [pSite, hk, hjlt, ↓reduceDIte] at hy; omega
        · have hb := congrArg Prod.snd heq
          simp only [hjlt, decide_false, Bool.true_eq_false] at hb
      rw [hUV _ h1, hUV _ h2, hUV _ h3]
  have hpeel := peeling_haar_integral_eq β m eLink fPlaq hf_cont hf_dep
  rw [← hpeel]
  have hcont_L : Continuous (fun U : (Fin N × Fin N) × Bool → SU2 =>
      Real.exp (-β * ∑ y : Fin N × Fin N,
        (1 - SU2.normTrace (U (y, false) * U ((finSuccMod y.1, y.2), true) *
          (U ((y.1, finSuccMod y.2), false))⁻¹ * (U (y, true))⁻¹)))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun y _ =>
      continuous_const.sub (SU2.continuous_normTrace.comp
        ((((continuous_apply (y, false)).mul (continuous_apply ((finSuccMod y.1, y.2), true))).mul
          (ContinuousInv.continuous_inv.comp (continuous_apply ((y.1, finSuccMod y.2), false)))).mul
          (ContinuousInv.continuous_inv.comp (continuous_apply (y, true)))))))
  have hcont_R : Continuous (fun U : (Fin N × Fin N) × Bool → SU2 =>
      Real.exp (-β * ∑ k : Fin m, (1 - SU2.normTrace (U (eLink k) * fPlaq k U)))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ =>
      continuous_const.sub (SU2.continuous_normTrace.comp ((continuous_apply (eLink k)).mul (hf_cont k)))))
  refine integral_mono
    (hcont_L.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcont_R.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun U => ?_
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hβ))
  simp_rw [← hplaq_eq]
  rw [← Finset.sum_image (f := fun y : Fin N × Fin N =>
      1 - SU2.normTrace (U (y, false) * U ((finSuccMod y.1, y.2), true) *
        (U ((y.1, finSuccMod y.2), false))⁻¹ * (U (y, true))⁻¹))
    (fun a _ b _ h => hpSite_inj h)]
  refine Finset.sum_le_univ_sum_of_nonneg fun y => ?_
  have hle1 : SU2.normTrace (U (y, false) * U ((finSuccMod y.1, y.2), true) *
      (U ((y.1, finSuccMod y.2), false))⁻¹ * (U (y, true))⁻¹) ≤ 1 :=
    (abs_le.mp (SU2.abs_coord_le_one _ 0)).2
  linarith

private noncomputable def piEquivHaar {E₁ E₂ : Type*} (e : E₁ ≃ E₂) : (E₁ → SU2) ≃ᵐ (E₂ → SU2) :=
  { toFun := fun f y => f (e.symm y)
    invFun := fun g x => g (e x)
    left_inv := fun f => funext fun x => by simp
    right_inv := fun g => funext fun y => by simp
    measurable_toFun := measurable_pi_iff.mpr fun y => measurable_pi_apply _
    measurable_invFun := measurable_pi_iff.mpr fun x => measurable_pi_apply _ }

private lemma measurePreserving_piEquivHaar {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    (e : E₁ ≃ E₂) : MeasurePreserving (piEquivHaar e) (piHaar E₁) (piHaar E₂) := by
  refine ⟨(piEquivHaar e).measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (piEquivHaar e).measurable (MeasurableSet.univ_pi hs)]
  have hpre : piEquivHaar e ⁻¹' Set.univ.pi s = Set.univ.pi (fun x : E₁ => s (e x)) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, piEquivHaar,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    exact ⟨fun h x => by simpa using h (e x), fun h y => by simpa using h (e.symm y)⟩
  rw [hpre]; unfold piHaar; rw [Measure.pi_pi]
  exact Fintype.prod_equiv e (fun x => su2Haar (s (e x))) (fun y => su2Haar (s y)) fun _ => rfl

lemma integral_piHaar_prod_fiber {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (s : Finset I) (f : I → (J → SU2) → ℝ) (_hf : ∀ i, Continuous (f i)) :
    (∫ U : (I × J) → SU2, ∏ i ∈ s, f i (fun j => U (i, j)) ∂piHaar (I × J)) =
      ∏ i ∈ s, ∫ S : J → SU2, f i S ∂piHaar J := by
  induction s using Finset.induction_on with
  | empty => simp [piHaar]
  | @insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    let p : I × J → Prop := fun q => q.1 = a
    let _instF : Fintype { q : I × J // p q } := Subtype.fintype p
    let Sp := piSplitEquiv p
    have hmpSp := measurePreserving_piSplitEquiv p
    let eqJ : J ≃ { q : I × J // p q } :=
      { toFun := fun j => ⟨(a, j), rfl⟩
        invFun := fun q => q.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨i, j⟩, hi⟩ => by dsimp only [p] at hi; subst hi; rfl }
    have hmpJ : MeasurePreserving (piEquivHaar eqJ.symm) (@piHaar { q : I × J // p q } (Subtype.fintype p)) (piHaar J) :=
      measurePreserving_piEquivHaar eqJ.symm
    let fa : ({ q : I × J // p q } → SU2) → ℝ := fun u => f a (fun j => u (eqJ j))
    let gt : ({ q : I × J // ¬p q } → SU2) → ℝ := fun v =>
      ∏ i ∈ t, f i (fun j => Sp.symm (fun _ => 1, v) (i, j))
    have hsplit : ∀ (u : { q : I × J // p q } → SU2) (v : { q : I × J // ¬p q } → SU2),
        f a (fun j => Sp.symm (u, v) (a, j)) * ∏ i ∈ t, f i (fun j => Sp.symm (u, v) (i, j)) =
          fa u * gt v := by
      intro u v
      congr 1
      · dsimp only [fa]; congr 1; funext j; simp [Sp, piSplitEquiv, eqJ, p]
      · dsimp only [gt]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        congr 1; funext j; simp [Sp, piSplitEquiv, p, hne]
    rw [← hmpSp.symm.integral_comp']
    have hrew : (fun z : ({ q : I × J // p q } → SU2) × ({ q : I × J // ¬p q } → SU2) =>
          f a (fun j => Sp.symm z (a, j)) * ∏ i ∈ t, f i (fun j => Sp.symm z (i, j))) =
        fun z => fa z.1 * gt z.2 := funext fun ⟨u, v⟩ => hsplit u v
    change (∫ z, f a (fun j => Sp.symm z (a, j)) * ∏ i ∈ t, f i (fun j => Sp.symm z (i, j))
      ∂(@piHaar { q : I × J // p q } (Subtype.fintype p)).prod (piHaar { q : I × J // ¬p q })) = _
    rw [hrew, MeasureTheory.integral_prod_mul fa gt]
    congr 1
    · exact hmpJ.integral_comp' (f a)
    ·
      have hback : (∫ v : { q : I × J // ¬p q } → SU2, gt v ∂piHaar { q : I × J // ¬p q }) =
          ∫ U : (I × J) → SU2, ∏ i ∈ t, f i (fun j => U (i, j)) ∂piHaar (I × J) := by
        rw [← hmpSp.symm.integral_comp']
        have hrew2 : (fun z : ({ q : I × J // p q } → SU2) × ({ q : I × J // ¬p q } → SU2) =>
              ∏ i ∈ t, f i (fun j => Sp.symm z (i, j))) =
            fun z => (1 : ℝ) * gt z.2 := funext fun ⟨u, v⟩ => by
          rw [one_mul]; dsimp only [gt]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          congr 1; funext j; simp [Sp, piSplitEquiv, p, hne]
        change _ = ∫ z, ∏ i ∈ t, f i (fun j => Sp.symm z (i, j))
          ∂(@piHaar { q : I × J // p q } (Subtype.fintype p)).prod (piHaar { q : I × J // ¬p q })
        rw [hrew2, MeasureTheory.integral_prod_mul (fun _ => (1 : ℝ)) gt]
        simp [piHaar]
      rw [hback, ih]

theorem wilson4D_five_plane_redblack_upper (L : ℕ) (hL : 2 ≤ L) [NeZero (2 * L)]
    {β : ℝ} (hβ : 0 < β) :
    (∫ U : Config4 (2 * L) (2 * L),
      Real.exp (-β * ∑ x : Site4 (2 * L) (2 * L), ∑ p ∈ plaqPairs4.erase (0, 1),
        (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))) ∂configHaar4 (2 * L) (2 * L)) ≤
      (su2DefI1 (4 * β) * (su2DefI1 (redBlackDecCoupling β / 2)) ^ (7 / 8 : ℝ) *
        (su2DefI1 β) ^ (15 / 16 : ℝ)) ^ ((2 * L) ^ 4) := by
  let N := 2 * L
  let is0 : Link4 N N → Prop := fun e => e.2 = 0
  let is1 : { e : Link4 N N // ¬is0 e } → Prop := fun e => e.1.2 = 1
  let S0 := piSplitEquiv is0
  let S1 := piSplitEquiv is1
  have hmp0 := measurePreserving_piSplitEquiv is0
  have hmp1 := measurePreserving_piSplitEquiv is1
  let glue : ({ e : Link4 N N // is0 e } → SU2) →
      ({ e : { e : Link4 N N // ¬is0 e } // is1 e } → SU2) →
      ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2) → Config4 N N :=
    fun U0 U1 U23 => S0.symm (U0, S1.symm (U1, U23))
  let baseU23 : ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2) → Config4 N N :=
    fun U23 => glue (fun _ => 1) (fun _ => 1) U23
  have h23_eq : ∀ U0 U1 U23 x (μ : Fin 4), (μ = 2 ∨ μ = 3) →
      glue U0 U1 U23 (x, μ) = baseU23 U23 (x, μ) := by
    intro U0 U1 U23 x μ hμ
    have hn0 : ¬is0 (x, μ) := by dsimp only [is0]; rcases hμ with rfl | rfl <;> decide
    have hn1 : ¬is1 ⟨(x, μ), hn0⟩ := by dsimp only [is1]; rcases hμ with rfl | rfl <;> decide
    simp [baseU23, glue, S0, S1, piSplitEquiv, hn0, hn1]
  have h0_eq : ∀ U0 U1 U23 x, glue U0 U1 U23 (x, 0) = U0 ⟨(x, 0), rfl⟩ := by
    intro U0 U1 U23 x; simp [glue, S0, piSplitEquiv, is0]
  have h1_eq : ∀ U0 U1 U23 x,
      glue U0 U1 U23 (x, 1) = U1 ⟨⟨(x, 1), by dsimp only [is0]; decide⟩, rfl⟩ := by
    intro U0 U1 U23 x
    have hn0 : ¬is0 (x, 1) := by dsimp only [is0]; decide
    simp [glue, S0, S1, piSplitEquiv, hn0, is1]
  have h5_split : ∀ U : Config4 N N,
      (∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1), (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))) =
      (∑ x : Site4 N N, ((1 - SU2.normTrace (plaquetteHol4 U x 0 2)) + (1 - SU2.normTrace (plaquetteHol4 U x 0 3)))) +
      (∑ x : Site4 N N, ((1 - SU2.normTrace (plaquetteHol4 U x 1 2)) + (1 - SU2.normTrace (plaquetteHol4 U x 1 3)))) +
      (∑ x : Site4 N N, (1 - SU2.normTrace (plaquetteHol4 U x 2 3))) := by
    intro U
    have herase : plaqPairs4.erase (0, 1) = {(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    have hm1 : ((0, 2) : Fin 4 × Fin 4) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} : Finset _) := by decide
    have hm2 : ((0, 3) : Fin 4 × Fin 4) ∉ ({(1, 2), (1, 3), (2, 3)} : Finset _) := by decide
    have hm3 : ((1, 2) : Fin 4 × Fin 4) ∉ ({(1, 3), (2, 3)} : Finset _) := by decide
    have hm4 : ((1, 3) : Fin 4 × Fin 4) ∉ ({(2, 3)} : Finset _) := by decide
    rw [herase, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_insert hm4,
      Finset.sum_singleton]
    ring

  let M2D : ℝ := (su2DefI1 (4 * β)) ^ (2 * L ^ 2) * (su2DefI1 (redBlackDecCoupling β / 2)) ^ (2 * L ^ 2 - 1)
  have hM2D_nn : 0 ≤ M2D := mul_nonneg (pow_nonneg (su2DefI1_pos _).le _) (pow_nonneg (su2DefI1_pos _).le _)
  let F0 : ({ e : Link4 N N // is0 e } → SU2) →
      ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2) → ℝ := fun U0 U23 =>
    Real.exp (-β * ∑ x : Site4 N N,
      ((1 - SU2.normTrace (plaquetteHol4 (glue U0 (fun _ => 1) U23) x 0 2)) +
       (1 - SU2.normTrace (plaquetteHol4 (glue U0 (fun _ => 1) U23) x 0 3))))
  let F1 : ({ e : { e : Link4 N N // ¬is0 e } // is1 e } → SU2) →
      ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2) → ℝ := fun U1 U23 =>
    Real.exp (-β * ∑ x : Site4 N N,
      ((1 - SU2.normTrace (plaquetteHol4 (glue (fun _ => 1) U1 U23) x 1 2)) +
       (1 - SU2.normTrace (plaquetteHol4 (glue (fun _ => 1) U1 U23) x 1 3))))
  let F23 : ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2) → ℝ := fun U23 =>
    Real.exp (-β * ∑ x : Site4 N N, (1 - SU2.normTrace (plaquetteHol4 (baseU23 U23) x 2 3)))
  have hF0_indep : ∀ U0 U1 U23,
      Real.exp (-β * ∑ x : Site4 N N,
        ((1 - SU2.normTrace (plaquetteHol4 (glue U0 U1 U23) x 0 2)) +
         (1 - SU2.normTrace (plaquetteHol4 (glue U0 U1 U23) x 0 3)))) = F0 U0 U23 := by
    intro U0 U1 U23; dsimp only [F0]; congr 2
  have hF1_indep : ∀ U0 U1 U23,
      Real.exp (-β * ∑ x : Site4 N N,
        ((1 - SU2.normTrace (plaquetteHol4 (glue U0 U1 U23) x 1 2)) +
         (1 - SU2.normTrace (plaquetteHol4 (glue U0 U1 U23) x 1 3)))) = F1 U1 U23 := by
    intro U0 U1 U23; dsimp only [F1]; congr 2
  have hF23_indep : ∀ U0 U1 U23,
      Real.exp (-β * ∑ x : Site4 N N, (1 - SU2.normTrace (plaquetteHol4 (glue U0 U1 U23) x 2 3))) = F23 U23 := by
    intro U0 U1 U23; dsimp only [F23]; congr 2

  have hU0_le : ∀ U23, (∫ U0, F0 U0 U23 ∂piHaar { e : Link4 N N // is0 e }) ≤ M2D ^ (N ^ 2) := by
    intro U23
    let e0 : (Fin N × Fin N) × (Fin N × Fin N) ≃ { e : Link4 N N // is0 e } :=
      { toFun := fun ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩ => ⟨((x0, x1, x2, x3), 0), rfl⟩
        invFun := fun ⟨⟨⟨x0, x1, x2, x3⟩, _⟩, _⟩ => ((x0, x1), (x2, x3))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨⟨_, _, _, _⟩, μ⟩, hμ⟩ => by dsimp only [is0] at hμ; subst hμ; rfl }
    have hmpE0 : MeasurePreserving (piEquivHaar e0)
        (piHaar ((Fin N × Fin N) × (Fin N × Fin N))) (piHaar { e : Link4 N N // is0 e }) :=
      measurePreserving_piEquivHaar e0
    let fib0 : (Fin N × Fin N) → ((Fin N × Fin N) → SU2) → ℝ := fun s01 S =>
      Real.exp (-β * ∑ y : Fin N × Fin N,
        ((1 - SU2.normTrace (S y * baseU23 U23 ((finSuccMod s01.1, s01.2, y.1, y.2), 2) *
            (S (finSuccMod y.1, y.2))⁻¹ * (baseU23 U23 ((s01.1, s01.2, y.1, y.2), 2))⁻¹)) +
         (1 - SU2.normTrace (S y * baseU23 U23 ((finSuccMod s01.1, s01.2, y.1, y.2), 3) *
            (S (y.1, finSuccMod y.2))⁻¹ * (baseU23 U23 ((s01.1, s01.2, y.1, y.2), 3))⁻¹))))
    have hfib0_cont : ∀ s01, Continuous (fib0 s01) := fun s01 =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun y _ =>
        (continuous_const.sub (SU2.continuous_normTrace.comp
          ((((continuous_apply y).mul continuous_const).mul
            (ContinuousInv.continuous_inv.comp (continuous_apply (finSuccMod y.1, y.2)))).mul continuous_const))).add
        (continuous_const.sub (SU2.continuous_normTrace.comp
          ((((continuous_apply y).mul continuous_const).mul
            (ContinuousInv.continuous_inv.comp (continuous_apply (y.1, finSuccMod y.2)))).mul continuous_const)))))
    have hF0_eq : ∀ W : ((Fin N × Fin N) × (Fin N × Fin N)) → SU2,
        F0 (piEquivHaar e0 W) U23 =
          ∏ s01 : Fin N × Fin N, fib0 s01 (fun y => W (s01, y)) := by
      intro W
      dsimp only [F0, fib0]
      rw [← Real.exp_sum, ← Finset.mul_sum]
      congr 2
      let eSite : Site4 N N ≃ (Fin N × Fin N) × (Fin N × Fin N) :=
        { toFun := fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
          invFun := fun p => (p.1.1, p.1.2, p.2.1, p.2.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [Fintype.sum_equiv eSite _ (fun p =>
          (1 - SU2.normTrace (W p * baseU23 U23 ((finSuccMod p.1.1, p.1.2, p.2.1, p.2.2), 2) *
            (W (p.1, (finSuccMod p.2.1, p.2.2)))⁻¹ * (baseU23 U23 ((p.1.1, p.1.2, p.2.1, p.2.2), 2))⁻¹)) +
          (1 - SU2.normTrace (W p * baseU23 U23 ((finSuccMod p.1.1, p.1.2, p.2.1, p.2.2), 3) *
            (W (p.1, (p.2.1, finSuccMod p.2.2)))⁻¹ * (baseU23 U23 ((p.1.1, p.1.2, p.2.1, p.2.2), 3))⁻¹))) ?_,
        Fintype.sum_prod_type]
      intro ⟨x0, x1, x2, x3⟩
      unfold plaquetteHol4
      simp only [h0_eq, h23_eq _ _ _ _ 2 (Or.inl rfl), h23_eq _ _ _ _ 3 (Or.inr rfl), stepSite4]
      have hWget : ∀ a b c d : Fin N,
          piEquivHaar e0 W ⟨((a, b, c, d), 0), rfl⟩ = W ((a, b), (c, d)) := fun _ _ _ _ => rfl
      simp only [hWget, eSite, Equiv.coe_fn_mk]
    rw [← hmpE0.integral_comp']
    simp_rw [hF0_eq]
    rw [integral_piHaar_prod_fiber Finset.univ fib0 hfib0_cont]
    have hcard : (Finset.univ : Finset (Fin N × Fin N)).card = N ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    rw [← hcard, ← Finset.prod_const]
    refine prod_le_prod_real Finset.univ _ _ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun s01 _ => ?_
    exact su2_2d_spin_redblack_decimation_upper hL hβ
      (fun y => baseU23 U23 ((s01.1, s01.2, y.1, y.2), 2))
      (fun y => baseU23 U23 ((finSuccMod s01.1, s01.2, y.1, y.2), 2))
      (fun y => baseU23 U23 ((s01.1, s01.2, y.1, y.2), 3))
      (fun y => baseU23 U23 ((finSuccMod s01.1, s01.2, y.1, y.2), 3))

  have hU1_le : ∀ U23, (∫ U1, F1 U1 U23 ∂piHaar { e : { e : Link4 N N // ¬is0 e } // is1 e }) ≤ M2D ^ (N ^ 2) := by
    intro U23
    let e1 : (Fin N × Fin N) × (Fin N × Fin N) ≃ { e : { e : Link4 N N // ¬is0 e } // is1 e } :=
      { toFun := fun ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩ => ⟨⟨((x0, x1, x2, x3), 1), by dsimp only [is0]; decide⟩, rfl⟩
        invFun := fun ⟨⟨⟨⟨x0, x1, x2, x3⟩, _⟩, _⟩, _⟩ => ((x0, x1), (x2, x3))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨⟨⟨_, _, _, _⟩, μ⟩, _⟩, hμ⟩ => by dsimp only [is1] at hμ; subst hμ; rfl }
    have hmpE1 : MeasurePreserving (piEquivHaar e1)
        (piHaar ((Fin N × Fin N) × (Fin N × Fin N))) (piHaar { e : { e : Link4 N N // ¬is0 e } // is1 e }) :=
      measurePreserving_piEquivHaar e1
    let fib1 : (Fin N × Fin N) → ((Fin N × Fin N) → SU2) → ℝ := fun s01 S =>
      Real.exp (-β * ∑ y : Fin N × Fin N,
        ((1 - SU2.normTrace (S y * baseU23 U23 ((s01.1, finSuccMod s01.2, y.1, y.2), 2) *
            (S (finSuccMod y.1, y.2))⁻¹ * (baseU23 U23 ((s01.1, s01.2, y.1, y.2), 2))⁻¹)) +
         (1 - SU2.normTrace (S y * baseU23 U23 ((s01.1, finSuccMod s01.2, y.1, y.2), 3) *
            (S (y.1, finSuccMod y.2))⁻¹ * (baseU23 U23 ((s01.1, s01.2, y.1, y.2), 3))⁻¹))))
    have hfib1_cont : ∀ s01, Continuous (fib1 s01) := fun s01 =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun y _ =>
        (continuous_const.sub (SU2.continuous_normTrace.comp
          ((((continuous_apply y).mul continuous_const).mul
            (ContinuousInv.continuous_inv.comp (continuous_apply (finSuccMod y.1, y.2)))).mul continuous_const))).add
        (continuous_const.sub (SU2.continuous_normTrace.comp
          ((((continuous_apply y).mul continuous_const).mul
            (ContinuousInv.continuous_inv.comp (continuous_apply (y.1, finSuccMod y.2)))).mul continuous_const)))))
    have hF1_eq : ∀ W : ((Fin N × Fin N) × (Fin N × Fin N)) → SU2,
        F1 (piEquivHaar e1 W) U23 =
          ∏ s01 : Fin N × Fin N, fib1 s01 (fun y => W (s01, y)) := by
      intro W
      dsimp only [F1, fib1]
      rw [← Real.exp_sum, ← Finset.mul_sum]
      congr 2
      let eSite : Site4 N N ≃ (Fin N × Fin N) × (Fin N × Fin N) :=
        { toFun := fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
          invFun := fun p => (p.1.1, p.1.2, p.2.1, p.2.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [Fintype.sum_equiv eSite _ (fun p =>
          (1 - SU2.normTrace (W p * baseU23 U23 ((p.1.1, finSuccMod p.1.2, p.2.1, p.2.2), 2) *
            (W (p.1, (finSuccMod p.2.1, p.2.2)))⁻¹ * (baseU23 U23 ((p.1.1, p.1.2, p.2.1, p.2.2), 2))⁻¹)) +
          (1 - SU2.normTrace (W p * baseU23 U23 ((p.1.1, finSuccMod p.1.2, p.2.1, p.2.2), 3) *
            (W (p.1, (p.2.1, finSuccMod p.2.2)))⁻¹ * (baseU23 U23 ((p.1.1, p.1.2, p.2.1, p.2.2), 3))⁻¹))) ?_,
        Fintype.sum_prod_type]
      intro ⟨x0, x1, x2, x3⟩
      unfold plaquetteHol4
      simp only [h1_eq, h23_eq _ _ _ _ 2 (Or.inl rfl), h23_eq _ _ _ _ 3 (Or.inr rfl), stepSite4]
      have hWget : ∀ a b c d : Fin N,
          piEquivHaar e1 W ⟨⟨((a, b, c, d), 1), by dsimp only [is0]; decide⟩, rfl⟩ =
            W ((a, b), (c, d)) := fun _ _ _ _ => rfl
      simp only [hWget, eSite, Equiv.coe_fn_mk]
    rw [← hmpE1.integral_comp']
    simp_rw [hF1_eq]
    rw [integral_piHaar_prod_fiber Finset.univ fib1 hfib1_cont]
    have hcard : (Finset.univ : Finset (Fin N × Fin N)).card = N ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    rw [← hcard, ← Finset.prod_const]
    refine prod_le_prod_real Finset.univ _ _ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun s01 _ => ?_
    exact su2_2d_spin_redblack_decimation_upper hL hβ
      (fun y => baseU23 U23 ((s01.1, s01.2, y.1, y.2), 2))
      (fun y => baseU23 U23 ((s01.1, finSuccMod s01.2, y.1, y.2), 2))
      (fun y => baseU23 U23 ((s01.1, s01.2, y.1, y.2), 3))
      (fun y => baseU23 U23 ((s01.1, finSuccMod s01.2, y.1, y.2), 3))

  have hU23_le : (∫ U23, F23 U23 ∂piHaar { e : { e : Link4 N N // ¬is0 e } // ¬is1 e }) ≤
      ((su2DefI1 β) ^ (N ^ 2 - 1)) ^ (N ^ 2) := by
    let e23 : (Fin N × Fin N) × ((Fin N × Fin N) × Bool) ≃ { e : { e : Link4 N N // ¬is0 e } // ¬is1 e } :=
      { toFun := fun ⟨⟨x0, x1⟩, ⟨⟨x2, x3⟩, b⟩⟩ =>
          ⟨⟨((x0, x1, x2, x3), if b then 3 else 2), by dsimp only [is0]; cases b <;> decide⟩,
           by dsimp only [is1]; cases b <;> decide⟩
        invFun := fun ⟨⟨⟨⟨x0, x1, x2, x3⟩, μ⟩, _⟩, _⟩ => ((x0, x1), ((x2, x3), μ = 3))
        left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, b⟩⟩ => by cases b <;> rfl
        right_inv := fun ⟨⟨⟨⟨_, _, _, _⟩, μ⟩, h0⟩, h1⟩ => by
          dsimp only [is0] at h0; dsimp only [is1] at h1
          fin_cases μ
          · exact absurd rfl h0
          · exact absurd rfl h1
          · rfl
          · rfl }
    have hmpE23 : MeasurePreserving (piEquivHaar e23)
        (piHaar ((Fin N × Fin N) × ((Fin N × Fin N) × Bool)))
        (piHaar { e : { e : Link4 N N // ¬is0 e } // ¬is1 e }) :=
      measurePreserving_piEquivHaar e23
    let fib23 : (Fin N × Fin N) → (((Fin N × Fin N) × Bool) → SU2) → ℝ := fun _s01 W =>
      Real.exp (-β * ∑ y : Fin N × Fin N,
        (1 - SU2.normTrace (W (y, false) * W ((finSuccMod y.1, y.2), true) *
          (W ((y.1, finSuccMod y.2), false))⁻¹ * (W (y, true))⁻¹)))
    have hfib23_cont : ∀ s01, Continuous (fib23 s01) := fun _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun y _ =>
        continuous_const.sub (SU2.continuous_normTrace.comp
          ((((continuous_apply (y, false)).mul (continuous_apply ((finSuccMod y.1, y.2), true))).mul
            (ContinuousInv.continuous_inv.comp (continuous_apply ((y.1, finSuccMod y.2), false)))).mul
            (ContinuousInv.continuous_inv.comp (continuous_apply (y, true)))))))
    have hF23_eq : ∀ W : ((Fin N × Fin N) × ((Fin N × Fin N) × Bool)) → SU2,
        F23 (piEquivHaar e23 W) =
          ∏ s01 : Fin N × Fin N, fib23 s01 (fun q => W (s01, q)) := by
      intro W
      dsimp only [F23, fib23]
      rw [← Real.exp_sum, ← Finset.mul_sum]
      congr 2
      let eSite : Site4 N N ≃ (Fin N × Fin N) × (Fin N × Fin N) :=
        { toFun := fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
          invFun := fun p => (p.1.1, p.1.2, p.2.1, p.2.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [Fintype.sum_equiv eSite _ (fun p =>
          1 - SU2.normTrace (W (p.1, (p.2, false)) * W (p.1, ((finSuccMod p.2.1, p.2.2), true)) *
            (W (p.1, ((p.2.1, finSuccMod p.2.2), false)))⁻¹ * (W (p.1, (p.2, true)))⁻¹)) ?_,
        Fintype.sum_prod_type]
      intro ⟨x0, x1, x2, x3⟩
      unfold plaquetteHol4 baseU23
      have hget2 : ∀ a b c d : Fin N,
          glue (fun _ => 1) (fun _ => 1) (piEquivHaar e23 W) ((a, b, c, d), 2) =
            W ((a, b), ((c, d), false)) := by
        intro a b c d
        have hn0 : ¬is0 (((a, b, c, d), 2) : Link4 N N) := by dsimp only [is0]; decide
        have hn1 : ¬is1 ⟨(((a, b, c, d), 2) : Link4 N N), hn0⟩ := by dsimp only [is1]; decide
        change (if h : is0 (((a, b, c, d), 2) : Link4 N N) then (1 : SU2) else
          if h' : is1 ⟨((a, b, c, d), 2), h⟩ then (1 : SU2) else
            piEquivHaar e23 W ⟨⟨((a, b, c, d), 2), h⟩, h'⟩) = W ((a, b), ((c, d), false))
        simp only [hn0, hn1, ↓reduceDIte]
        rfl
      have hget3 : ∀ a b c d : Fin N,
          glue (fun _ => 1) (fun _ => 1) (piEquivHaar e23 W) ((a, b, c, d), 3) =
            W ((a, b), ((c, d), true)) := by
        intro a b c d
        have hn0 : ¬is0 (((a, b, c, d), 3) : Link4 N N) := by dsimp only [is0]; decide
        have hn1 : ¬is1 ⟨(((a, b, c, d), 3) : Link4 N N), hn0⟩ := by dsimp only [is1]; decide
        change (if h : is0 (((a, b, c, d), 3) : Link4 N N) then (1 : SU2) else
          if h' : is1 ⟨((a, b, c, d), 3), h⟩ then (1 : SU2) else
            piEquivHaar e23 W ⟨⟨((a, b, c, d), 3), h⟩, h'⟩) = W ((a, b), ((c, d), true))
        simp only [hn0, hn1, ↓reduceDIte]
        rfl
      simp only [stepSite4, hget2, hget3, eSite, Equiv.coe_fn_mk]
    rw [← hmpE23.integral_comp']
    simp_rw [hF23_eq]
    rw [integral_piHaar_prod_fiber Finset.univ fib23 hfib23_cont]
    have hcard : (Finset.univ : Finset (Fin N × Fin N)).card = N ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    calc (∏ s01 : Fin N × Fin N, ∫ S, fib23 s01 S ∂piHaar ((Fin N × Fin N) × Bool))
        ≤ ∏ _s01 : Fin N × Fin N, (su2DefI1 β) ^ (N ^ 2 - 1) :=
          prod_le_prod_real Finset.univ _ _ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
            fun _ _ => su2_2d_pure_gauge_upper (N := N) (by dsimp only [N]; omega) hβ.le
      _ = ((su2DefI1 β) ^ (N ^ 2 - 1)) ^ (N ^ 2) := by rw [Finset.prod_const, hcard]

  let μ0 := piHaar { e : Link4 N N // is0 e }
  let μ1 := piHaar { e : { e : Link4 N N // ¬is0 e } // is1 e }
  let μ23 := piHaar { e : { e : Link4 N N // ¬is0 e } // ¬is1 e }
  let eTot : (({ e : Link4 N N // is0 e } → SU2) ×
      (({ e : { e : Link4 N N // ¬is0 e } // is1 e } → SU2) ×
       ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2))) ≃ᵐ Config4 N N :=
    ((MeasurableEquiv.refl ({ e : Link4 N N // is0 e } → SU2)).prodCongr S1.symm).trans S0.symm
  have hmpTot : MeasurePreserving eTot (μ0.prod (μ1.prod μ23)) (configHaar4 N N) := by
    have h1 : MeasurePreserving ((MeasurableEquiv.refl ({ e : Link4 N N // is0 e } → SU2)).prodCongr S1.symm)
        (μ0.prod (μ1.prod μ23)) (μ0.prod (piHaar { e : Link4 N N // ¬is0 e })) :=
      (MeasurePreserving.id μ0).prod hmp1.symm
    exact hmp0.symm.comp h1
  have hg_int : Integrable (fun U : Config4 N N =>
      Real.exp (-β * ∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1),
        (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)))) (configHaar4 N N) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun x _ =>
      continuous_finsetSum (plaqPairs4.erase (0, 1)) fun p _ => continuous_const.sub
        (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF23_cont : Continuous F23 := by
    have hb_cont : Continuous baseU23 := continuous_pi fun e => by
      by_cases h0 : is0 e
      · have : (fun U23 => baseU23 U23 e) = fun _ => 1 := funext fun U23 => by
          simp [baseU23, glue, S0, piSplitEquiv, h0]
        rw [this]; exact continuous_const
      · by_cases h1 : is1 ⟨e, h0⟩
        · have : (fun U23 => baseU23 U23 e) = fun _ => 1 := funext fun U23 => by
            simp [baseU23, glue, S0, S1, piSplitEquiv, h0, h1]
          rw [this]; exact continuous_const
        · have : (fun U23 => baseU23 U23 e) = fun U23 => U23 ⟨⟨e, h0⟩, h1⟩ := funext fun U23 => by
            simp [baseU23, glue, S0, S1, piSplitEquiv, h0, h1]
          rw [this]; exact continuous_apply _
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun x _ =>
      continuous_const.sub (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x 2 3))))).comp hb_cont
  have hmain_le : (∫ U : Config4 N N,
      Real.exp (-β * ∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1),
        (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))) ∂configHaar4 N N) ≤
      (M2D ^ (N ^ 2)) ^ 2 * ((su2DefI1 β) ^ (N ^ 2 - 1)) ^ (N ^ 2) := by
    rw [← hmpTot.integral_comp']
    have hpt : (fun t : ({ e : Link4 N N // is0 e } → SU2) ×
        (({ e : { e : Link4 N N // ¬is0 e } // is1 e } → SU2) ×
         ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2)) =>
        Real.exp (-β * ∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1),
          (1 - SU2.normTrace (plaquetteHol4 (eTot t) x p.1 p.2)))) =
      fun t => F0 t.1 t.2.2 * (F1 t.2.1 t.2.2 * F23 t.2.2) := by
      funext ⟨U0, U1, U23⟩
      change Real.exp (-β * ∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1),
          (1 - SU2.normTrace (plaquetteHol4 (glue U0 U1 U23) x p.1 p.2))) = _
      rw [h5_split, mul_add, mul_add, Real.exp_add, Real.exp_add, hF0_indep, hF1_indep, hF23_indep]
      ring
    have htot_int : Integrable (fun t : ({ e : Link4 N N // is0 e } → SU2) ×
        (({ e : { e : Link4 N N // ¬is0 e } // is1 e } → SU2) ×
         ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2)) =>
        F0 t.1 t.2.2 * (F1 t.2.1 t.2.2 * F23 t.2.2)) (μ0.prod (μ1.prod μ23)) := by
      rw [← hpt]
      exact (hmpTot.integrable_comp_emb eTot.measurableEmbedding).mpr hg_int
    rw [hpt, MeasureTheory.integral_prod_symm _ htot_int]
    have hinner1 : ∀ (p : ({ e : { e : Link4 N N // ¬is0 e } // is1 e } → SU2) ×
        ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2)),
        (∫ U0, F0 U0 p.2 * (F1 p.1 p.2 * F23 p.2) ∂μ0) =
          (∫ U0, F0 U0 p.2 ∂μ0) * (F1 p.1 p.2 * F23 p.2) := fun p => integral_mul_const _ _
    simp_rw [hinner1]
    have hF0_cont2 : Continuous (fun p : ({ e : { e : Link4 N N // ¬is0 e } // is1 e } → SU2) ×
        ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2) => F1 p.1 p.2 * F23 p.2) := by
      have hg1 : Continuous (fun p : ({ e : { e : Link4 N N // ¬is0 e } // is1 e } → SU2) ×
          ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2) => glue (fun _ => 1) p.1 p.2) :=
        continuous_pi fun e => by
          by_cases h0 : is0 e
          · have : (fun p : ({ e : { e : Link4 N N // ¬is0 e } // is1 e } → SU2) ×
                ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2) => glue (fun _ => 1) p.1 p.2 e) =
                fun _ => 1 := funext fun ⟨U1, U23⟩ => by simp [glue, S0, piSplitEquiv, h0]
            rw [this]; exact continuous_const
          · by_cases h1 : is1 ⟨e, h0⟩
            · have : (fun p : ({ e : { e : Link4 N N // ¬is0 e } // is1 e } → SU2) ×
                  ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2) => glue (fun _ => 1) p.1 p.2 e) =
                  fun p => p.1 ⟨⟨e, h0⟩, h1⟩ := funext fun ⟨U1, U23⟩ => by
                simp [glue, S0, S1, piSplitEquiv, h0, h1]
              rw [this]; exact (continuous_apply _).comp continuous_fst
            · have : (fun p : ({ e : { e : Link4 N N // ¬is0 e } // is1 e } → SU2) ×
                  ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2) => glue (fun _ => 1) p.1 p.2 e) =
                  fun p => p.2 ⟨⟨e, h0⟩, h1⟩ := funext fun ⟨U1, U23⟩ => by
                simp [glue, S0, S1, piSplitEquiv, h0, h1]
              rw [this]; exact (continuous_apply _).comp continuous_snd
      have hF1c : Continuous (fun p : ({ e : { e : Link4 N N // ¬is0 e } // is1 e } → SU2) ×
          ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2) => F1 p.1 p.2) :=
        (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun x _ =>
          (continuous_const.sub (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x 1 2))).add
          (continuous_const.sub (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x 1 3)))))).comp hg1
      exact hF1c.mul (hF23_cont.comp continuous_snd)
    have hint_mid : Integrable (fun p : ({ e : { e : Link4 N N // ¬is0 e } // is1 e } → SU2) ×
        ({ e : { e : Link4 N N // ¬is0 e } // ¬is1 e } → SU2) =>
        (∫ U0, F0 U0 p.2 ∂μ0) * (F1 p.1 p.2 * F23 p.2)) (μ1.prod μ23) := by
      have h0 := htot_int.integral_prod_right
      simpa only [hinner1] using h0
    have hF0_int : Integrable (fun p => F1 p.1 p.2 * F23 p.2) (μ1.prod μ23) :=
      hF0_cont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hstepA : (∫ p, (∫ U0, F0 U0 p.2 ∂μ0) * (F1 p.1 p.2 * F23 p.2) ∂(μ1.prod μ23)) ≤
        ∫ p, M2D ^ (N ^ 2) * (F1 p.1 p.2 * F23 p.2) ∂(μ1.prod μ23) :=
      integral_mono hint_mid (hF0_int.const_mul (M2D ^ (N ^ 2)))
        fun p => mul_le_mul_of_nonneg_right (hU0_le p.2) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    refine hstepA.trans ?_
    rw [integral_const_mul, MeasureTheory.integral_prod_symm _ hF0_int]
    have hinner2 : ∀ U23, (∫ U1, F1 U1 U23 * F23 U23 ∂μ1) = (∫ U1, F1 U1 U23 ∂μ1) * F23 U23 :=
      fun U23 => integral_mul_const _ _
    simp_rw [hinner2]
    have hint_23 : Integrable (fun U23 => (∫ U1, F1 U1 U23 ∂μ1) * F23 U23) μ23 := by
      have h0 := hF0_int.integral_prod_right
      simpa only [hinner2] using h0
    have hstepB : (∫ U23, (∫ U1, F1 U1 U23 ∂μ1) * F23 U23 ∂μ23) ≤
        ∫ U23, M2D ^ (N ^ 2) * F23 U23 ∂μ23 :=
      integral_mono hint_23
        ((continuous_const.mul hF23_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun U23 => mul_le_mul_of_nonneg_right (hU1_le U23) (Real.exp_pos _).le
    calc M2D ^ (N ^ 2) * ∫ U23, (∫ U1, F1 U1 U23 ∂μ1) * F23 U23 ∂μ23
        ≤ M2D ^ (N ^ 2) * ∫ U23, M2D ^ (N ^ 2) * F23 U23 ∂μ23 :=
          mul_le_mul_of_nonneg_left hstepB (pow_nonneg hM2D_nn _)
      _ = (M2D ^ (N ^ 2)) ^ 2 * ∫ U23, F23 U23 ∂μ23 := by rw [integral_const_mul]; ring
      _ ≤ (M2D ^ (N ^ 2)) ^ 2 * ((su2DefI1 β) ^ (N ^ 2 - 1)) ^ (N ^ 2) :=
          mul_le_mul_of_nonneg_left hU23_le (sq_nonneg _)

  refine hmain_le.trans ?_
  have hI4_pos : 0 < su2DefI1 (4 * β) := su2DefI1_pos _
  have hIc_pos : 0 < su2DefI1 (redBlackDecCoupling β / 2) := su2DefI1_pos _
  have hIb_pos : 0 < su2DefI1 β := su2DefI1_pos _
  have hIc_le1 : su2DefI1 (redBlackDecCoupling β / 2) ≤ 1 :=
    su2DefI1_le_one (div_nonneg (redBlackDecCoupling_nonneg β) (by norm_num))
  have hIb_le1 : su2DefI1 β ≤ 1 := su2DefI1_le_one hβ.le
  have hrew_L : (M2D ^ (N ^ 2)) ^ 2 * ((su2DefI1 β) ^ (N ^ 2 - 1)) ^ (N ^ 2) =
      (su2DefI1 (4 * β)) ^ (N ^ 4) *
      (su2DefI1 (redBlackDecCoupling β / 2)) ^ (2 * (2 * L ^ 2 - 1) * N ^ 2) *
      (su2DefI1 β) ^ ((N ^ 2 - 1) * N ^ 2) := by
    dsimp only [M2D]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have h4L : 2 * L ^ 2 * (N ^ 2 * 2) = N ^ 4 := by dsimp only [N]; ring
    have h2L : (2 * L ^ 2 - 1) * (N ^ 2 * 2) = 2 * (2 * L ^ 2 - 1) * N ^ 2 := by ring
    rw [h4L, h2L]
  have hrew_R : (su2DefI1 (4 * β) * (su2DefI1 (redBlackDecCoupling β / 2)) ^ (7 / 8 : ℝ) *
        (su2DefI1 β) ^ (15 / 16 : ℝ)) ^ (N ^ 4) =
      (su2DefI1 (4 * β)) ^ (N ^ 4) *
      (su2DefI1 (redBlackDecCoupling β / 2)) ^ ((7 / 8 : ℝ) * (N ^ 4 : ℕ)) *
      (su2DefI1 β) ^ ((15 / 16 : ℝ) * (N ^ 4 : ℕ)) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (_ ^ (7 / 8 : ℝ)), ← Real.rpow_mul hIc_pos.le,
      ← Real.rpow_natCast (_ ^ (15 / 16 : ℝ)), ← Real.rpow_mul hIb_pos.le]
  rw [hrew_L, hrew_R]
  have hIc_cmp : (su2DefI1 (redBlackDecCoupling β / 2)) ^ (2 * (2 * L ^ 2 - 1) * N ^ 2) ≤
      (su2DefI1 (redBlackDecCoupling β / 2)) ^ ((7 / 8 : ℝ) * (N ^ 4 : ℕ)) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge hIc_pos hIc_le1 ?_
    have hL2 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith
    have hcast : ((2 * (2 * L ^ 2 - 1) * N ^ 2 : ℕ) : ℝ) = (2 * (2 * (L : ℝ) ^ 2 - 1)) * (2 * (L : ℝ)) ^ 2 := by
      have h1 : 1 ≤ 2 * L ^ 2 := by nlinarith
      dsimp only [N]; push_cast [h1]; ring
    have hcast4 : ((N ^ 4 : ℕ) : ℝ) = (2 * (L : ℝ)) ^ 4 := by dsimp only [N]; push_cast; ring
    rw [hcast, hcast4]
    nlinarith [sq_nonneg (L : ℝ)]
  have hIb_cmp : (su2DefI1 β) ^ ((N ^ 2 - 1) * N ^ 2) ≤ (su2DefI1 β) ^ ((15 / 16 : ℝ) * (N ^ 4 : ℕ)) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge hIb_pos hIb_le1 ?_
    have hN2 : (16 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ (N : ℝ) := by dsimp only [N]; exact_mod_cast (by omega : 4 ≤ 2 * L)
      nlinarith
    have hcast : (((N ^ 2 - 1) * N ^ 2 : ℕ) : ℝ) = ((N : ℝ) ^ 2 - 1) * (N : ℝ) ^ 2 := by
      have h1 : 1 ≤ N ^ 2 := by dsimp only [N]; nlinarith
      push_cast [h1]; ring
    have hcast4 : ((N ^ 4 : ℕ) : ℝ) = (N : ℝ) ^ 4 := by push_cast; ring
    rw [hcast, hcast4]
    nlinarith [sq_nonneg (N : ℝ)]
  have hprod_le : (su2DefI1 (redBlackDecCoupling β / 2)) ^ (2 * (2 * L ^ 2 - 1) * N ^ 2) *
        (su2DefI1 β) ^ ((N ^ 2 - 1) * N ^ 2) ≤
      (su2DefI1 (redBlackDecCoupling β / 2)) ^ ((7 / 8 : ℝ) * (N ^ 4 : ℕ)) *
        (su2DefI1 β) ^ ((15 / 16 : ℝ) * (N ^ 4 : ℕ)) :=
    mul_le_mul hIc_cmp hIb_cmp (pow_nonneg hIb_pos.le _) (Real.rpow_nonneg hIc_pos.le _)
  rw [mul_assoc (su2DefI1 (4 * β) ^ (N ^ 4)), mul_assoc (su2DefI1 (4 * β) ^ (N ^ 4))]
  exact mul_le_mul_of_nonneg_left hprod_le (pow_nonneg hI4_pos.le _)

theorem wilson4D_local_polymer_peierls_bound (L : ℕ) (hL : 2 ≤ L) [NeZero (2 * L)]
    {β : ℝ} (hβ : 0 < β) (η : ℝ) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (A : Finset (Site4 (2 * L) (2 * L))) :
    wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 η μ ν x U) ≤
      (Real.exp (-β * η) *
        (su2DefI1 (4 * β) * (su2DefI1 (redBlackDecCoupling β / 2)) ^ (7 / 8 : ℝ) *
          (su2DefI1 β) ^ (15 / 16 : ℝ)) /
        (su2DefI1 (6 * β)) ^ (49 / 16 : ℝ)) ^ A.card := by
  let N := 2 * L
  have : NeZero L := ⟨by omega⟩

  have hall_01 : wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) ≤
      (Real.exp (-β * η) *
        (su2DefI1 (4 * β) * (su2DefI1 (redBlackDecCoupling β / 2)) ^ (7 / 8 : ℝ) *
          (su2DefI1 β) ^ (15 / 16 : ℝ)) /
        (su2DefI1 (6 * β)) ^ (49 / 16 : ℝ)) ^ (N ^ 4) := by

    have hV_eq : Fintype.card (Site4 N N) = N ^ 4 := by
      unfold Site4; simp only [Fintype.card_prod, Fintype.card_fin]; ring
    have hdef_exp : ∀ U : Config4 N N,
        wilsonWeight4 β U = Real.exp (β * (6 * (N ^ 4 : ℕ))) * Real.exp (-β * wilsonDefect4 U) := by
      intro U
      unfold wilsonWeight4 wilsonDefect4 wilsonAction4
      rw [← Real.exp_add]
      congr 1
      have hsum1 : (∑ _x : Site4 N N, ∑ _p ∈ plaqPairs4, (1 : ℝ)) = 6 * (N ^ 4 : ℕ) := by
        simp only [Finset.sum_const, Finset.card_univ, hV_eq, nsmul_eq_mul, mul_one]
        have h6 : plaqPairs4.card = 6 := by decide
        rw [h6]; push_cast; ring
      have hsub : (∑ x : Site4 N N, ∑ p ∈ plaqPairs4, (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))) =
          6 * (N ^ 4 : ℕ) - ∑ x : Site4 N N, ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2) := by
        simp_rw [Finset.sum_sub_distrib, hsum1]
      rw [hsub]; ring
    have hpart_eq : wilsonPartition4 N N β = Real.exp (β * (6 * (N ^ 4 : ℕ))) * wilsonDefPartition4 N N β := by
      unfold wilsonPartition4 wilsonDefPartition4
      simp_rw [hdef_exp]
      rw [integral_const_mul]
    have hE_def : wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) =
        (wilsonDefPartition4 N N β)⁻¹ *
          ∫ U : Config4 N N, (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) *
            Real.exp (-β * wilsonDefect4 U) ∂configHaar4 N N := by
      unfold wilsonExpect4
      rw [hpart_eq]
      have hpt : (fun U => (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) * wilsonWeight4 β U) =
          fun U => Real.exp (β * (6 * (N ^ 4 : ℕ))) *
            ((∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) * Real.exp (-β * wilsonDefect4 U)) := by
        funext U; rw [hdef_exp]; ring
      rw [hpt, integral_const_mul, mul_inv]
      have hne : Real.exp (β * (6 * (N ^ 4 : ℕ))) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne]
    rw [hE_def]

    have hnum_le : (∫ U : Config4 N N, (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) *
          Real.exp (-β * wilsonDefect4 U) ∂configHaar4 N N) ≤
        Real.exp (-β * η) ^ (N ^ 4) *
          (su2DefI1 (4 * β) * (su2DefI1 (redBlackDecCoupling β / 2)) ^ (7 / 8 : ℝ) *
            (su2DefI1 β) ^ (15 / 16 : ℝ)) ^ (N ^ 4) := by
      have hpt_le : ∀ U : Config4 N N,
          (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) * Real.exp (-β * wilsonDefect4 U) ≤
            Real.exp (-β * η) ^ (N ^ 4) *
              Real.exp (-β * ∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1),
                (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))) := by
        intro U
        by_cases hall : ∀ y : Site4 N N, η ≤ 1 - SU2.normTrace (plaquetteHol4 U y 0 1)
        · have hprod1 : (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) = 1 :=
            Finset.prod_eq_one fun y _ => by unfold plaqDefInd4 plaqFun4 roughStep; simp [hall y]
          rw [hprod1, one_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hsplit_d : wilsonDefect4 U =
              (∑ x : Site4 N N, (1 - SU2.normTrace (plaquetteHol4 U x 0 1))) +
              (∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1),
                (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))) := by
            unfold wilsonDefect4
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hmem : ((0, 1) : Fin 4 × Fin 4) ∈ plaqPairs4 := by decide
            exact (Finset.add_sum_erase plaqPairs4 _ hmem).symm
          have hsum01 : (N ^ 4 : ℕ) * η ≤ ∑ x : Site4 N N, (1 - SU2.normTrace (plaquetteHol4 U x 0 1)) := by
            have := Finset.sum_le_sum (s := Finset.univ) fun x (_ : x ∈ Finset.univ) => hall x
            simpa [hV_eq, nsmul_eq_mul] using this
          rw [hsplit_d]; nlinarith
        · push Not at hall
          obtain ⟨y0, hy0⟩ := hall
          have hprod0 : (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ y0) (by unfold plaqDefInd4 plaqFun4 roughStep; simp [not_le.mpr hy0])
          rw [hprod0, zero_mul]
          exact mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le
      have hint_L : Integrable (fun U : Config4 N N =>
          (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) * Real.exp (-β * wilsonDefect4 U)) (configHaar4 N N) := by
        have hm : Measurable (fun U : Config4 N N =>
            (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) * Real.exp (-β * wilsonDefect4 U)) :=
          (Finset.measurable_prod _ fun y _ => plaqFun4_measurable (roughStep_measurable η) 0 1 y).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun x _ =>
              continuous_finsetSum plaqPairs4 fun p _ => continuous_const.sub
                (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2))))).measurable
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun U => ?_)
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, abs_of_pos (Real.exp_pos _)]
        have h1 : ∏ y : Site4 N N, |plaqDefInd4 η 0 1 y U| ≤ 1 :=
          prod_le_one_real _ _ (fun _ _ => abs_nonneg _) (fun y _ => by
            rw [abs_of_nonneg (plaqDefInd4_nonneg _ _ _ _ _)]; exact roughStep_le_one _ _)
        have h2 : Real.exp (-β * wilsonDefect4 U) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hd0 : 0 ≤ wilsonDefect4 U := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun p _ => by
            have : SU2.normTrace (plaquetteHol4 U x p.1 p.2) ≤ 1 :=
              (abs_le.mp (SU2.abs_coord_le_one (plaquetteHol4 U x p.1 p.2) 0)).2
            linarith
          nlinarith
        nlinarith [Finset.prod_nonneg (s := Finset.univ) fun y (_ : y ∈ Finset.univ) => abs_nonneg (plaqDefInd4 η 0 1 y U),
          Real.exp_pos (-β * wilsonDefect4 U)]
      have hint_R : Integrable (fun U : Config4 N N =>
          Real.exp (-β * η) ^ (N ^ 4) *
            Real.exp (-β * ∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1),
              (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)))) (configHaar4 N N) :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum Finset.univ fun x _ => continuous_finsetSum _ fun p _ =>
            continuous_const.sub (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2)))))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc (∫ U : Config4 N N, (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) *
              Real.exp (-β * wilsonDefect4 U) ∂configHaar4 N N)
          ≤ ∫ U : Config4 N N, Real.exp (-β * η) ^ (N ^ 4) *
              Real.exp (-β * ∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1),
                (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))) ∂configHaar4 N N :=
            integral_mono hint_L hint_R hpt_le
        _ = Real.exp (-β * η) ^ (N ^ 4) *
              ∫ U : Config4 N N, Real.exp (-β * ∑ x : Site4 N N, ∑ p ∈ plaqPairs4.erase (0, 1),
                (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))) ∂configHaar4 N N := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (wilson4D_five_plane_redblack_upper L hL hβ) (pow_nonneg (Real.exp_pos _).le _)

    have hden_ge : ((su2DefI1 (6 * β)) ^ (49 / 16 : ℝ)) ^ (N ^ 4) ≤ wilsonDefPartition4 N N β := by
      have hpb := wilson4D_peierls_bogoliubov_free_energy L L hβ (by linarith : 0 < 6 * β)
      have hcancel : 6 * β * (1 - su2MeanCos (6 * β)) + (6 * β) * su2MeanCos (6 * β) -
            Real.log ((2 / Real.pi) * su2Z1 (6 * β)) = -Real.log (su2DefI1 (6 * β)) := by
        unfold su2DefI1
        have hz : 0 < (2 / Real.pi) * su2Z1 (6 * β) := by
          rw [← (su2VMNorm_and_mean_eq_weyl (6 * β)).1]; exact su2VMNorm_pos _
        rw [Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp]; ring
      rw [hcancel] at hpb
      unfold wilsonDefFreeEnergy4 at hpb
      have hvol : (6 * (((2 * L) ^ 3 * (2 * L) : ℕ) : ℝ)) = 6 * ((N ^ 4 : ℕ) : ℝ) := by
        dsimp only [N]; push_cast; ring
      rw [hvol] at hpb
      have hVpos : (0 : ℝ) < (N ^ 4 : ℕ) := by dsimp only [N]; positivity
      have hlog_ge : ((49 / 16 : ℝ) * (N ^ 4 : ℕ)) * Real.log (su2DefI1 (6 * β)) ≤
          Real.log (wilsonDefPartition4 N N β) := by
        have h1 : -(1 / (6 * (N ^ 4 : ℕ))) * Real.log (wilsonDefPartition4 N N β) ≤
            (49 / 96 : ℝ) * (-Real.log (su2DefI1 (6 * β))) := hpb
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 6 * (N ^ 4 : ℕ))
        have hL6 : (6 * ((N ^ 4 : ℕ) : ℝ)) * (-(1 / (6 * ((N ^ 4 : ℕ) : ℝ))) * Real.log (wilsonDefPartition4 N N β)) =
            -Real.log (wilsonDefPartition4 N N β) := by field_simp [hVpos.ne']
        have hR6 : (6 * ((N ^ 4 : ℕ) : ℝ)) * ((49 / 96 : ℝ) * -Real.log (su2DefI1 (6 * β))) =
            -((49 / 16 : ℝ) * ((N ^ 4 : ℕ) : ℝ)) * Real.log (su2DefI1 (6 * β)) := by ring
        rw [hL6, hR6] at hmul; linarith
      have hexp := Real.exp_le_exp.mpr hlog_ge
      rw [Real.exp_log (wilsonDefPartition4_pos N N β)] at hexp
      refine (le_of_eq ?_).trans hexp
      rw [← Real.rpow_natCast, ← Real.rpow_mul (su2DefI1_pos _).le, Real.rpow_def_of_pos (su2DefI1_pos _)]
      congr 1; ring
    have hden_pos : 0 < ((su2DefI1 (6 * β)) ^ (49 / 16 : ℝ)) ^ (N ^ 4) :=
      pow_pos (Real.rpow_pos_of_pos (su2DefI1_pos _) _) _
    calc (wilsonDefPartition4 N N β)⁻¹ *
          ∫ U : Config4 N N, (∏ y : Site4 N N, plaqDefInd4 η 0 1 y U) *
            Real.exp (-β * wilsonDefect4 U) ∂configHaar4 N N
        ≤ (((su2DefI1 (6 * β)) ^ (49 / 16 : ℝ)) ^ (N ^ 4))⁻¹ *
            (Real.exp (-β * η) ^ (N ^ 4) *
              (su2DefI1 (4 * β) * (su2DefI1 (redBlackDecCoupling β / 2)) ^ (7 / 8 : ℝ) *
                (su2DefI1 β) ^ (15 / 16 : ℝ)) ^ (N ^ 4)) :=
          mul_le_mul (inv_anti₀ hden_pos hden_ge) hnum_le
            (integral_nonneg fun U => mul_nonneg (Finset.prod_nonneg fun _ _ => plaqDefInd4_nonneg _ _ _ _ _) (Real.exp_pos _).le)
            (inv_nonneg.mpr hden_pos.le)
      _ = _ := by rw [div_pow, mul_pow]; ring

  refine wilson4D_peierls_of_all_rough L hL hβ.le ?_ hall_01 hμν A
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (su2DefI1_pos _).le
    (Real.rpow_nonneg (su2DefI1_pos _).le _)) (Real.rpow_nonneg (su2DefI1_pos _).le _)))
    (Real.rpow_nonneg (su2DefI1_pos _).le _)

theorem wilson4D_rough_plaquette_bound (L : ℕ) (hL : 2 ≤ L) [NeZero (2 * L)]
    {μ ν : Fin 4} (hμν : μ ≠ ν) (A : Finset (Site4 (2 * L) (2 * L))) :
    (∀ {β : ℝ}, 8 ≤ β → ∀ η : ℝ,
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 η μ ν x U) ≤
        (6500 * β ^ (3 / 8 : ℝ) * Real.exp (-β * η)) ^ A.card) ∧
    (∀ {β : ℝ}, 8 ≤ β →
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 (3 / 2) μ ν x U) ≤
        (1 / 10 : ℝ) ^ A.card) ∧
    (∀ {β : ℝ}, 10 ≤ β →
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 1 μ ν x U) ≤
        (3 / 4 : ℝ) ^ A.card) ∧
    (∀ {β : ℝ}, 12 ≤ β →
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 1 μ ν x U) ≤
        (1 / 9 : ℝ) ^ A.card) ∧
    (∀ {β : ℝ}, 15 ≤ β →
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 1 μ ν x U) ≤
        (1 / 180 : ℝ) ^ A.card ∧
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 (3 / 2) μ ν x U) ≤
        (1 / 300000 : ℝ) ^ A.card) := by

  have hbase : ∀ {β : ℝ}, 8 ≤ β → ∀ η : ℝ,
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 η μ ν x U) ≤
        (6500 * β ^ (3 / 8 : ℝ) * Real.exp (-β * η)) ^ A.card := by
    intro β hβ8 η
    have hβ : 0 < β := by linarith
    refine (wilson4D_local_polymer_peierls_bound L hL hβ η hμν A).trans ?_
    refine pow_le_pow_left₀ ?_ ?_ A.card
    · exact div_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (su2DefI1_pos _).le
        (Real.rpow_nonneg (su2DefI1_pos _).le _)) (Real.rpow_nonneg (su2DefI1_pos _).le _)))
        (Real.rpow_nonneg (su2DefI1_pos _).le _)

    have hc1_ge : (2 / 5 : ℝ) * β ≤ redBlackDecCoupling β / 2 := by
      unfold redBlackDecCoupling
      have hvm : su2VMNorm (4 * β) = Real.exp (4 * β) * su2DefI1 (4 * β) := by
        unfold su2DefI1; rw [← (su2VMNorm_and_mean_eq_weyl (4 * β)).1, ← mul_assoc,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [hvm, Real.log_mul (Real.exp_pos _).ne' (su2DefI1_pos _).ne', Real.log_exp]

      have hI4_lb := su2DefI1_lower_ge32 (by linarith : (32 : ℝ) ≤ 4 * β)
      have hpi_lt : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
      have hcoef : (1 / 2 : ℝ) ≤ (2 / Real.pi) * (9 / 10) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
        nlinarith [Real.pi_pos]
      have hlow : (1 / 2 : ℝ) / ((4 * β) * Real.sqrt (4 * β)) ≤ su2DefI1 (4 * β) :=
        le_trans (div_le_div_of_nonneg_right hcoef (by positivity)) hI4_lb
      have hexp_le : Real.exp (-(4 / 5 : ℝ) * β) ≤ (1 / 2 : ℝ) / ((4 * β) * Real.sqrt (4 * β)) := by
        rw [le_div_iff₀ (by positivity), show -(4 / 5 : ℝ) * β = -((4 / 5 : ℝ) * β) by ring,
          Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
        have he6 : (403 : ℝ) ≤ Real.exp 6 := by
          have h1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [h6]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 6)
        have hrem : (1 + ((4 / 5 : ℝ) * β - 6) / 4) ^ 4 ≤ Real.exp ((4 / 5 : ℝ) * β - 6) := by
          have h4 : Real.exp ((4 / 5 : ℝ) * β - 6) = (Real.exp (((4 / 5 : ℝ) * β - 6) / 4)) ^ 4 := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
          rw [h4]
          exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (((4 / 5 : ℝ) * β - 6) / 4)]) 4
        have hexp_ge : 403 * (1 + ((4 / 5 : ℝ) * β - 6) / 4) ^ 4 ≤ Real.exp ((4 / 5 : ℝ) * β) := by
          have hadd : Real.exp ((4 / 5 : ℝ) * β) = Real.exp 6 * Real.exp ((4 / 5 : ℝ) * β - 6) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hadd]
          exact mul_le_mul he6 hrem (by positivity) (by positivity)
        have hpoly : (2 * (4 * β) * Real.sqrt (4 * β)) ^ 2 ≤ (403 * (1 + ((4 / 5 : ℝ) * β - 6) / 4) ^ 4) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 4 * β)]
          set u : ℝ := β - 8
          have hu : 0 ≤ u := by dsimp only [u]; linarith
          have hβu : β = 8 + u := by dsimp only [u]; ring
          rw [hβu]
          have hlin : (11 / 10 + u / 5 : ℝ) = 1 + ((4 / 5 : ℝ) * (8 + u) - 6) / 4 := by ring
          rw [← hlin]

          have hpow4 : (14641 / 10000 : ℝ) + (10648 / 10000) * u + (2904 / 10000) * u ^ 2 ≤
              (11 / 10 + u / 5) ^ 4 := by
            nlinarith [sq_nonneg u, pow_nonneg hu 3, pow_nonneg hu 4]
          have hsq403 : (403 * ((14641 / 10000 : ℝ) + (10648 / 10000) * u + (2904 / 10000) * u ^ 2)) ^ 2 ≤
              (403 * (11 / 10 + u / 5) ^ 4) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hpow4 (by norm_num)) 2
          nlinarith [sq_nonneg u, pow_nonneg hu 3, pow_nonneg hu 4]
        have hsqrt_le : 2 * (4 * β) * Real.sqrt (4 * β) ≤ 403 * (1 + ((4 / 5 : ℝ) * β - 6) / 4) ^ 4 := by
          by_contra hlt
          push Not at hlt
          have hsum_pos : 0 < 2 * (4 * β) * Real.sqrt (4 * β) + 403 * (1 + ((4 / 5 : ℝ) * β - 6) / 4) ^ 4 := by
            have : 0 ≤ 1 + ((4 / 5 : ℝ) * β - 6) / 4 := by linarith
            positivity
          nlinarith [hpoly, mul_pos (sub_pos.mpr hlt) hsum_pos]
        linarith
      have hlog_ge : -(4 / 5 : ℝ) * β ≤ Real.log (su2DefI1 (4 * β)) := by
        rw [← Real.log_exp (-(4 / 5 : ℝ) * β)]
        exact Real.log_le_log (Real.exp_pos _) (hexp_le.trans hlow)
      linarith

    have hU4 := su2DefI1_upper_all_pos (by linarith : 0 < 4 * β)
    have hUc : su2DefI1 (redBlackDecCoupling β / 2) ≤
        (2 * Real.sqrt 2 / Real.pi) / (((2 / 5 : ℝ) * β) * Real.sqrt ((2 / 5 : ℝ) * β)) :=
      (su2DefI1_anti hc1_ge).trans (su2DefI1_upper_all_pos (by linarith : 0 < (2 / 5 : ℝ) * β))
    have hUb := su2DefI1_upper_all_pos hβ
    have hL6 := su2DefI1_lower_ge32 (by linarith : (32 : ℝ) ≤ 6 * β)

    have hpow32 : ∀ x : ℝ, 0 < x → x * Real.sqrt x = x ^ (3 / 2 : ℝ) := fun x hx => by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]
    rw [hpow32 (4 * β) (by linarith)] at hU4
    rw [hpow32 ((2 / 5 : ℝ) * β) (by linarith)] at hUc
    rw [hpow32 β hβ] at hUb
    rw [hpow32 (6 * β) (by linarith)] at hL6
    set A_ub : ℝ := 2 * Real.sqrt 2 / Real.pi
    set A_lb : ℝ := (2 / Real.pi) * (9 / 10)
    have hA_ub_pos : 0 < A_ub := by dsimp only [A_ub]; positivity
    have hA_lb_pos : 0 < A_lb := by dsimp only [A_lb]; positivity
    have hnum_comb :
        su2DefI1 (4 * β) * (su2DefI1 (redBlackDecCoupling β / 2)) ^ (7 / 8 : ℝ) * (su2DefI1 β) ^ (15 / 16 : ℝ) ≤
        (A_ub / (4 * β) ^ (3 / 2 : ℝ)) * (A_ub / ((2 / 5 : ℝ) * β) ^ (3 / 2 : ℝ)) ^ (7 / 8 : ℝ) *
          (A_ub / β ^ (3 / 2 : ℝ)) ^ (15 / 16 : ℝ) := by
      have h1 : (su2DefI1 (redBlackDecCoupling β / 2)) ^ (7 / 8 : ℝ) ≤
          (A_ub / ((2 / 5 : ℝ) * β) ^ (3 / 2 : ℝ)) ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow (su2DefI1_pos _).le hUc (by norm_num)
      have h2 : (su2DefI1 β) ^ (15 / 16 : ℝ) ≤ (A_ub / β ^ (3 / 2 : ℝ)) ^ (15 / 16 : ℝ) :=
        Real.rpow_le_rpow (su2DefI1_pos _).le hUb (by norm_num)
      exact mul_le_mul (mul_le_mul hU4 h1 (Real.rpow_nonneg (su2DefI1_pos _).le _) (by positivity))
        h2 (Real.rpow_nonneg (su2DefI1_pos _).le _) (by positivity)
    have hden_comb : (A_lb / (6 * β) ^ (3 / 2 : ℝ)) ^ (49 / 16 : ℝ) ≤ (su2DefI1 (6 * β)) ^ (49 / 16 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hL6 (by norm_num)
    have hrat_le :
        (su2DefI1 (4 * β) * (su2DefI1 (redBlackDecCoupling β / 2)) ^ (7 / 8 : ℝ) * (su2DefI1 β) ^ (15 / 16 : ℝ)) /
          (su2DefI1 (6 * β)) ^ (49 / 16 : ℝ) ≤
        ((A_ub / (4 * β) ^ (3 / 2 : ℝ)) * (A_ub / ((2 / 5 : ℝ) * β) ^ (3 / 2 : ℝ)) ^ (7 / 8 : ℝ) *
          (A_ub / β ^ (3 / 2 : ℝ)) ^ (15 / 16 : ℝ)) /
          (A_lb / (6 * β) ^ (3 / 2 : ℝ)) ^ (49 / 16 : ℝ) :=
      div_le_div₀ (by positivity) hnum_comb (Real.rpow_pos_of_pos (by positivity) _) hden_comb

    set K_raw : ℝ :=
      (A_ub / (4 : ℝ) ^ (3 / 2 : ℝ)) * (A_ub / (2 / 5 : ℝ) ^ (3 / 2 : ℝ)) ^ (7 / 8 : ℝ) *
        A_ub ^ (15 / 16 : ℝ) / (A_lb / (6 : ℝ) ^ (3 / 2 : ℝ)) ^ (49 / 16 : ℝ)
    have hK_eq :
        ((A_ub / (4 * β) ^ (3 / 2 : ℝ)) * (A_ub / ((2 / 5 : ℝ) * β) ^ (3 / 2 : ℝ)) ^ (7 / 8 : ℝ) *
          (A_ub / β ^ (3 / 2 : ℝ)) ^ (15 / 16 : ℝ)) /
          (A_lb / (6 * β) ^ (3 / 2 : ℝ)) ^ (49 / 16 : ℝ) = K_raw * β ^ (3 / 8 : ℝ) := by
      have hsplit_r : ∀ a : ℝ, 0 < a → (a * β) ^ (3 / 2 : ℝ) = a ^ (3 / 2 : ℝ) * β ^ (3 / 2 : ℝ) :=
        fun a ha => Real.mul_rpow ha.le hβ.le
      rw [hsplit_r 4 (by norm_num), hsplit_r (2 / 5) (by norm_num),
        hsplit_r 6 (by norm_num)]
      have hdiv_r : ∀ (x y p : ℝ), 0 ≤ x → 0 ≤ y → (x / y) ^ p = x ^ p / y ^ p :=
        fun x y p hx hy => Real.div_rpow hx hy p
      rw [hdiv_r A_ub ((2 / 5 : ℝ) ^ (3 / 2 : ℝ) * β ^ (3 / 2 : ℝ)) (7 / 8) hA_ub_pos.le (by positivity),
        hdiv_r A_ub (β ^ (3 / 2 : ℝ)) (15 / 16) hA_ub_pos.le (by positivity),
        hdiv_r A_lb ((6 : ℝ) ^ (3 / 2 : ℝ) * β ^ (3 / 2 : ℝ)) (49 / 16) hA_lb_pos.le (by positivity),
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ (2 / 5 : ℝ) ^ (3 / 2 : ℝ)) (by positivity : (0 : ℝ) ≤ β ^ (3 / 2 : ℝ)),
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ (6 : ℝ) ^ (3 / 2 : ℝ)) (by positivity : (0 : ℝ) ≤ β ^ (3 / 2 : ℝ)),
        ← Real.rpow_mul hβ.le, ← Real.rpow_mul hβ.le, ← Real.rpow_mul hβ.le]
      rw [show (3 / 2 : ℝ) * (7 / 8 : ℝ) = 21 / 16 by norm_num,
        show (3 / 2 : ℝ) * (15 / 16 : ℝ) = 45 / 32 by norm_num,
        show (3 / 2 : ℝ) * (49 / 16 : ℝ) = 147 / 32 by norm_num]
      have hb1 : β ^ (3 / 2 : ℝ) * β ^ (21 / 16 : ℝ) * β ^ (45 / 32 : ℝ) = β ^ (135 / 32 : ℝ) := by
        rw [← Real.rpow_add hβ, ← Real.rpow_add hβ]; congr 1; norm_num
      have hb2 : β ^ (147 / 32 : ℝ) / β ^ (135 / 32 : ℝ) = β ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_sub hβ]; congr 1; norm_num
      calc A_ub / ((4 : ℝ) ^ (3 / 2 : ℝ) * β ^ (3 / 2 : ℝ)) *
            (A_ub ^ (7 / 8 : ℝ) / (((2 / 5 : ℝ) ^ (3 / 2 : ℝ)) ^ (7 / 8 : ℝ) * β ^ (21 / 16 : ℝ))) *
            (A_ub ^ (15 / 16 : ℝ) / β ^ (45 / 32 : ℝ)) /
            (A_lb ^ (49 / 16 : ℝ) / (((6 : ℝ) ^ (3 / 2 : ℝ)) ^ (49 / 16 : ℝ) * β ^ (147 / 32 : ℝ)))
          = K_raw * (β ^ (147 / 32 : ℝ) / (β ^ (3 / 2 : ℝ) * β ^ (21 / 16 : ℝ) * β ^ (45 / 32 : ℝ))) := by
              dsimp only [K_raw]
              rw [hdiv_r A_ub ((2 / 5 : ℝ) ^ (3 / 2 : ℝ)) (7 / 8) hA_ub_pos.le (by positivity),
                hdiv_r A_lb ((6 : ℝ) ^ (3 / 2 : ℝ)) (49 / 16) hA_lb_pos.le (by positivity)]
              simp only [div_eq_mul_inv, mul_inv, inv_inv]
              ring
        _ = K_raw * β ^ (3 / 8 : ℝ) := by rw [hb1, hb2]
    have hK_le : K_raw ≤ 6500 := by
      suffices h32 : K_raw ^ (32 : ℕ) ≤ (6500 : ℝ) ^ (32 : ℕ) from
        le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h32
      have hK32 : K_raw ^ (32 : ℕ) =
          (Real.pi / 2) ^ (8 : ℕ) * (2 : ℝ) ^ (45 : ℕ) * ((10 / 9 : ℝ) ^ (98 : ℕ)) *
            ((5 / 2 : ℝ) ^ (42 : ℕ)) * (6 : ℝ) ^ (147 : ℕ) / (4 : ℝ) ^ (48 : ℕ) := by
        dsimp only [K_raw]
        rw [div_pow, mul_pow, mul_pow, div_pow, ← Real.rpow_natCast (_ ^ (7 / 8 : ℝ)),
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (A_ub ^ (15 / 16 : ℝ)),
          ← Real.rpow_mul hA_ub_pos.le, ← Real.rpow_natCast (_ ^ (49 / 16 : ℝ)),
          ← Real.rpow_mul (by positivity)]
        have e1 : (7 / 8 : ℝ) * ((32 : ℕ) : ℝ) = ((28 : ℕ) : ℝ) := by norm_num
        have e2 : (15 / 16 : ℝ) * ((32 : ℕ) : ℝ) = ((30 : ℕ) : ℝ) := by norm_num
        have e3 : (49 / 16 : ℝ) * ((32 : ℕ) : ℝ) = ((98 : ℕ) : ℝ) := by norm_num
        rw [e1, e2, e3, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
          div_pow A_ub ((2 / 5 : ℝ) ^ (3 / 2 : ℝ)) 28,
          div_pow A_lb ((6 : ℝ) ^ (3 / 2 : ℝ)) 98,
          ← Real.rpow_natCast ((4 : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 / 5 : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((6 : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_mul (by norm_num)]
        have e4 : (3 / 2 : ℝ) * ((32 : ℕ) : ℝ) = ((48 : ℕ) : ℝ) := by norm_num
        have e5 : (3 / 2 : ℝ) * ((28 : ℕ) : ℝ) = ((42 : ℕ) : ℝ) := by norm_num
        have e6 : (3 / 2 : ℝ) * ((98 : ℕ) : ℝ) = ((147 : ℕ) : ℝ) := by norm_num
        rw [e4, e5, e6, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
        dsimp only [A_ub, A_lb]
        have hsq2 : (Real.sqrt 2) ^ (90 : ℕ) = (2 : ℝ) ^ (45 : ℕ) := by
          rw [show (90 : ℕ) = 2 * 45 by norm_num, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hAub : (2 * Real.sqrt 2 / Real.pi) ^ (32 : ℕ) * (2 * Real.sqrt 2 / Real.pi) ^ (28 : ℕ) *
            (2 * Real.sqrt 2 / Real.pi) ^ (30 : ℕ) = (2 / Real.pi) ^ (90 : ℕ) * (2 : ℝ) ^ (45 : ℕ) := by
          rw [← pow_add, ← pow_add, show 32 + 28 + 30 = 90 by norm_num,
            show 2 * Real.sqrt 2 / Real.pi = (2 / Real.pi) * Real.sqrt 2 by ring, mul_pow, hsq2]
        have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
        rw [div_mul_div_comm, div_mul_eq_mul_div, hAub]
        rw [mul_pow, show (2 / Real.pi) ^ (98 : ℕ) = (2 / Real.pi) ^ (90 : ℕ) * (2 / Real.pi) ^ (8 : ℕ) by
          rw [← pow_add]]
        have h2pi0 : (2 / Real.pi) ^ (90 : ℕ) ≠ 0 := by positivity
        have h2pi8 : (2 / Real.pi) ^ (8 : ℕ) ≠ 0 := by positivity
        field_simp [hpi0, h2pi0, h2pi8]
      rw [hK32]
      have hpi_ub : Real.pi / 2 ≤ 79 / 50 := by linarith [Real.pi_lt_d4]
      have hpi8 : (Real.pi / 2) ^ (8 : ℕ) ≤ (79 / 50 : ℝ) ^ (8 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hpi_ub 8
      have hprime : (79 / 50 : ℝ) ^ (8 : ℕ) * (2 : ℝ) ^ (45 : ℕ) * ((10 / 9 : ℝ) ^ (98 : ℕ)) *
            ((5 / 2 : ℝ) ^ (42 : ℕ)) * (6 : ℝ) ^ (147 : ℕ) / (4 : ℝ) ^ (48 : ℕ) =
          ((79 / 50 : ℝ) ^ (8 : ℕ) * (20 : ℝ) ^ (44 : ℕ) / (3 : ℝ) ^ (49 : ℕ)) *
            ((2 : ℝ) ^ (64 : ℕ) * (5 : ℝ) ^ (96 : ℕ)) := by
        have h10 : (10 / 9 : ℝ) ^ (98 : ℕ) = (2 : ℝ) ^ (98 : ℕ) * (5 : ℝ) ^ (98 : ℕ) / (3 : ℝ) ^ (196 : ℕ) := by
          rw [div_pow, show (10 : ℝ) = 2 * 5 by norm_num, mul_pow,
            show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, ← pow_mul]
        have h52 : (5 / 2 : ℝ) ^ (42 : ℕ) = (5 : ℝ) ^ (42 : ℕ) / (2 : ℝ) ^ (42 : ℕ) := div_pow _ _ _
        have h6 : (6 : ℝ) ^ (147 : ℕ) = (2 : ℝ) ^ (147 : ℕ) * (3 : ℝ) ^ (147 : ℕ) := by
          rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
        have h4 : (4 : ℝ) ^ (48 : ℕ) = (2 : ℝ) ^ (96 : ℕ) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul]
        have h20 : (20 : ℝ) ^ (44 : ℕ) = (2 : ℝ) ^ (88 : ℕ) * (5 : ℝ) ^ (44 : ℕ) := by
          rw [show (20 : ℝ) = 2 ^ (2 : ℕ) * 5 by norm_num, mul_pow, ← pow_mul]
        rw [h10, h52, h6, h4, h20]
        have h3a : (3 : ℝ) ^ (196 : ℕ) = (3 : ℝ) ^ (147 : ℕ) * (3 : ℝ) ^ (49 : ℕ) := by
          rw [← pow_add]
        rw [h3a]
        field_simp
      have h6500 : (6500 : ℝ) ^ (32 : ℕ) = (13 : ℝ) ^ (32 : ℕ) * ((2 : ℝ) ^ (64 : ℕ) * (5 : ℝ) ^ (96 : ℕ)) := by
        rw [show (6500 : ℝ) = 13 * (2 ^ (2 : ℕ) * 5 ^ (3 : ℕ)) by norm_num, mul_pow, mul_pow,
          ← pow_mul, ← pow_mul]
      have hfast : (79 / 50 : ℝ) ^ (8 : ℕ) * (20 : ℝ) ^ (44 : ℕ) / (3 : ℝ) ^ (49 : ℕ) ≤ (13 : ℝ) ^ (32 : ℕ) := by
        rw [div_le_iff₀ (by positivity)]
        norm_num
      calc (Real.pi / 2) ^ (8 : ℕ) * (2 : ℝ) ^ (45 : ℕ) * ((10 / 9 : ℝ) ^ (98 : ℕ)) *
            ((5 / 2 : ℝ) ^ (42 : ℕ)) * (6 : ℝ) ^ (147 : ℕ) / (4 : ℝ) ^ (48 : ℕ)
          ≤ (79 / 50 : ℝ) ^ (8 : ℕ) * (2 : ℝ) ^ (45 : ℕ) * ((10 / 9 : ℝ) ^ (98 : ℕ)) *
            ((5 / 2 : ℝ) ^ (42 : ℕ)) * (6 : ℝ) ^ (147 : ℕ) / (4 : ℝ) ^ (48 : ℕ) := by
            gcongr
        _ = ((79 / 50 : ℝ) ^ (8 : ℕ) * (20 : ℝ) ^ (44 : ℕ) / (3 : ℝ) ^ (49 : ℕ)) *
            ((2 : ℝ) ^ (64 : ℕ) * (5 : ℝ) ^ (96 : ℕ)) := hprime
        _ ≤ (13 : ℝ) ^ (32 : ℕ) * ((2 : ℝ) ^ (64 : ℕ) * (5 : ℝ) ^ (96 : ℕ)) :=
            mul_le_mul_of_nonneg_right hfast (by positivity)
        _ = (6500 : ℝ) ^ (32 : ℕ) := h6500.symm
    rw [mul_div_assoc]
    have hstep : Real.exp (-β * η) *
        (su2DefI1 (4 * β) * (su2DefI1 (redBlackDecCoupling β / 2)) ^ (7 / 8 : ℝ) * (su2DefI1 β) ^ (15 / 16 : ℝ) /
          (su2DefI1 (6 * β)) ^ (49 / 16 : ℝ)) ≤
        Real.exp (-β * η) * (6500 * β ^ (3 / 8 : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact hrat_le.trans (by rw [hK_eq]; exact mul_le_mul_of_nonneg_right hK_le (by positivity))
    linarith

  have hmono : ∀ {β₀ β η : ℝ}, 0 < β₀ → β₀ ≤ β → (3 / 8 : ℝ) ≤ β₀ * η →
      6500 * β ^ (3 / 8 : ℝ) * Real.exp (-β * η) ≤ 6500 * β₀ ^ (3 / 8 : ℝ) * Real.exp (-β₀ * η) := by
    intro β₀ β η hβ₀ hle hslope
    have hβ : 0 < β := lt_of_lt_of_le hβ₀ hle
    have hlog_le : (3 / 8 : ℝ) * Real.log (β / β₀) ≤ (β - β₀) * η := by
      have h1 : Real.log (β / β₀) ≤ β / β₀ - 1 := Real.log_le_sub_one_of_pos (div_pos hβ hβ₀)
      have h2 : (3 / 8 : ℝ) * (β / β₀ - 1) ≤ (β - β₀) * η := by
        have hrew : β / β₀ - 1 = (β - β₀) / β₀ := by field_simp [hβ₀.ne']
        rw [hrew, show (3 / 8 : ℝ) * ((β - β₀) / β₀) = (β - β₀) * ((3 / 8 : ℝ) / β₀) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [div_le_iff₀ hβ₀]; linarith
      linarith
    have hexp_ratio : (β / β₀) ^ (3 / 8 : ℝ) ≤ Real.exp ((β - β₀) * η) := by
      rw [Real.rpow_def_of_pos (div_pos hβ hβ₀), mul_comm]
      exact Real.exp_le_exp.mpr hlog_le
    rw [Real.div_rpow hβ.le hβ₀.le, div_le_iff₀ (Real.rpow_pos_of_pos hβ₀ _)] at hexp_ratio
    have hmul := mul_le_mul_of_nonneg_right hexp_ratio (Real.exp_pos (-β * η)).le
    have hcomb : Real.exp ((β - β₀) * η) * Real.exp (-β * η) = Real.exp (-β₀ * η) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrew : Real.exp ((β - β₀) * η) * β₀ ^ (3 / 8 : ℝ) * Real.exp (-β * η) =
        β₀ ^ (3 / 8 : ℝ) * Real.exp (-β₀ * η) := by rw [mul_comm _ (β₀ ^ (3 / 8 : ℝ)), mul_assoc, hcomb]
    rw [hrew] at hmul
    linarith
  have he_lo : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he8_lo : (2980 : ℝ) ≤ Real.exp 8 := by
    rw [show Real.exp 8 = (Real.exp 1) ^ (8 : ℕ) by rw [← Real.exp_natCast_mul]; norm_num]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he_lo 8)
  have he9_lo : (8100 : ℝ) ≤ Real.exp 9 := by
    rw [show Real.exp 9 = (Real.exp 1) ^ (9 : ℕ) by rw [← Real.exp_natCast_mul]; norm_num]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he_lo 9)
  have hcert_eval : ∀ {β₀ β η target : ℝ}, 8 ≤ β₀ → β₀ ≤ β → (3 / 8 : ℝ) ≤ β₀ * η →
      6500 * β₀ ^ (3 / 8 : ℝ) * Real.exp (-β₀ * η) ≤ target →
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 η μ ν x U) ≤ target ^ A.card := by
    intro β₀ β η target h8 hle hslope ht
    have hβ_pos : 0 < β := by linarith
    refine (hbase (h8.trans hle) η).trans ?_
    exact pow_le_pow_left₀ (by positivity) ((hmono (by linarith) hle hslope).trans ht) A.card

  have hpow8_cert : ∀ {β₀ target : ℝ} {m : ℕ}, 0 < β₀ → 0 < target →
      (6500 : ℝ) ^ (8 : ℕ) * β₀ ^ (3 : ℕ) ≤ target ^ (8 : ℕ) * (2980 : ℝ) ^ m →
      6500 * β₀ ^ (3 / 8 : ℝ) * Real.exp (-(m : ℝ)) ≤ target := by
    intro β₀ target m hβ₀ ht hnum
    have h8 : (6500 * β₀ ^ (3 / 8 : ℝ) * Real.exp (-(m : ℝ))) ^ (8 : ℕ) ≤ target ^ (8 : ℕ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (β₀ ^ (3 / 8 : ℝ)), ← Real.rpow_mul hβ₀.le,
        show (3 / 8 : ℝ) * ((8 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← Real.exp_natCast_mul, show ((8 : ℕ) : ℝ) * -(m : ℝ) = -((m : ℕ) * (8 : ℝ)) by push_cast; ring,
        Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hepow : (2980 : ℝ) ^ m ≤ Real.exp ((m : ℕ) * (8 : ℝ)) := by
        rw [Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (by norm_num) he8_lo m
      exact hnum.trans (mul_le_mul_of_nonneg_left hepow (pow_nonneg ht.le _))
    exact le_of_pow_le_pow_left₀ (by norm_num) ht.le h8
  refine ⟨hbase, ?_, ?_, ?_, ?_⟩
  ·
    intro β hβ
    refine hcert_eval (β₀ := 8) (η := 3 / 2) (target := 1 / 10) le_rfl hβ (by norm_num) ?_
    have hm : -(8 : ℝ) * (3 / 2) = -((12 : ℕ) : ℝ) := by norm_num
    rw [hm]; exact hpow8_cert (m := 12) (by norm_num) (by norm_num) (by norm_num)
  ·
    intro β hβ
    refine hcert_eval (β₀ := 10) (η := 1) (target := 3 / 4) (by norm_num) hβ (by norm_num) ?_
    have hm : -(10 : ℝ) * 1 = -((10 : ℕ) : ℝ) := by norm_num
    rw [hm]; exact hpow8_cert (m := 10) (by norm_num) (by norm_num) (by norm_num)
  ·
    intro β hβ
    refine hcert_eval (β₀ := 12) (η := 1) (target := 1 / 9) (by norm_num) hβ (by norm_num) ?_
    have hm : -(12 : ℝ) * 1 = -((12 : ℕ) : ℝ) := by norm_num
    rw [hm]; exact hpow8_cert (m := 12) (by norm_num) (by norm_num) (by norm_num)
  ·
    intro β hβ
    refine ⟨?_, ?_⟩
    · refine hcert_eval (β₀ := 15) (η := 1) (target := 1 / 180) (by norm_num) hβ (by norm_num) ?_
      have hm : -(15 : ℝ) * 1 = -((15 : ℕ) : ℝ) := by norm_num
      rw [hm]; exact hpow8_cert (m := 15) (by norm_num) (by norm_num) (by norm_num)
    · refine hcert_eval (β₀ := 15) (η := 3 / 2) (target := 1 / 300000) (by norm_num) hβ (by norm_num) ?_

      have h8 : (6500 * (15 : ℝ) ^ (3 / 8 : ℝ) * Real.exp (-(15 : ℝ) * (3 / 2))) ^ (8 : ℕ) ≤
          (1 / 300000 : ℝ) ^ (8 : ℕ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((15 : ℝ) ^ (3 / 8 : ℝ)),
          ← Real.rpow_mul (by norm_num), show (3 / 8 : ℝ) * ((8 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, ← Real.exp_natCast_mul,
          show ((8 : ℕ) : ℝ) * (-(15 : ℝ) * (3 / 2)) = -((20 : ℕ) * (9 : ℝ)) by norm_num,
          Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have he180 : (8100 : ℝ) ^ (20 : ℕ) ≤ Real.exp ((20 : ℕ) * (9 : ℝ)) := by
          rw [Real.exp_natCast_mul]
          exact pow_le_pow_left₀ (by norm_num) he9_lo 20
        exact (by norm_num : (6500 : ℝ) ^ (8 : ℕ) * (15 : ℝ) ^ (3 : ℕ) ≤
          (1 / 300000 : ℝ) ^ (8 : ℕ) * (8100 : ℝ) ^ (20 : ℕ)).trans
          (mul_le_mul_of_nonneg_left he180 (by positivity))
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h8

end RedBlackDecimationAndLocalPeierls

section FiniteTorus7ColorAndQuantumFlexibility

def siteCoord4 {L T : ℕ} (x : Site4 L T) : Fin 4 → ℕ
  | ⟨0, _⟩ => x.1.val
  | ⟨1, _⟩ => x.2.1.val
  | ⟨2, _⟩ => x.2.2.1.val
  | ⟨3, _⟩ => x.2.2.2.val

def torusStarCenter {L T : ℕ} [NeZero L] [NeZero T]
    (e : Link4 (2 * L) (2 * T)) : Site4 (2 * L) (2 * T) :=
  if siteCoord4 e.1 e.2 % 2 = 0 then stepSite4 e.1 e.2 else e.1

def torusSiteMask {L T : ℕ} (s : Site4 L T) : ℕ :=
  siteCoord4 s 0 % 2 + 2 * (siteCoord4 s 1 % 2) +
    4 * (siteCoord4 s 2 % 2) + 8 * (siteCoord4 s 3 % 2)

def torusStarMask {L T : ℕ} [NeZero L] [NeZero T] (e : Link4 (2 * L) (2 * T)) : ℕ :=
  torusSiteMask (torusStarCenter e)

def torusStarColor7 {L T : ℕ} [NeZero L] [NeZero T] (e : Link4 (2 * L) (2 * T)) : Fin 7 :=
  maskColor7 (torusStarMask e)

def torusPlaqLink {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 L T) (μ ν : Fin 4) : Fin 4 → Link4 L T
  | ⟨0, _⟩ => (x, μ)
  | ⟨1, _⟩ => (stepSite4 x μ, ν)
  | ⟨2, _⟩ => (stepSite4 x ν, μ)
  | ⟨3, _⟩ => (x, ν)

private def liftSite4Z4 {L T : ℕ} (x : Site4 L T) : Z4Site :=
  fun k => (siteCoord4 x k : ℤ)

private def projZ4ToTorus {L T : ℕ} [NeZero L] [NeZero T] (z : Z4Site) : Site4 (2 * L) (2 * T) :=
  (⟨(z 0).toNat % (2 * L), Nat.mod_lt _ (NeZero.pos _)⟩,
   ⟨(z 1).toNat % (2 * L), Nat.mod_lt _ (NeZero.pos _)⟩,
   ⟨(z 2).toNat % (2 * L), Nat.mod_lt _ (NeZero.pos _)⟩,
   ⟨(z 3).toNat % (2 * T), Nat.mod_lt _ (NeZero.pos _)⟩)

private lemma projZ4ToTorus_lift {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 (2 * L) (2 * T)) :
    projZ4ToTorus (L := L) (T := T) (liftSite4Z4 x) = x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
  · change x0.val % (2 * L) = x0.val; exact Nat.mod_eq_of_lt x0.isLt
  · change x1.val % (2 * L) = x1.val; exact Nat.mod_eq_of_lt x1.isLt
  · change x2.val % (2 * L) = x2.val; exact Nat.mod_eq_of_lt x2.isLt
  · change x3.val % (2 * T) = x3.val; exact Nat.mod_eq_of_lt x3.isLt

private lemma stepSite4_projZ4ToTorus {L T : ℕ} [NeZero L] [NeZero T]
    (z : Z4Site) (hz : ∀ k, 0 ≤ z k) (μ : Fin 4) :
    stepSite4 (projZ4ToTorus (L := L) (T := T) z) μ = projZ4ToTorus (L := L) (T := T) (z4Step z μ) := by
  have hstep : ∀ (a : ℤ) (ha : 0 ≤ a) (M : ℕ),
      (a.toNat % M + 1) % M = (a + 1).toNat % M := by
    intro a ha M
    have hto : (a + 1).toNat = a.toNat + 1 := by omega
    rw [hto, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  fin_cases μ
  · refine Prod.ext (Fin.ext ?_) (Prod.ext rfl (Prod.ext rfl rfl))
    exact hstep (z 0) (hz 0) (2 * L)
  · refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Prod.ext rfl rfl))
    exact hstep (z 1) (hz 1) (2 * L)
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl))
    exact hstep (z 2) (hz 2) (2 * L)
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))
    exact hstep (z 3) (hz 3) (2 * T)

private lemma siteCoord4_projZ4ToTorus_mod2 {L T : ℕ} [NeZero L] [NeZero T]
    (z : Z4Site) (hz : ∀ k, 0 ≤ z k) (k : Fin 4) :
    siteCoord4 (projZ4ToTorus (L := L) (T := T) z) k % 2 = z4Parity (z k) := by
  have hmod : ∀ (a : ℤ) (ha : 0 ≤ a) (M : ℕ), a.toNat % (2 * M) % 2 = z4Parity a := by
    intro a ha M
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M)]
    unfold z4Parity
    omega
  fin_cases k
  · exact hmod (z 0) (hz 0) L
  · exact hmod (z 1) (hz 1) L
  · exact hmod (z 2) (hz 2) L
  · exact hmod (z 3) (hz 3) T

private lemma torusStarCenter_projZ4ToTorus {L T : ℕ} [NeZero L] [NeZero T]
    (z : Z4Site) (hz : ∀ k, 0 ≤ z k) (μ : Fin 4) :
    torusStarCenter (projZ4ToTorus (L := L) (T := T) z, μ) =
      projZ4ToTorus (L := L) (T := T) (starCenter (z, μ)) := by
  unfold torusStarCenter starCenter
  rw [siteCoord4_projZ4ToTorus_mod2 z hz μ]
  split_ifs
  · exact stepSite4_projZ4ToTorus z hz μ
  · rfl

private lemma torusSiteMask_projZ4ToTorus {L T : ℕ} [NeZero L] [NeZero T]
    (z : Z4Site) (hz : ∀ k, 0 ≤ z k) :
    torusSiteMask (projZ4ToTorus (L := L) (T := T) z) = siteMask z := by
  unfold torusSiteMask siteMask
  rw [siteCoord4_projZ4ToTorus_mod2 z hz 0, siteCoord4_projZ4ToTorus_mod2 z hz 1,
    siteCoord4_projZ4ToTorus_mod2 z hz 2, siteCoord4_projZ4ToTorus_mod2 z hz 3]

private lemma z4Step_nonneg {z : Z4Site} (hz : ∀ k, 0 ≤ z k) (μ : Fin 4) :
    ∀ k, 0 ≤ z4Step z μ k := by
  intro k; unfold z4Step; split_ifs
  · linarith [hz k]
  · exact hz k

private lemma starCenter_nonneg {e : Z4Link} (he : ∀ k, 0 ≤ e.1 k) :
    ∀ k, 0 ≤ starCenter e k := by
  intro k; unfold starCenter; split_ifs
  · exact z4Step_nonneg he e.2 k
  · exact he k

theorem torus_cellular_star_color7_plaquette_disjoint
    (L T : ℕ) [NeZero L] [NeZero T] :
    (∀ e : Link4 (2 * L) (2 * T), 1 ≤ torusStarMask e ∧ torusStarMask e ≤ 15) ∧
    (∀ (x : Site4 (2 * L) (2 * T)) {μ ν : Fin 4}, μ ≠ ν → ∀ (i j : Fin 4),
      torusStarColor7 (torusPlaqLink x μ ν i) = torusStarColor7 (torusPlaqLink x μ ν j) →
      torusStarCenter (torusPlaqLink x μ ν i) = torusStarCenter (torusPlaqLink x μ ν j)) := by
  have hlift_nn : ∀ (x : Site4 (2 * L) (2 * T)) (k : Fin 4), 0 ≤ liftSite4Z4 x k :=
    fun _ _ => Int.natCast_nonneg _
  constructor
  · intro ⟨x, μ⟩
    have hcenter : torusStarCenter (x, μ) = projZ4ToTorus (L := L) (T := T) (starCenter (liftSite4Z4 x, μ)) := by
      conv_lhs => rw [← projZ4ToTorus_lift (L := L) (T := T) x]
      exact torusStarCenter_projZ4ToTorus (liftSite4Z4 x) (hlift_nn x) μ
    have hmask : torusStarMask (x, μ) = starMask (liftSite4Z4 x, μ) := by
      unfold torusStarMask starMask
      rw [hcenter, torusSiteMask_projZ4ToTorus _ (starCenter_nonneg (hlift_nn x))]
    rw [hmask]
    exact cellular_star_mask_bounds (liftSite4Z4 x, μ)
  · intro x μ ν hμν i j hcol
    have hplaq_lift : ∀ r : Fin 4,
        torusStarCenter (torusPlaqLink x μ ν r) =
          projZ4ToTorus (L := L) (T := T) (starCenter (plaqLink (liftSite4Z4 x) μ ν r)) ∧
        torusStarColor7 (torusPlaqLink x μ ν r) = starColor7 (plaqLink (liftSite4Z4 x) μ ν r) := by
      intro r
      have hlink : torusPlaqLink x μ ν r =
          (projZ4ToTorus (L := L) (T := T) (plaqLink (liftSite4Z4 x) μ ν r).1,
            (plaqLink (liftSite4Z4 x) μ ν r).2) ∧
          ∀ k, 0 ≤ (plaqLink (liftSite4Z4 x) μ ν r).1 k := by
        fin_cases r
        · exact ⟨by simp only [torusPlaqLink, plaqLink, projZ4ToTorus_lift], hlift_nn x⟩
        · refine ⟨?_, z4Step_nonneg (hlift_nn x) μ⟩
          simp only [torusPlaqLink, plaqLink]
          rw [← stepSite4_projZ4ToTorus (liftSite4Z4 x) (hlift_nn x) μ, projZ4ToTorus_lift]
        · refine ⟨?_, z4Step_nonneg (hlift_nn x) ν⟩
          simp only [torusPlaqLink, plaqLink]
          rw [← stepSite4_projZ4ToTorus (liftSite4Z4 x) (hlift_nn x) ν, projZ4ToTorus_lift]
        · exact ⟨by simp only [torusPlaqLink, plaqLink, projZ4ToTorus_lift], hlift_nn x⟩
      have hcenter : torusStarCenter (torusPlaqLink x μ ν r) =
          projZ4ToTorus (L := L) (T := T) (starCenter (plaqLink (liftSite4Z4 x) μ ν r)) := by
        rw [hlink.1]
        exact torusStarCenter_projZ4ToTorus _ hlink.2 _
      refine ⟨hcenter, ?_⟩
      unfold torusStarColor7 torusStarMask starColor7 starMask
      rw [hcenter, torusSiteMask_projZ4ToTorus _ (starCenter_nonneg hlink.2)]
    rw [(hplaq_lift i).2, (hplaq_lift j).2] at hcol
    rw [(hplaq_lift i).1, (hplaq_lift j).1,
      cellular_star_color7_plaquette_disjoint (liftSite4Z4 x) hμν i j hcol]

def plaqExtColor7 {L T : ℕ} [NeZero L] [NeZero T] (c : Fin 7) :
    Finset (Site4 (2 * L) (2 * T) × (Fin 4 × Fin 4)) :=
  (Finset.univ ×ˢ plaqPairs4).filter (fun xp =>
    ∀ r : Fin 4, torusStarColor7 (torusPlaqLink xp.1 xp.2.1 xp.2.2 r) ≠ c)

def plaqStarColor7 {L T : ℕ} [NeZero L] [NeZero T] (c : Fin 7) (s : Site4 (2 * L) (2 * T)) :
    Finset (Site4 (2 * L) (2 * T) × (Fin 4 × Fin 4)) :=
  (Finset.univ ×ˢ plaqPairs4).filter (fun xp =>
    ∃ r : Fin 4, torusStarColor7 (torusPlaqLink xp.1 xp.2.1 xp.2.2 r) = c ∧
      torusStarCenter (torusPlaqLink xp.1 xp.2.1 xp.2.2 r) = s)

def wilsonAction4Color7Ext {L T : ℕ} [NeZero L] [NeZero T]
    (c : Fin 7) (β : ℝ) (U : Config4 (2 * L) (2 * T)) : ℝ :=
  β * ∑ xp ∈ plaqExtColor7 c, SU2.normTrace (plaquetteHol4 U xp.1 xp.2.1 xp.2.2)

def wilsonAction4Color7Star {L T : ℕ} [NeZero L] [NeZero T]
    (c : Fin 7) (s : Site4 (2 * L) (2 * T)) (β : ℝ) (U : Config4 (2 * L) (2 * T)) : ℝ :=
  β * ∑ xp ∈ plaqStarColor7 c s, SU2.normTrace (plaquetteHol4 U xp.1 xp.2.1 xp.2.2)

theorem wilson4D_color7_star_action_factorization
    (L T : ℕ) [NeZero L] [NeZero T] (c : Fin 7) (β : ℝ) :
    (∀ U : Config4 (2 * L) (2 * T),
      wilsonAction4 β U =
        wilsonAction4Color7Ext c β U + ∑ s : Site4 (2 * L) (2 * T), wilsonAction4Color7Star c s β U) ∧
    (∀ U V : Config4 (2 * L) (2 * T),
      (∀ e : Link4 (2 * L) (2 * T), torusStarColor7 e ≠ c → U e = V e) →
      wilsonAction4Color7Ext c β U = wilsonAction4Color7Ext c β V) ∧
    (∀ (s : Site4 (2 * L) (2 * T)) (U V : Config4 (2 * L) (2 * T)),
      (∀ e : Link4 (2 * L) (2 * T),
        (torusStarColor7 e ≠ c ∨ torusStarCenter e = s) → U e = V e) →
      wilsonAction4Color7Star c s β U = wilsonAction4Color7Star c s β V) := by
  have hdisj_stars : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Site4 (2 * L) (2 * T))) : Set (Site4 (2 * L) (2 * T)))
      (plaqStarColor7 c) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro xp h1 h2
    simp only [plaqStarColor7, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
    have hμν : xp.2.1 ≠ xp.2.2 := by
      have hp := h1.1; simp only [plaqPairs4, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ne_of_lt hp
    rcases h1.2 with ⟨r1, hc1, hs1⟩
    rcases h2.2 with ⟨r2, hc2, hs2⟩
    have hceq := (torus_cellular_star_color7_plaquette_disjoint L T).2 xp.1 hμν r1 r2 (hc1.trans hc2.symm)
    exact hne (hs1.symm.trans (hceq.trans hs2))
  have hdisj_ext : Disjoint (plaqExtColor7 (L := L) (T := T) c)
      (Finset.univ.biUnion (plaqStarColor7 (L := L) (T := T) c)) := by
    rw [Finset.disjoint_left]
    intro xp h1 h2
    simp only [plaqExtColor7, Finset.mem_filter] at h1
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, plaqStarColor7, Finset.mem_filter] at h2
    rcases h2 with ⟨s, _, r, hrc, _⟩
    exact h1.2 r hrc
  have hunion : plaqExtColor7 (L := L) (T := T) c ∪
      Finset.univ.biUnion (plaqStarColor7 (L := L) (T := T) c) =
      (Finset.univ : Finset (Site4 (2 * L) (2 * T))) ×ˢ plaqPairs4 := by
    ext xp
    simp only [Finset.mem_union, plaqExtColor7, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and, plaqStarColor7]
    constructor
    · rintro (⟨hmem, _⟩ | ⟨_, hmem, _⟩) <;> exact hmem
    · intro hmem
      by_cases h : ∃ r : Fin 4, torusStarColor7 (torusPlaqLink xp.1 xp.2.1 xp.2.2 r) = c
      · rcases h with ⟨r, hrc⟩
        exact Or.inr ⟨torusStarCenter (torusPlaqLink xp.1 xp.2.1 xp.2.2 r), hmem, r, hrc, rfl⟩
      · push Not at h
        exact Or.inl ⟨hmem, h⟩
  have hplaq_agree : ∀ (U V : Config4 (2 * L) (2 * T)) (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4),
      (∀ r : Fin 4, U (torusPlaqLink x μ ν r) = V (torusPlaqLink x μ ν r)) →
      plaquetteHol4 U x μ ν = plaquetteHol4 V x μ ν := by
    intro U V x μ ν h
    have h0 : U (x, μ) = V (x, μ) := h 0
    have h1 : U (stepSite4 x μ, ν) = V (stepSite4 x μ, ν) := h 1
    have h2 : U (stepSite4 x ν, μ) = V (stepSite4 x ν, μ) := h 2
    have h3 : U (x, ν) = V (x, ν) := h 3
    unfold plaquetteHol4
    rw [h0, h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · intro U
    unfold wilsonAction4 wilsonAction4Color7Ext wilsonAction4Color7Star
    rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_biUnion hdisj_stars,
      ← Finset.sum_union hdisj_ext, hunion, Finset.sum_product]
  · intro U V hUV
    unfold wilsonAction4Color7Ext
    congr 1
    refine Finset.sum_congr rfl fun xp hxp => ?_
    simp only [plaqExtColor7, Finset.mem_filter] at hxp
    rw [hplaq_agree U V xp.1 xp.2.1 xp.2.2 (fun r => hUV _ (hxp.2 r))]
  · intro s U V hUV
    unfold wilsonAction4Color7Star
    congr 1
    refine Finset.sum_congr rfl fun xp hxp => ?_
    simp only [plaqStarColor7, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hxp
    have hμν : xp.2.1 ≠ xp.2.2 := by
      have hp := hxp.1; simp only [plaqPairs4, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ne_of_lt hp
    rcases hxp.2 with ⟨r0, hr0c, hr0s⟩
    refine congrArg SU2.normTrace (hplaq_agree U V xp.1 xp.2.1 xp.2.2 fun r => hUV _ ?_)
    by_cases hrc : torusStarColor7 (torusPlaqLink xp.1 xp.2.1 xp.2.2 r) = c
    · right
      exact ((torus_cellular_star_color7_plaquette_disjoint L T).2 xp.1 hμν r r0 (hrc.trans hr0c.symm)).trans hr0s
    · exact Or.inl hrc

theorem dgtg_color_overlap_budget
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {ι : Type*} [Fintype ι] {m : ℕ} {B : ℝ}
    (col : ι → Fin m) (w : ι → K)
    (horth : ∀ i j : ι, col i = col j → i ≠ j → ⟪w i, w j⟫ = 0)
    (hnorm : ∀ i : ι, ‖w i‖ ^ 2 ≤ B) :
    Gromov.Quantum.GTG.Overlap w ((m : ℝ) * B) := by
  intro c
  let S : Fin m → Finset ι := fun k => Finset.univ.filter (fun i => col i = k)
  let v : Fin m → K := fun k => ∑ i ∈ S k, c i • w i
  have hmix : Gromov.Quantum.GTG.mix w c = ∑ k : Fin m, v k := by
    unfold Gromov.Quantum.GTG.mix
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (fun i => c i • w i)).symm
  have hpow : Gromov.Quantum.GTG.power c = ∑ k : Fin m, ∑ i ∈ S k, (c i) ^ 2 := by
    unfold Gromov.Quantum.GTG.power
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (fun i => (c i) ^ 2)).symm

  have hcs_real : ∀ a : Fin m → ℝ, (∑ k : Fin m, a k) ^ 2 ≤ (m : ℝ) * ∑ k : Fin m, (a k) ^ 2 := by
    intro a
    have hnn : (0 : ℝ) ≤ ∑ j : Fin m, ∑ k : Fin m, (a j - a k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ j : Fin m, ∑ k : Fin m, (a j - a k) ^ 2 =
        2 * ((m : ℝ) * ∑ k : Fin m, (a k) ^ 2 - (∑ k : Fin m, a k) ^ 2) := by
      have h1 : ∀ j : Fin m, ∑ k : Fin m, (a j - a k) ^ 2 =
          (m : ℝ) * (a j) ^ 2 - 2 * a j * (∑ k : Fin m, a k) + ∑ k : Fin m, (a k) ^ 2 := by
        intro j
        calc ∑ k : Fin m, (a j - a k) ^ 2
            = ∑ k : Fin m, ((a j) ^ 2 - 2 * a j * a k + (a k) ^ 2) :=
              Finset.sum_congr rfl fun k _ => by ring
          _ = (∑ _k : Fin m, (a j) ^ 2) - (∑ k : Fin m, 2 * a j * a k) + ∑ k : Fin m, (a k) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (m : ℝ) * (a j) ^ 2 - 2 * a j * (∑ k : Fin m, a k) + ∑ k : Fin m, (a k) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmid : ∑ j : Fin m, 2 * a j * (∑ k : Fin m, a k) = 2 * (∑ k : Fin m, a k) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [hmid]; ring
    linarith
  have hnorm_sum : ‖∑ k : Fin m, v k‖ ^ 2 ≤ (m : ℝ) * ∑ k : Fin m, ‖v k‖ ^ 2 := by
    have htri : ‖∑ k : Fin m, v k‖ ≤ ∑ k : Fin m, ‖v k‖ := norm_sum_le Finset.univ v
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hcs_real (fun k => ‖v k‖))

  have hcolor_sq : ∀ k : Fin m, ‖v k‖ ^ 2 ≤ B * ∑ i ∈ S k, (c i) ^ 2 := by
    intro k
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    rw [sum_inner]
    have hinner : ∀ i ∈ S k, ⟪c i • w i, ∑ j ∈ S k, c j • w j⟫ = (c i) ^ 2 * ‖w i‖ ^ 2 := by
      intro i hi
      rw [inner_sum]
      rw [Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
      · intro j hj hji
        rw [real_inner_smul_left, real_inner_smul_right]
        have hci : col i = k := (Finset.mem_filter.mp hi).2
        have hcj : col j = k := (Finset.mem_filter.mp hj).2
        rw [horth i j (hci.trans hcj.symm) (Ne.symm hji), mul_zero, mul_zero]
      · intro hni; exact (hni hi).elim
    rw [Finset.sum_congr rfl hinner, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hnorm i) (sq_nonneg _)

  rw [hmix, hpow]
  calc ‖∑ k : Fin m, v k‖ ^ 2
      ≤ (m : ℝ) * ∑ k : Fin m, ‖v k‖ ^ 2 := hnorm_sum
    _ ≤ (m : ℝ) * ∑ k : Fin m, B * ∑ i ∈ S k, (c i) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hcolor_sq k) (Nat.cast_nonneg m)
    _ = ((m : ℝ) * B) * ∑ k : Fin m, ∑ i ∈ S k, (c i) ^ 2 := by
        rw [← Finset.mul_sum, mul_assoc]

theorem dgtg_7color_star_overlap_budget
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L T : ℕ) [NeZero L] [NeZero T] {B : ℝ} (hB : 0 ≤ B)
    (w : Site4 (2 * L) (2 * T) → K)
    (horth : ∀ s₁ s₂ : Site4 (2 * L) (2 * T),
      maskColor7 (torusSiteMask s₁) = maskColor7 (torusSiteMask s₂) → s₁ ≠ s₂ → ⟪w s₁, w s₂⟫ = 0)
    (hnorm : ∀ s : Site4 (2 * L) (2 * T), ‖w s‖ ^ 2 ≤ B) :
    Gromov.Quantum.GTG.Overlap w (7 * B) ∧
    ∀ {U : Submodule ℝ K}, (∀ s, ∀ y ∈ U, ⟪w s, y⟫ = 0) →
      ∀ (x : K) {u : K}, u ∈ U →
        Gromov.Quantum.GTG.power (Gromov.Quantum.GTG.response w x) ≤ (7 * B) * ‖x - u‖ ^ 2 := by
  have hov : Gromov.Quantum.GTG.Overlap w (7 * B) := by
    have h := dgtg_color_overlap_budget (m := 7)
      (fun s : Site4 (2 * L) (2 * T) => maskColor7 (torusSiteMask s)) w horth hnorm
    simpa using h
  refine ⟨hov, fun {U} hnull x {u} hu => hov.residual (by positivity) hnull x hu⟩

end FiniteTorus7ColorAndQuantumFlexibility

section DGTGDefectDecouplingAndTopBoundRGBridge

end DGTGDefectDecouplingAndTopBoundRGBridge

section OlympusTopBoundMaster

end OlympusTopBoundMaster

end YMMassGap.ScaleAnomaly
