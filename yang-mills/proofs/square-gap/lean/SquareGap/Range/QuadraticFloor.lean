module

public import SquareGap.Range.ElectricForm


@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open Gromov.Quantum.ThermalScale (ci cp cp_pos)
open Finset MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Results.YMSquareBound.Range.Cubic
set_option maxRecDepth 8192

variable {p q r s : Tile} {e : Edge} {b : ℝ}
variable {F G : Site → ℝ}

lemma action_jensen (hb : 0 ≤ b) :
    (192 * su2Mean b)^2 - 48 ≤ probMean b centeredSquare := by
  let c := 192 * su2Mean b
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (Ball.mean_nn hb)
  have f : (∫ U : Site, 2*c * spAction U - (c^2+48) ∂law b) ≤
      ∫ U, centeredSquare U ∂law b := by
    refine integral_mono (ci ((continuous_const.mul continuous_spAction).sub continuous_const))
      (ci square_cont) (fun U => ?_)
    dsimp only [centeredSquare]
    linarith only [sq_nonneg (spAction U - c)]
  rw [integral_sub,integral_const_mul,integral_const,probReal_univ,one_smul,
    prob_integral,prob_integral] at f
  · have u : c ≤ probMean b spAction := magnetic_action hb
    change c^2-48 ≤ _
    linarith only [f,mul_le_mul_of_nonneg_left u hc]
  · exact ci (continuous_const.mul continuous_spAction)
  exact integrable_const _

lemma inverse_positive (hb : 0 < b) : 0 < inverseCost b := by
  have := second_positive hb
  have := Sheet.mean_pos hb
  unfold inverseCost
  positivity

lemma square_improvement (hb : 0 ≤ b) :
    1 + 768 * su2Mean b ^ 6 ≤ squareFloor b := by
  unfold squareFloor
  refine le_add_of_nonneg_right ?_
  rcases hb.eq_or_lt with h|h
  · rw [← h,Ball.mean_zero]
    norm_num
  exact div_nonneg (sq_nonneg _) (inverse_positive h).le

theorem square_floor : SquareFloor := by
  intro b hb
  by_cases k : (192 * su2Mean b)^2 - 48 ≤ 0
  · simp only [squareFloor,max_eq_right k,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
    exact electric_bound hb
  have bp : 0 < b := hb.lt_of_ne (by
    rintro rfl
    norm_num [Ball.mean_zero] at k)
  have p := inverse_positive bp
  have y := Sheet.mean_pos bp
  obtain ⟨w,hw,_,h,hc⟩ := square_inverse bp
  let m := (192 * su2Mean b)^2 - 48
  let t := m / inverseCost b
  have hm : 0 < m := lt_of_not_ge k
  have ht : 0 < t := div_pos hm p
  have f := quadratic_bound hb (4 * su2Mean b) t hw h hc
  have l : t^2 * inverseCost b = m^2 / inverseCost b := by
    unfold t
    field_simp
  have g : t * m = m^2 / inverseCost b := by unfold t; ring
  have x : t * m ≤ t * probMean b centeredSquare :=
    mul_le_mul_of_nonneg_left (action_jensen hb) ht.le
  rw [g] at x
  rw [l] at f
  rw [squareFloor,max_eq_left hm.le]
  change 1 + 768 * su2Mean b ^ 6 + m ^ 2 / inverseCost b ≤ _
  linarith only [f,x,mul_le_mul_of_nonneg_left (magnetic_action hb) (pow_nonneg y.le 5)]

lemma gap_of_floor {a : ℝ} (hb : 0 ≤ b) (ha : 0 < a) {z : ℝ} (hz : 0 ≤ z)
    (h : z ≤ normMean b) (k : normCost b ≤ 3 / 1000 * z ^ 3) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) (_hn : 5760 ≤ n),
      have : NeZero n := ⟨by omega⟩
      TransferGap (wilsonPhysTransfer n n n b) (wilsonPhysVac n n n b)
        (wilsonTopEig n n n b) a m := by
  have hp := size_pos b
  refine trial_gap hb ha (trial b) (trial_cont b) (trial_norm b) ?_
  rw [cost_trial,moment_trial,mul_pow]
  calc size b ^ 3 * normCost b ≤ size b ^ 3 * (3/1000 * z^3) :=
          mul_le_mul_of_nonneg_left k (by positivity)
    _ ≤ size b ^ 3 * (3/1000 * normMean b ^ 3) := by gcongr
    _ = _ := by ring

theorem square_gap : SquareCriterion := by
  intro b a hb ha hs
  exact gap_of_floor hb ha (le_trans (by positivity) (square_improvement hb)) (square_floor hb) hs

end Results.YMSquareBound.Range.Cubic
