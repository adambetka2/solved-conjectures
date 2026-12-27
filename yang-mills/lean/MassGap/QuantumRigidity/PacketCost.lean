module

public import MassGap.QuantumRigidity.SU2ElectricPacket
public import MassGap.QuantumRigidity.VacuumVariance
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.QuantumRigidity.SU2ElectricPacket

namespace YMMassGap.VacuumBlock

def chord (u : SU2) := √(2 * (1 - SU2.normTrace u))

variable {k : ℕ}

def weight (m : ℕ) (u : Fin k → SU2) := ∏ i, packet m (u i) ^ 2

def factor (β : ℝ) (u : Fin k → SU2) := exp (4 * β * ∑ i, chord (u i))

def penalty (k m : ℕ) (β : ℝ) :=
  ∫ u, weight m u * factor β u ∂piHaar (Fin k)

theorem continuous_chord : Continuous chord :=
  (continuous_const.mul (continuous_const.sub SU2.continuous_normTrace)).sqrt

theorem chord_sq (u : SU2) : chord u ^ 2 = 2 * (1 - SU2.normTrace u) :=
  sq_sqrt (mul_nonneg (by norm_num) (sub_nonneg.mpr (le_trans (le_abs_self _) (SU2.abs_normTrace_le_one u))))

theorem chord_le (u : SU2) : chord u ≤ 2 := by
  nlinarith [chord_sq u, (abs_le.mp (SU2.abs_normTrace_le_one u)).1]

theorem continuous_weight (m : ℕ) : Continuous (weight (k := k) m) :=
  continuous_finsetProd _ fun i _ => ((packet_continuous m).comp (continuous_apply i)).pow 2

theorem weight_mass (m k : ℕ) : (∫ u, weight m u ∂piHaar (Fin k)) = 1 := by
  unfold weight piHaar
  rw [integral_fintype_prod_eq_pow (fun z => packet m z ^ 2), packet_normalized, one_pow]

theorem continuous_factor (β : ℝ) : Continuous (factor (k := k) β) :=
  (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_chord.comp (continuous_apply i))).rexp

theorem penalty_pos (k m : ℕ) {β : ℝ} (hb : 0 ≤ β) : 0 < penalty k m β := by
  have hc := ci (μ := piHaar (Fin k)) (continuous_weight m)
  have he := ci (μ := piHaar (Fin k)) ((continuous_weight m).mul (continuous_factor β))
  exact lt_of_lt_of_le (zero_lt_one.trans_eq (weight_mass m k).symm)
    (integral_mono hc he fun u => le_mul_of_one_le_right
      (Finset.prod_nonneg fun _ _ => sq_nonneg _) (one_le_exp (by unfold chord; positivity)))

theorem penalty_haar (k : ℕ) {β : ℝ} (hb : 0 ≤ β) : penalty k 0 β ≤ exp (8 * β * k) := by
  have hc := ci (μ := piHaar (Fin k)) (continuous_weight 0)
  have he := ci (μ := piHaar (Fin k)) ((continuous_weight 0).mul (continuous_factor β))
  have h (u : Fin k → SU2) : factor β u ≤ exp (8 * β * k) := by
    have d := Finset.sum_le_sum (s := Finset.univ) (fun i _ => chord_le (u i))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at d
    exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left d hb])
  refine (integral_mono he (hc.mul_const (exp (8*β*k))) (fun u =>
    mul_le_mul_of_nonneg_left (h u) (Finset.prod_nonneg fun _ _ => sq_nonneg _))).trans_eq ?_
  rw [integral_mul_const,weight_mass,one_mul]

private theorem ratio (m : ℕ) : scaledMoment m ≤ 4 * scaledMoment (2*m) := by
  have h : Monotone (fun n : ℕ => ((n:ℝ)+1)^2 * scaledMoment n) := by
    refine monotone_nat_of_le_succ fun n => ?_
    have hs := scaledMoment_step n
    have hn := scaledMoment_pos n
    simp only [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*((n:ℝ)+3))
    have h₁ : 2*((n:ℝ)+3)*((n:ℝ)+1)^2 ≤ ((n:ℝ)+2)^2*(2*(n:ℝ)+3) := by
      nlinarith
    linarith only [mul_le_mul_of_nonneg_right h₁ hn.le, congrArg (fun z : ℝ => ((n:ℝ)+2)^2*z) hs]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((m:ℝ)+1)^2)
  have ht := h (show m ≤ 2*m by omega)
  push_cast at ht
  have hh : (2*(m:ℝ)+1)^2 ≤ 4*((m:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  linarith only [ht,mul_le_mul_of_nonneg_right hh (scaledMoment_pos (2*m)).le]

private theorem packet_exp {m : ℕ} {a : ℝ} (_hm : 0 < m) (ha : a^2 ≤ (m : ℝ)) :
    (∫ u, packet m u^2 * exp (a * chord u) ∂su2Haar) ≤ 4 * exp 1 := by
  let z (u : SU2) := (1+SU2.normTrace u)/2
  have hz (u : SU2) : 0 ≤ z u := by
    unfold z
    linarith [(abs_le.mp (SU2.abs_normTrace_le_one u)).1]
  have cz : Continuous z := (continuous_const.add SU2.continuous_normTrace).div_const _
  have pt (u : SU2) : packet m u ^ 2 = z u ^ (2*m) / scaledMoment (2*m) := by
    unfold packet z scaledMoment SU2.normTrace
    rw [div_pow, Real.sq_sqrt (packetMoment_pos (2*m)).le, ← pow_mul, Nat.mul_comm m 2, div_pow]
    field_simp
  have hb (u : SU2) : z u ^ m * exp (a * chord u) ≤ exp 1 := by
    have he : z u ≤ exp (z u - 1) := by linarith [add_one_le_exp (z u - 1)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hz u) he m) (exp_pos _).le).trans ?_
    rw [← exp_natCast_mul,← exp_add,exp_le_exp]
    have heq : z u - 1 = -(chord u ^ 2)/4 := by unfold z; rw [chord_sq]; ring
    rw [heq]
    nlinarith [sq_nonneg (a * chord u - 2),mul_le_mul_of_nonneg_right ha (sq_nonneg (chord u))]
  have hl := ci (μ := su2Haar) (((packet_continuous m).pow 2).mul
    ((continuous_const (y := a)).mul continuous_chord).rexp)
  have hr := ci (μ := su2Haar) (((cz.pow m).mul (continuous_const (y := exp 1))).div_const (scaledMoment (2*m)))
  refine (integral_mono hl hr ?_).trans ?_
  · intro u
    change packet m u ^ 2 * exp (a * chord u) ≤ z u ^ m * exp 1 / scaledMoment (2*m)
    rw [pt,div_mul_eq_mul_div,two_mul m,pow_add,mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb u) (pow_nonneg (hz u) _))
      (scaledMoment_pos _).le
  · change (∫ u, z u ^ m * exp 1 / scaledMoment (2*m) ∂su2Haar) ≤ _
    rw [integral_div,integral_mul_const,show (∫ u, z u ^ m ∂su2Haar) = scaledMoment m from
      (scaledMoment_integral _).symm, div_le_iff₀ (scaledMoment_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (ratio m) (exp_pos 1).le]

theorem penalty_bound {β : ℝ} {m : ℕ} (hm : 0 < m)
    (cut : (4 * β * k)^2 ≤ (m : ℝ)) : penalty k m β ≤ 4 * exp 1 := by
  by_cases hk : k = 0
  · subst k
    simp [penalty, weight, factor]
    linarith [add_one_le_exp 1]
  let a := 4 * β * k
  let G (u : Fin k → SU2) (i : Fin k) := weight m u * exp (a * chord (u i))
  have point (u : Fin k → SU2) : (k : ℝ) * (weight m u * factor β u) ≤ ∑ i, G u i := by
    let s := 4 * β * ∑ i, chord (u i)
    have h (i : Fin k) : (a * chord (u i) - s + 1) * exp s ≤ exp (a * chord (u i)) := by
      have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (a * chord (u i) - s)) (exp_pos s).le
      rwa [← exp_add,sub_add_cancel] at hh
    have d := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at d
    rw [show a * ∑ i, chord (u i) = (k:ℝ) * s by unfold a s; ring,sub_self,zero_add,mul_one] at d
    unfold G
    rw [← Finset.mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left d (Finset.prod_nonneg fun _ _ => sq_nonneg _)
  have each (i : Fin k) : (∫ u, G u i ∂piHaar (Fin k)) ≤ 4 * exp 1 := by
    let f (j : Fin k) (v : SU2) := packet m v ^ 2 * if j = i then exp (a * chord v) else 1
    have prod (u : Fin k → SU2) : G u i = ∏ j, f j (u j) := by
      unfold f G weight
      rw [Finset.prod_mul_distrib]
      simp
    simp_rw [prod]
    unfold piHaar
    rw [integral_fintype_prod_eq_prod f, Finset.prod_eq_single i]
    · simpa [f,a] using packet_exp hm cut
    · intro j _ hj
      simp [f,hj,packet_normalized]
    · simp
  have ig (i : Fin k) : Integrable (fun u => G u i) (piHaar (Fin k)) :=
    ci ((continuous_weight m).mul
      (continuous_const.mul (continuous_chord.comp (continuous_apply i))).rexp)
  have ib : Integrable (fun u => (k:ℝ) * (weight m u * factor β u)) (piHaar (Fin k)) :=
    ci (continuous_const.mul ((continuous_weight m).mul (continuous_factor β)))
  have hb := integral_mono ib (integrable_finsetSum _ (fun i _ => ig i)) point
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => ig i)] at hb
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk) : 0 < (k:ℝ))
  refine hb.trans ((Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)).trans_eq ?_)
  simp

end YMMassGap.VacuumBlock
