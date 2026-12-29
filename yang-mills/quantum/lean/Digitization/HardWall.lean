module

public import Digitization.AgmonWeight
public import Digitization.MultiLinkForm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Exponential

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius
open Real Set Finset Topology MeasureTheory
open YMMassGap.SUNRigidity
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
open Digitization.AgmonWeight
open Digitization.MultiLinkForm

namespace Digitization.HardWall

section ShellTaper

def taper (L : ℝ) (j : ℕ) : ℝ := max 0 (min 1 (2 - 2 * (j : ℝ) / L))

theorem taper_nonneg (L : ℝ) (j : ℕ) : 0 ≤ taper L j := le_max_left _ _

theorem taper_le_one (L : ℝ) (j : ℕ) : taper L j ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem taper_eq_one_of_le {L : ℝ} (hL : 0 < L) {j : ℕ} (hj : (j : ℝ) ≤ L / 2) :
    taper L j = 1 := by
  unfold taper
  have h1 : 1 ≤ 2 - 2 * (j : ℝ) / L := by
    have hdiv : 2 * (j : ℝ) / L ≤ 1 := (div_le_one hL).mpr (by linarith)
    linarith
  rw [min_eq_left h1, max_eq_right (by norm_num)]

theorem taper_eq_zero_of_ge {L : ℝ} (hL : 0 < L) {j : ℕ} (hj : L ≤ (j : ℝ)) :
    taper L j = 0 := by
  unfold taper
  have h1 : 2 - 2 * (j : ℝ) / L ≤ 0 := by
    have hdiv : 2 ≤ 2 * (j : ℝ) / L := (le_div_iff₀ hL).mpr (by linarith)
    linarith
  rw [min_eq_right (by linarith), max_eq_left h1]

theorem taper_lipschitz {L : ℝ} (hL : 0 < L) (j1 j2 : ℕ) :
    |taper L j1 - taper L j2| ≤ (2 / L) * |(j1 : ℝ) - (j2 : ℝ)| := by
  unfold taper
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b
    rw [abs_sub_le_iff]
    constructor
    · rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]; exact le_abs_self (a - b)
      · rw [max_eq_right ha, max_eq_left hb]; linarith [le_abs_self (a - b)]
      · rw [max_eq_left ha, max_eq_right hb]; linarith [abs_nonneg (a - b)]
      · rw [max_eq_left ha, max_eq_left hb]; linarith [abs_nonneg (a - b)]
    · rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]; linarith [neg_le_abs (a - b)]
      · rw [max_eq_right ha, max_eq_left hb]; linarith [abs_nonneg (a - b)]
      · rw [max_eq_left ha, max_eq_right hb]; linarith [neg_le_abs (a - b)]
      · rw [max_eq_left ha, max_eq_left hb]; linarith [abs_nonneg (a - b)]
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := by
    intro a b
    rw [abs_sub_le_iff]
    constructor
    · rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]; linarith [abs_nonneg (a - b)]
      · rw [min_eq_left ha, min_eq_right hb]; linarith [le_abs_self (a - b)]
      · rw [min_eq_right ha, min_eq_left hb]; linarith [abs_nonneg (a - b)]
      · rw [min_eq_right ha, min_eq_right hb]; exact le_abs_self (a - b)
    · rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]; linarith [abs_nonneg (a - b)]
      · rw [min_eq_left ha, min_eq_right hb]; linarith [abs_nonneg (a - b)]
      · rw [min_eq_right ha, min_eq_left hb]; linarith [neg_le_abs (a - b)]
      · rw [min_eq_right ha, min_eq_right hb]; linarith [neg_le_abs (a - b)]
  have h1 := (hmax (min 1 (2 - 2 * (j1 : ℝ) / L)) (min 1 (2 - 2 * (j2 : ℝ) / L))).trans
    (hmin (2 - 2 * (j1 : ℝ) / L) (2 - 2 * (j2 : ℝ) / L))
  have h2 : (2 - 2 * (j1 : ℝ) / L) - (2 - 2 * (j2 : ℝ) / L) = -(2 / L) * ((j1 : ℝ) - (j2 : ℝ)) := by
    ring
  rw [h2, abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) hL)] at h1
  exact h1

def prodTaper {M : ℕ} (L : ℝ) (j : Fin M → ℕ) : ℝ := ∏ e : Fin M, taper L (j e)

def compTaper {M : ℕ} (L : ℝ) (j : Fin M → ℕ) : ℝ := 1 - prodTaper L j

theorem prodTaper_nonneg {M : ℕ} (L : ℝ) (j : Fin M → ℕ) : 0 ≤ prodTaper L j :=
  Finset.prod_nonneg fun e _ => taper_nonneg L (j e)

theorem prodTaper_le_one {M : ℕ} (L : ℝ) (j : Fin M → ℕ) : prodTaper L j ≤ 1 :=
  Finset.prod_le_one₀ (fun e _ => taper_nonneg L (j e)) (fun e _ => taper_le_one L (j e))

theorem prodTaper_eq_zero_of_exists_gt {M : ℕ} {L : ℝ} (hL : 0 < L) {j : Fin M → ℕ}
    (h : ∃ e : Fin M, L ≤ (j e : ℝ)) : prodTaper L j = 0 := by
  obtain ⟨e, he⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ e) (taper_eq_zero_of_ge hL he)

private theorem prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hsplit : a x * ∏ i ∈ t, a i - b x * ∏ i ∈ t, b i =
        (a x - b x) * ∏ i ∈ t, a i + b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i) := by ring
    rw [hsplit]
    have hp1 : |∏ i ∈ t, a i| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i hi => ha0 i (Finset.mem_insert_of_mem hi))]
      exact Finset.prod_le_one₀ (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hbx : |b x| ≤ 1 := by
      rw [abs_of_nonneg (hb0 x (Finset.mem_insert_self x t))]
      exact hb1 x (Finset.mem_insert_self x t)
    calc
      |(a x - b x) * ∏ i ∈ t, a i + b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i)|
          ≤ |(a x - b x) * ∏ i ∈ t, a i| + |b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i)| := abs_add_le _ _
      _ = |a x - b x| * |∏ i ∈ t, a i| + |b x| * |∏ i ∈ t, a i - ∏ i ∈ t, b i| := by
        rw [abs_mul, abs_mul]
      _ ≤ |a x - b x| * 1 + 1 * |∏ i ∈ t, a i - ∏ i ∈ t, b i| := by
        gcongr
      _ ≤ |a x - b x| + ∑ i ∈ t, |a i - b i| := by
        have hih := ih
          (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hb0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
        linarith

theorem compTaper_diff_bound {M : ℕ} {L J : ℝ} (hL : 0 < L) (hJ : 0 ≤ J)
    (p : Finset (Fin M)) (hcard : p.card ≤ 4) (j j' : Fin M → ℕ)
    (hstep : ∀ e ∈ p, |(j e : ℝ) - (j' e : ℝ)| ≤ J)
    (hout : ∀ e ∉ p, j e = j' e) :
    |compTaper L j - compTaper L j'| ≤ 8 * J / L ∧
    ((∀ e ∈ p, (j e : ℝ) ≤ L / 2 - J) → compTaper L j = compTaper L j') := by
  constructor
  · have hrew : compTaper L j - compTaper L j' = -(prodTaper L j - prodTaper L j') := by
      unfold compTaper; ring
    rw [hrew, abs_neg]
    have hprod := prod_sub_prod_le (Finset.univ : Finset (Fin M))
      (fun e => taper L (j e)) (fun e => taper L (j' e))
      (fun e _ => taper_nonneg L _) (fun e _ => taper_le_one L _)
      (fun e _ => taper_nonneg L _) (fun e _ => taper_le_one L _)
    have hsub : ∑ e : Fin M, |taper L (j e) - taper L (j' e)| =
        ∑ e ∈ p, |taper L (j e) - taper L (j' e)| := by
      symm
      apply Finset.sum_subset (Finset.subset_univ p)
      intro e _ hep
      rw [hout e hep, sub_self, abs_zero]
    rw [hsub] at hprod
    calc
      |prodTaper L j - prodTaper L j'|
          ≤ ∑ e ∈ p, |taper L (j e) - taper L (j' e)| := hprod
      _ ≤ ∑ e ∈ p, (2 / L) * |(j e : ℝ) - (j' e : ℝ)| :=
        Finset.sum_le_sum fun e _ => taper_lipschitz hL _ _
      _ ≤ ∑ _e ∈ p, (2 / L) * J :=
        Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hstep e he) (by positivity)
      _ = (p.card : ℝ) * ((2 / L) * J) := by simp
      _ ≤ 4 * ((2 / L) * J) := by
        have hc : (p.card : ℝ) ≤ 4 := by exact_mod_cast hcard
        have hnn : 0 ≤ (2 / L) * J := by positivity
        nlinarith
      _ = 8 * J / L := by ring
  · intro hlow
    unfold compTaper prodTaper
    congr 1
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e ∈ p
    · have hj1 : (j e : ℝ) ≤ L / 2 := by linarith [hlow e he]
      have hj2 : (j' e : ℝ) ≤ L / 2 := by
        have := (abs_le.mp (hstep e he)).1
        linarith [hlow e he]
      rw [taper_eq_one_of_le hL hj1, taper_eq_one_of_le hL hj2]
    · rw [hout e he]

end ShellTaper

section FormProjectionAndDuhamel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem clm_add_apply (A B : H →L[ℂ] H) (v : H) : (A + B) v = A v + B v := rfl
private theorem clm_sub_apply (A B : H →L[ℂ] H) (v : H) : (A - B) v = A v - B v := rfl
private theorem clm_one_apply (v : H) : (1 : H →L[ℂ] H) v = v := rfl
private theorem clm_mul_apply (A B : H →L[ℂ] H) (v : H) : (A * B) v = A (B v) := rfl

theorem form_projection_optimality (A : H →L[ℂ] H)
    (hAsa : IsSelfAdjoint A)
    (hAnonneg : ∀ v : H, 0 ≤ (⟪v, A v⟫_ℂ).re)
    (P : H →L[ℂ] H)
    (ψ w : H) (hw : P w = w)
    (hproj : ∀ v : H, P v = v → ⟪v, (A + 1) w⟫_ℂ = ⟪v, (A + 1) ψ⟫_ℂ)
    (v : H) (hv : P v = v) :
    ‖ψ - w‖ ^ 2 ≤ (⟪ψ - w, (A + 1) (ψ - w)⟫_ℂ).re ∧
    (⟪ψ - w, (A + 1) (ψ - w)⟫_ℂ).re ≤ (⟪ψ - v, (A + 1) (ψ - v)⟫_ℂ).re := by
  have hA1_sa : IsSelfAdjoint (A + 1) := hAsa.add (by simp [IsSelfAdjoint])
  have hA1_nn : ∀ u : H, ‖u‖ ^ 2 ≤ (⟪u, (A + 1) u⟫_ℂ).re := by
    intro u
    rw [clm_add_apply, clm_one_apply, inner_add_right, Complex.add_re]
    have hself : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change ((‖u‖ : ℂ) ^ 2).re = ‖u‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    linarith [hAnonneg u]
  refine ⟨hA1_nn (ψ - w), ?_⟩
  let e := ψ - w
  let d := w - v
  have hd : P d = d := by simp [d, map_sub, hw, hv]
  have hde : ⟪d, (A + 1) e⟫_ℂ = 0 := by
    simp only [e, map_sub, inner_sub_right, hproj d hd, sub_self]
  have hed : ⟪e, (A + 1) d⟫_ℂ = 0 := by
    rw [← isSelfAdjoint_inner hA1_sa e d, ← inner_conj_symm, hde, map_zero]
  have hsplit : ψ - v = e + d := by simp [e, d]
  rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right, hde, hed]
  simp only [add_zero, zero_add, Complex.add_re]
  linarith [hA1_nn d, sq_nonneg ‖d‖]

theorem hard_wall_form_error {M P : ℕ} (sys : ShellSystem H M P)
    (Win : Submodule ℂ H) [FiniteDimensional ℂ Win]
    (E L : ℝ) (hE : 0 ≤ E) (hL : 0 < L)
    (hWin_inv : ∀ ψ ∈ Win, sys.A ψ ∈ Win)
    (hWin_norm : ∀ ψ ∈ Win, ‖sys.A ψ‖ ≤ E * ‖ψ‖)
    (hA_sa : IsSelfAdjoint sys.A)
    (hA_nn : ∀ v : H, 0 ≤ (⟪v, sys.A v⟫_ℂ).re)
    (ψ w : H) (hψ : ψ ∈ Win)
    (P_L : H →L[ℂ] H)
    (hPL_def : P_L = sys.diagWeight fun j => if ∀ e : Fin M, (j e : ℝ) ≤ L then 1 else 0)
    (hw : P_L w = w)
    (hproj : ∀ v : H, P_L v = v → ⟪v, (sys.A + 1) w⟫_ℂ = ⟪v, (sys.A + 1) ψ⟫_ℂ) :
    let α := sys.agmonAlpha
    let C1 := sys.C0 + 1
    let D := (2 * sys.J + 1 : ℕ) ^ 4
    ‖ψ - w‖ ≤
      Real.sqrt (2 * ((M : ℝ) * (1 + E) + 256 * (D : ℝ) * (sys.J : ℝ) ^ 2 * ((P : ℝ) / (sys.g * L) ^ 2))) *
        Real.exp (2 * α * (E + C1) - α * (sys.g ^ 2)⁻¹ * agmonF (sys.g ^ 2 * max (L / 2 - (sys.J : ℝ)) 0)) *
        ‖ψ‖ := by
  intro α C1 D
  let F_L := sys.diagWeight (prodTaper L)
  let G_L := sys.diagWeight (compTaper L)
  let tailExp : ℝ := Real.exp (4 * α * (E + C1) -
    2 * α * (sys.g ^ 2)⁻¹ * agmonF (sys.g ^ 2 * max (L / 2 - (sys.J : ℝ)) 0))
  have htail_pos : 0 < tailExp := Real.exp_pos _
  have hsingle_tail (e : Fin M) (φ : H) (hφ : φ ∈ Win) :
      ∑ j ∈ sys.shells.filter (fun j => L / 2 - (sys.J : ℝ) < (j e : ℝ)), ‖sys.Q j φ‖ ^ 2 ≤
        2 * tailExp * ‖φ‖ ^ 2 := by
    let R_thr : Fin M → ℝ := fun _ => sys.g * (L / 2 - (sys.J : ℝ) + 1)
    have hjt := sys.joint_electric_tail Win E hE hWin_inv hWin_norm {e} R_thr φ hφ
    have hfilt_eq : sys.shells.filter (fun j => L / 2 - (sys.J : ℝ) < (j e : ℝ)) =
        sys.shells.filter (fun j => ∀ k ∈ ({e} : Finset (Fin M)), R_thr k < sys.g * ((j k : ℝ) + 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton, forall_eq, R_thr]
      constructor <;> rintro ⟨hj, hlt⟩ <;> refine ⟨hj, ?_⟩
      · exact mul_lt_mul_of_pos_left (by linarith) sys.hg0
      · have h1 := lt_of_mul_lt_mul_left hlt sys.hg0.le; linarith
    rw [hfilt_eq]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hjt 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_natCast_mul] at hsq
    have hmax_eq : sys.g * max (R_thr e - sys.g) 0 = sys.g ^ 2 * max (L / 2 - (sys.J : ℝ)) 0 := by
      dsimp [R_thr]
      have hsub : sys.g * (L / 2 - (sys.J : ℝ) + 1) - sys.g = sys.g * (L / 2 - (sys.J : ℝ)) := by ring
      rw [hsub, mul_max_of_nonneg _ _ sys.hg0.le, mul_max_of_nonneg _ _ (sq_nonneg sys.g),
        mul_zero, mul_zero, ← mul_assoc, ← sq]
    simp only [Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton, hmax_eq] at hsq
    have hexp_eq : ((2 : ℕ) : ℝ) * (2 * α * (E + C1) -
        α * ((sys.g ^ 2)⁻¹ * agmonF (sys.g ^ 2 * max (L / 2 - (sys.J : ℝ)) 0))) =
        4 * α * (E + C1) - 2 * α * (sys.g ^ 2)⁻¹ * agmonF (sys.g ^ 2 * max (L / 2 - (sys.J : ℝ)) 0) := by
      push_cast; ring
    rw [hexp_eq] at hsq
    exact hsq
  have hPL_FL : P_L (F_L ψ) = F_L ψ := by
    have hFL_eq : F_L ψ = ∑ j ∈ sys.shells, (prodTaper L j : ℂ) • sys.Q j ψ := by
      dsimp [F_L, ShellSystem.diagWeight]
      rw [clm_sum_apply]
      rfl
    rw [hFL_eq, map_sum]
    apply Finset.sum_congr rfl; intro j hj
    rw [map_smul, hPL_def, sys.diagWeight_Q _ hj]
    by_cases hall : ∀ e : Fin M, (j e : ℝ) ≤ L
    · simp [hall]
    · push Not at hall
      obtain ⟨e, he⟩ := hall
      have hp0 : prodTaper L j = 0 := prodTaper_eq_zero_of_exists_gt hL ⟨e, he.le⟩
      simp [hp0]
  have hsub_FL : ψ - F_L ψ = G_L ψ := by
    have hFL_eq : F_L ψ = ∑ j ∈ sys.shells, (prodTaper L j : ℂ) • sys.Q j ψ := by
      dsimp [F_L, ShellSystem.diagWeight]; rw [clm_sum_apply]; rfl
    have hGL_eq : G_L ψ = ∑ j ∈ sys.shells, (compTaper L j : ℂ) • sys.Q j ψ := by
      dsimp [G_L, ShellSystem.diagWeight]; rw [clm_sum_apply]; rfl
    rw [hFL_eq, hGL_eq]
    conv_lhs => arg 1; rw [← sys.Q_sum ψ]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    dsimp [compTaper]
    rw [sub_smul, one_smul]
  have hopt := form_projection_optimality sys.A hA_sa hA_nn P_L ψ w hw hproj (F_L ψ) hPL_FL
  rw [hsub_FL] at hopt
  have hwid := sys.weighted_energy_identity (compTaper L) ψ
  have hGL_A1 : (⟪G_L ψ, (sys.A + 1) (G_L ψ)⟫_ℂ).re =
      (⟪G_L ψ, G_L ((sys.A + 1) ψ)⟫_ℂ).re +
      (1 / 2 : ℝ) * (sys.g ^ 2)⁻¹ * ∑ p : Fin P,
        (2 * ⟪G_L ψ, sys.V p (G_L ψ)⟫_ℂ - ⟪G_L (G_L ψ), sys.V p ψ⟫_ℂ -
          ⟪ψ, sys.V p (G_L (G_L ψ))⟫_ℂ).re := by
    have hGL_sa := isSelfAdjoint_inner (sys.diagWeight_sa (compTaper L))
    have h1 : (⟪G_L ψ, (sys.A + 1) (G_L ψ)⟫_ℂ).re =
        (⟪G_L ψ, sys.A (G_L ψ)⟫_ℂ).re + (⟪G_L ψ, G_L ψ⟫_ℂ).re := by
      simp [inner_add_right]
    have h2 : (⟪G_L ψ, G_L ((sys.A + 1) ψ)⟫_ℂ).re =
        (⟪G_L (G_L ψ), sys.A ψ⟫_ℂ).re + (⟪G_L ψ, G_L ψ⟫_ℂ).re := by
      simp only [clm_add_apply, clm_one_apply, map_add, inner_add_right, Complex.add_re]
      congr 1
      rw [← hGL_sa]
    rw [h1, h2]
    linarith [hwid]
  have hGL_norm_sq (φ : H) (hφ : φ ∈ Win) : ‖G_L φ‖ ^ 2 ≤ 2 * (M : ℝ) * tailExp * ‖φ‖ ^ 2 := by
    rw [sys.diagWeight_norm_sq (compTaper L) φ]
    have hterm (j : Fin M → ℕ) : compTaper L j ^ 2 * ‖sys.Q j φ‖ ^ 2 ≤
        ∑ e : Fin M, if L / 2 - (sys.J : ℝ) < (j e : ℝ) then ‖sys.Q j φ‖ ^ 2 else 0 := by
      by_cases hex : ∃ e : Fin M, L / 2 - (sys.J : ℝ) < (j e : ℝ)
      · obtain ⟨e0, he0⟩ := hex
        have hct0 : 0 ≤ compTaper L j := by dsimp [compTaper]; linarith [prodTaper_le_one L j]
        have hct1 : compTaper L j ≤ 1 := by dsimp [compTaper]; linarith [prodTaper_nonneg L j]
        have hsq1 : compTaper L j ^ 2 ≤ 1 := by nlinarith
        have h1 : compTaper L j ^ 2 * ‖sys.Q j φ‖ ^ 2 ≤ ‖sys.Q j φ‖ ^ 2 := by
          nlinarith [sq_nonneg ‖sys.Q j φ‖]
        have h2 : ‖sys.Q j φ‖ ^ 2 ≤ ∑ e : Fin M, if L / 2 - (sys.J : ℝ) < (j e : ℝ) then ‖sys.Q j φ‖ ^ 2 else 0 := by
          have hsing := Finset.single_le_sum (f := fun e : Fin M => if L / 2 - (sys.J : ℝ) < (j e : ℝ) then ‖sys.Q j φ‖ ^ 2 else 0)
            (fun e _ => by split_ifs <;> positivity) (Finset.mem_univ e0)
          simpa only [he0, ↓reduceIte] using hsing
        exact h1.trans h2
      · push Not at hex
        have hprod1 : prodTaper L j = 1 := by
          unfold prodTaper
          apply Finset.prod_eq_one; intro e _
          exact taper_eq_one_of_le hL (by linarith [hex e, Nat.cast_nonneg (α := ℝ) sys.J])
        have hct0 : compTaper L j = 0 := by dsimp [compTaper]; linarith
        rw [hct0, zero_pow (by norm_num), zero_mul]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    calc
      ∑ j ∈ sys.shells, compTaper L j ^ 2 * ‖sys.Q j φ‖ ^ 2
          ≤ ∑ j ∈ sys.shells, ∑ e : Fin M, if L / 2 - (sys.J : ℝ) < (j e : ℝ) then ‖sys.Q j φ‖ ^ 2 else 0 :=
        Finset.sum_le_sum fun j _ => hterm j
      _ = ∑ e : Fin M, ∑ j ∈ sys.shells.filter (fun j => L / 2 - (sys.J : ℝ) < (j e : ℝ)), ‖sys.Q j φ‖ ^ 2 := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _; rw [← Finset.sum_filter]
      _ ≤ ∑ _e : Fin M, (2 * tailExp * ‖φ‖ ^ 2) :=
        Finset.sum_le_sum fun e _ => hsingle_tail e φ hφ
      _ = 2 * (M : ℝ) * tailExp * ‖φ‖ ^ 2 := by simp; ring
  have hterm1 : (⟪G_L ψ, G_L ((sys.A + 1) ψ)⟫_ℂ).re ≤ 2 * (M : ℝ) * (1 + E) * tailExp * ‖ψ‖ ^ 2 := by
    have hA1_mem : (sys.A + 1) ψ ∈ Win := Win.add_mem (hWin_inv ψ hψ) hψ
    have hA1_norm : ‖(sys.A + 1) ψ‖ ≤ (1 + E) * ‖ψ‖ := by
      rw [clm_add_apply, clm_one_apply]
      have h1 := norm_add_le (sys.A ψ) ψ
      linarith [hWin_norm ψ hψ]
    have h1 : ‖G_L ψ‖ ≤ Real.sqrt (2 * (M : ℝ) * tailExp) * ‖ψ‖ := by
      have hsq := hGL_norm_sq ψ hψ
      rw [← Real.sqrt_sq (norm_nonneg (G_L ψ))]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)])
    have h2 : ‖G_L ((sys.A + 1) ψ)‖ ≤ Real.sqrt (2 * (M : ℝ) * tailExp) * ((1 + E) * ‖ψ‖) := by
      have hsq := hGL_norm_sq ((sys.A + 1) ψ) hA1_mem
      have hroot : ‖G_L ((sys.A + 1) ψ)‖ ≤ Real.sqrt (2 * (M : ℝ) * tailExp) * ‖(sys.A + 1) ψ‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)])
      exact hroot.trans (mul_le_mul_of_nonneg_left hA1_norm (Real.sqrt_nonneg _))
    calc
      (⟪G_L ψ, G_L ((sys.A + 1) ψ)⟫_ℂ).re ≤ ‖⟪G_L ψ, G_L ((sys.A + 1) ψ)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖G_L ψ‖ * ‖G_L ((sys.A + 1) ψ)‖ := norm_inner_le_norm _ _
      _ ≤ (Real.sqrt (2 * (M : ℝ) * tailExp) * ‖ψ‖) *
            (Real.sqrt (2 * (M : ℝ) * tailExp) * ((1 + E) * ‖ψ‖)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (Real.sqrt (2 * (M : ℝ) * tailExp) ^ 2) * (1 + E) * ‖ψ‖ ^ 2 := by ring
      _ = 2 * (M : ℝ) * (1 + E) * tailExp * ‖ψ‖ ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
  have hterm2_p (p : Fin P) :
      |(2 * ⟪G_L ψ, sys.V p (G_L ψ)⟫_ℂ - ⟪G_L (G_L ψ), sys.V p ψ⟫_ℂ -
        ⟪ψ, sys.V p (G_L (G_L ψ))⟫_ℂ).re| ≤
      2 * (D : ℝ) * (8 * (sys.J : ℝ) / L) ^ 2 * (8 * tailExp * ‖ψ‖ ^ 2) := by
    have hterm_eq : 2 * ⟪G_L ψ, sys.V p (G_L ψ)⟫_ℂ - ⟪G_L (G_L ψ), sys.V p ψ⟫_ℂ -
        ⟪ψ, sys.V p (G_L (G_L ψ))⟫_ℂ =
        ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells,
          (-((compTaper L j - compTaper L j') ^ 2 : ℝ) : ℂ) * ⟪sys.Q j' ψ, sys.V p (sys.Q j ψ)⟫_ℂ := by
      have hQ_G (j : Fin M → ℕ) (hj : j ∈ sys.shells) (v : H) :
          sys.Q j (G_L v) = (compTaper L j : ℂ) • sys.Q j v := by
        have hGv : G_L v = ∑ k ∈ sys.shells, (compTaper L k : ℂ) • sys.Q k v := by
          dsimp [G_L, ShellSystem.diagWeight]; rw [clm_sum_apply]; rfl
        rw [hGv, map_sum, Finset.sum_eq_single j]
        · rw [map_smul, sys.Q_apply_idem]
        · intro k _ hne; rw [map_smul, sys.Q_apply_orth (Ne.symm hne), smul_zero]
        · intro hm; exact absurd hj hm
      have hGQ (j : Fin M → ℕ) (hj : j ∈ sys.shells) : sys.Q j (G_L ψ) = (compTaper L j : ℂ) • sys.Q j ψ :=
        hQ_G j hj ψ
      have hGGQ (j : Fin M → ℕ) (hj : j ∈ sys.shells) :
          sys.Q j (G_L (G_L ψ)) = ((compTaper L j ^ 2 : ℝ) : ℂ) • sys.Q j ψ := by
        rw [hQ_G j hj (G_L ψ), hQ_G j hj ψ, smul_smul, ← Complex.ofReal_mul, ← sq]
      have hexp (x y : H) : ⟪x, sys.V p y⟫_ℂ =
          ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells, ⟪sys.Q j' x, sys.V p (sys.Q j y)⟫_ℂ := by
        conv_lhs => rw [← sys.Q_sum x, ← sys.Q_sum y]
        rw [map_sum, sum_inner]; simp_rw [inner_sum]; rw [Finset.sum_comm]
      rw [hexp (G_L ψ) (G_L ψ), hexp (G_L (G_L ψ)) ψ, hexp ψ (G_L (G_L ψ)), Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j hj
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j' hj'
      rw [hGQ j hj, hGQ j' hj', hGGQ j hj, hGGQ j' hj']
      simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      push_cast; ring
    let highP (j : Fin M → ℕ) : Prop := ∃ e ∈ sys.supp p, L / 2 - (sys.J : ℝ) < (j e : ℝ)
    have hcard_nbr (j : Fin M → ℕ) :
        (sys.shells.filter fun j' =>
          (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
          (∀ e ∉ sys.supp p, j e = j' e)).card ≤ D := by
      let filt := sys.shells.filter fun j' =>
        (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
        (∀ e ∉ sys.supp p, j e = j' e)
      let f : (Fin M → ℕ) → (sys.supp p → Fin (2 * sys.J + 1)) := fun j' e =>
        ⟨if h : j' e.1 + sys.J - j e.1 < 2 * sys.J + 1 then j' e.1 + sys.J - j e.1 else 0,
          by split_ifs with h <;> omega⟩
      have hinj : Set.InjOn f (filt : Set (Fin M → ℕ)) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        funext e
        by_cases he : e ∈ sys.supp p
        · have hfa := congrArg (fun g => (g ⟨e, he⟩).val) hab
          have h1a := abs_sub_le_iff.mp (ha'.1 e he)
          have h1b := abs_sub_le_iff.mp (hb'.1 e he)
          have ha_le : a e ≤ j e + sys.J ∧ j e ≤ a e + sys.J :=
            ⟨by exact_mod_cast (by push_cast; linarith : (a e : ℝ) ≤ ((j e + sys.J : ℕ) : ℝ)),
             by exact_mod_cast (by push_cast; linarith : (j e : ℝ) ≤ ((a e + sys.J : ℕ) : ℝ))⟩
          have hb_le : b e ≤ j e + sys.J ∧ j e ≤ b e + sys.J :=
            ⟨by exact_mod_cast (by push_cast; linarith : (b e : ℝ) ≤ ((j e + sys.J : ℕ) : ℝ)),
             by exact_mod_cast (by push_cast; linarith : (j e : ℝ) ≤ ((b e + sys.J : ℕ) : ℝ))⟩
          dsimp [f] at hfa
          simp only [show a e + sys.J - j e < 2 * sys.J + 1 by omega,
            show b e + sys.J - j e < 2 * sys.J + 1 by omega, ↓reduceIte] at hfa
          omega
        · exact (ha'.2 e he).symm.trans (hb'.2 e he)
      calc
        filt.card = (filt.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (sys.supp p → Fin (2 * sys.J + 1)) := Finset.card_le_univ _
        _ = (2 * sys.J + 1) ^ (sys.supp p).card := by simp
        _ ≤ D := Nat.pow_le_pow_right (by omega) (sys.hsupp p)
    have hstep1 : |(2 * ⟪G_L ψ, sys.V p (G_L ψ)⟫_ℂ - ⟪G_L (G_L ψ), sys.V p ψ⟫_ℂ -
        ⟪ψ, sys.V p (G_L (G_L ψ))⟫_ℂ).re| ≤
        ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells,
          if (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
             (∀ e ∉ sys.supp p, j e = j' e) then
            (8 * (sys.J : ℝ) / L) ^ 2 *
              ((if highP j then ‖sys.Q j ψ‖ ^ 2 else 0) + (if highP j' then ‖sys.Q j' ψ‖ ^ 2 else 0))
          else 0 := by
      rw [hterm_eq, Complex.re_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [Complex.re_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j' _ => ?_)
      by_cases hband : (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
          (∀ e ∉ sys.supp p, j e = j' e)
      · rw [ite_eq_left hband]
        have hdiff := compTaper_diff_bound hL (Nat.cast_nonneg sys.J) (sys.supp p) (sys.hsupp p)
          j j' hband.1 hband.2
        have hdiff_sym := compTaper_diff_bound hL (Nat.cast_nonneg sys.J) (sys.supp p) (sys.hsupp p)
          j' j (fun e he => by rw [abs_sub_comm]; exact hband.1 e he) (fun e he => (hband.2 e he).symm)
        by_cases hj : highP j
        · by_cases hj' : highP j'
          · simp only [hj, hj', ↓reduceIte]
            have h1 := Complex.abs_re_le_norm ((-((compTaper L j - compTaper L j') ^ 2 : ℝ) : ℂ) *
              ⟪sys.Q j' ψ, sys.V p (sys.Q j ψ)⟫_ℂ)
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sq_nonneg (compTaper L j - compTaper L j'))] at h1
            have h2 : ‖⟪sys.Q j' ψ, sys.V p (sys.Q j ψ)⟫_ℂ‖ ≤ 2 * ‖sys.Q j' ψ‖ * ‖sys.Q j ψ‖ :=
              (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (sys.V_norm p) (norm_nonneg _))) (norm_nonneg _)).trans
                (by linarith))
            have hsq_diff : (compTaper L j - compTaper L j') ^ 2 ≤ (8 * (sys.J : ℝ) / L) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff.1 2
            have ham : 2 * ‖sys.Q j' ψ‖ * ‖sys.Q j ψ‖ ≤ ‖sys.Q j ψ‖ ^ 2 + ‖sys.Q j' ψ‖ ^ 2 := by
              nlinarith [sq_nonneg (‖sys.Q j ψ‖ - ‖sys.Q j' ψ‖)]
            calc
              _ ≤ (compTaper L j - compTaper L j') ^ 2 * (2 * ‖sys.Q j' ψ‖ * ‖sys.Q j ψ‖) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
              _ ≤ (8 * (sys.J : ℝ) / L) ^ 2 * (‖sys.Q j ψ‖ ^ 2 + ‖sys.Q j' ψ‖ ^ 2) :=
                mul_le_mul hsq_diff ham (by positivity) (sq_nonneg _)
          · have hlow' : ∀ e ∈ sys.supp p, (j' e : ℝ) ≤ L / 2 - (sys.J : ℝ) := by
              intro e he; by_contra hgt; exact hj' ⟨e, he, not_le.mp hgt⟩
            have hzero := hdiff_sym.2 hlow'
            rw [show compTaper L j - compTaper L j' = -(compTaper L j' - compTaper L j) by ring, hzero]
            simp; positivity
        · have hlow : ∀ e ∈ sys.supp p, (j e : ℝ) ≤ L / 2 - (sys.J : ℝ) := by
            intro e he; by_contra hgt; exact hj ⟨e, he, not_le.mp hgt⟩
          rw [hdiff.2 hlow]; simp; positivity
      · rw [ite_eq_right hband]
        have h0 : sys.Q j' (sys.V p (sys.Q j ψ)) = 0 := by
          by_contra hne; exact hband (sys.V_band p j j' ψ hne)
        have hin : ⟪sys.Q j' ψ, sys.V p (sys.Q j ψ)⟫_ℂ = 0 := by
          rw [isSelfAdjoint_inner (sys.Q_sa j'), h0, inner_zero_right]
        simp [hin]
    refine hstep1.trans ?_
    have hsplit : ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells,
        (if (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
           (∀ e ∉ sys.supp p, j e = j' e) then
          (8 * (sys.J : ℝ) / L) ^ 2 *
            ((if highP j then ‖sys.Q j ψ‖ ^ 2 else 0) + (if highP j' then ‖sys.Q j' ψ‖ ^ 2 else 0))
        else 0) ≤
        2 * (D : ℝ) * (8 * (sys.J : ℝ) / L) ^ 2 *
          ∑ j ∈ sys.shells, if highP j then ‖sys.Q j ψ‖ ^ 2 else 0 := by
      have h1 : ∀ j j',
          (if (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
             (∀ e ∉ sys.supp p, j e = j' e) then
            (8 * (sys.J : ℝ) / L) ^ 2 *
              ((if highP j then ‖sys.Q j ψ‖ ^ 2 else 0) + (if highP j' then ‖sys.Q j' ψ‖ ^ 2 else 0))
          else 0) =
          (if (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
             (∀ e ∉ sys.supp p, j e = j' e) then
            (8 * (sys.J : ℝ) / L) ^ 2 * (if highP j then ‖sys.Q j ψ‖ ^ 2 else 0) else 0) +
          (if (∀ e ∈ sys.supp p, |(j' e : ℝ) - (j e : ℝ)| ≤ (sys.J : ℝ)) ∧
             (∀ e ∉ sys.supp p, j' e = j e) then
            (8 * (sys.J : ℝ) / L) ^ 2 * (if highP j' then ‖sys.Q j' ψ‖ ^ 2 else 0) else 0) := by
        intro j j'
        have heqv : ((∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
            (∀ e ∉ sys.supp p, j e = j' e)) ↔
            ((∀ e ∈ sys.supp p, |(j' e : ℝ) - (j e : ℝ)| ≤ (sys.J : ℝ)) ∧
            (∀ e ∉ sys.supp p, j' e = j e)) := by
          constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨fun e he => by rw [abs_sub_comm]; exact ha e he,
            fun e he => (hb e he).symm⟩
        by_cases h : (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
            (∀ e ∉ sys.supp p, j e = j' e)
        · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (heqv.mp h), mul_add]
        · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (mt heqv.mpr h), add_zero]
      simp_rw [h1, Finset.sum_add_distrib]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← two_mul, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : ((sys.shells.filter fun j' =>
          (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
          (∀ e ∉ sys.supp p, j e = j' e)).card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hcard_nbr j
      have hnn : 0 ≤ (8 * (sys.J : ℝ) / L) ^ 2 * (if highP j then ‖sys.Q j ψ‖ ^ 2 else 0) := by
        split_ifs <;> positivity
      nlinarith
    have hhigh_sum : ∑ j ∈ sys.shells, (if highP j then ‖sys.Q j ψ‖ ^ 2 else 0) ≤ 8 * tailExp * ‖ψ‖ ^ 2 := by
      have hpt (j : Fin M → ℕ) : (if highP j then ‖sys.Q j ψ‖ ^ 2 else 0) ≤
          ∑ e ∈ sys.supp p, if L / 2 - (sys.J : ℝ) < (j e : ℝ) then ‖sys.Q j ψ‖ ^ 2 else 0 := by
        by_cases hj : highP j
        · simp only [hj, ↓reduceIte]
          obtain ⟨e0, he0, hgt⟩ := hj
          have hsing := Finset.single_le_sum (f := fun e : Fin M => if L / 2 - (sys.J : ℝ) < (j e : ℝ) then ‖sys.Q j ψ‖ ^ 2 else 0)
            (fun e _ => by split_ifs <;> positivity) he0
          simpa only [hgt, ↓reduceIte] using hsing
        · simp only [hj, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      calc
        ∑ j ∈ sys.shells, (if highP j then ‖sys.Q j ψ‖ ^ 2 else 0)
            ≤ ∑ j ∈ sys.shells, ∑ e ∈ sys.supp p, if L / 2 - (sys.J : ℝ) < (j e : ℝ) then ‖sys.Q j ψ‖ ^ 2 else 0 :=
          Finset.sum_le_sum fun j _ => hpt j
        _ = ∑ e ∈ sys.supp p, ∑ j ∈ sys.shells.filter (fun j => L / 2 - (sys.J : ℝ) < (j e : ℝ)), ‖sys.Q j ψ‖ ^ 2 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _; rw [← Finset.sum_filter]
        _ ≤ ∑ _e ∈ sys.supp p, (2 * tailExp * ‖ψ‖ ^ 2) :=
          Finset.sum_le_sum fun e _ => hsingle_tail e ψ hψ
        _ = ((sys.supp p).card : ℝ) * (2 * tailExp * ‖ψ‖ ^ 2) := by simp
        _ ≤ 4 * (2 * tailExp * ‖ψ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast sys.hsupp p) (by positivity)
        _ = 8 * tailExp * ‖ψ‖ ^ 2 := by ring
    exact hsplit.trans (mul_le_mul_of_nonneg_left hhigh_sum (by positivity))
  have hterm2 : (1 / 2 : ℝ) * (sys.g ^ 2)⁻¹ * ∑ p : Fin P,
      (2 * ⟪G_L ψ, sys.V p (G_L ψ)⟫_ℂ - ⟪G_L (G_L ψ), sys.V p ψ⟫_ℂ -
        ⟪ψ, sys.V p (G_L (G_L ψ))⟫_ℂ).re ≤
      512 * (D : ℝ) * (sys.J : ℝ) ^ 2 * ((P : ℝ) / (sys.g * L) ^ 2) * tailExp * ‖ψ‖ ^ 2 := by
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => (le_abs_self _).trans (hterm2_p p)
    have hmul := mul_le_mul_of_nonneg_left hsum (by have := sys.hg0; positivity : 0 ≤ (1 / 2 : ℝ) * (sys.g ^ 2)⁻¹)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmul
    have hrhs : (1 / 2 : ℝ) * (sys.g ^ 2)⁻¹ *
        ((P : ℝ) * (2 * (D : ℝ) * (8 * (sys.J : ℝ) / L) ^ 2 * (8 * tailExp * ‖ψ‖ ^ 2))) =
        512 * (D : ℝ) * (sys.J : ℝ) ^ 2 * ((P : ℝ) / (sys.g * L) ^ 2) * tailExp * ‖ψ‖ ^ 2 := by
      have hgne : sys.g ≠ 0 := sys.hg0.ne'
      have hLne : L ≠ 0 := hL.ne'
      field_simp [hgne, hLne]; ring
    linarith
  have hsq_err : ‖ψ - w‖ ^ 2 ≤
      2 * ((M : ℝ) * (1 + E) + 256 * (D : ℝ) * (sys.J : ℝ) ^ 2 * ((P : ℝ) / (sys.g * L) ^ 2)) *
        tailExp * ‖ψ‖ ^ 2 := by
    have h1 := hopt.1.trans hopt.2
    rw [hGL_A1] at h1
    linarith
  have htail_eq : tailExp = (Real.exp (2 * α * (E + C1) -
      α * (sys.g ^ 2)⁻¹ * agmonF (sys.g ^ 2 * max (L / 2 - (sys.J : ℝ)) 0))) ^ 2 := by
    dsimp [tailExp]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [htail_eq] at hsq_err
  have hgoal_sq : ‖ψ - w‖ ^ 2 ≤
      (Real.sqrt (2 * ((M : ℝ) * (1 + E) + 256 * (D : ℝ) * (sys.J : ℝ) ^ 2 * ((P : ℝ) / (sys.g * L) ^ 2))) *
        Real.exp (2 * α * (E + C1) - α * (sys.g ^ 2)⁻¹ * agmonF (sys.g ^ 2 * max (L / 2 - (sys.J : ℝ)) 0)) *
        ‖ψ‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq_err
  have hrhs_nn : 0 ≤
      Real.sqrt (2 * ((M : ℝ) * (1 + E) + 256 * (D : ℝ) * (sys.J : ℝ) ^ 2 * ((P : ℝ) / (sys.g * L) ^ 2))) *
        Real.exp (2 * α * (E + C1) - α * (sys.g ^ 2)⁻¹ * agmonF (sys.g ^ 2 * max (L / 2 - (sys.J : ℝ)) 0)) *
        ‖ψ‖ := by positivity
  nlinarith [norm_nonneg (ψ - w), hrhs_nn]

structure UnitaryGroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) where
  U : ℝ → H →L[ℂ] H
  unitary_norm : ∀ t (v : H), ‖U t v‖ = ‖v‖
  zero_eq : U 0 = 1
  add_eq : ∀ s t, U (s + t) = U s * U t
  hasDeriv_op : ∀ t, HasDerivAt U ((-Complex.I) • (A * U t)) t
  comm_A : ∀ t, U t * A = A * U t

def boundedUnitaryGroup (A : H →L[ℂ] H) (hAsa : IsSelfAdjoint A) : UnitaryGroup H A where
  U := fun t => NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)
  unitary_norm := fun t v => by
    let a : selfAdjoint (H →L[ℂ] H) := ⟨(-t) • A, by
      change star ((-t) • A) = (-t) • A
      rw [star_smul, star_trivial, hAsa.star_eq]⟩
    have hu : NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) = (selfAdjoint.expUnitary a : H →L[ℂ] H) := by
      simp only [selfAdjoint.expUnitary_coe, a]
      congr 1
      rw [clm_real_smul_eq_complex (-t) A, smul_smul]
      congr 1
      push_cast; ring
    rw [hu]
    have hstar : star (selfAdjoint.expUnitary a : H →L[ℂ] H) * (selfAdjoint.expUnitary a : H →L[ℂ] H) = 1 :=
      Unitary.coe_star_mul_self _
    have hsq : ‖(selfAdjoint.expUnitary a : H →L[ℂ] H) v‖ ^ 2 = ‖v‖ ^ 2 := by
      have hself : ∀ x : H, (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := fun x => by
        rw [inner_self_eq_norm_sq_to_K]
        change ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have h2 : ⟪(selfAdjoint.expUnitary a : H →L[ℂ] H) v, (selfAdjoint.expUnitary a : H →L[ℂ] H) v⟫_ℂ =
          ⟪v, (star (selfAdjoint.expUnitary a : H →L[ℂ] H) * (selfAdjoint.expUnitary a : H →L[ℂ] H)) v⟫_ℂ := by
        rw [clm_mul_apply]
        exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      rw [← hself, h2, hstar, clm_one_apply, hself]
    nlinarith [norm_nonneg ((selfAdjoint.expUnitary a : H →L[ℂ] H) v), norm_nonneg v]
  zero_eq := by simp
  add_eq := fun s t => by
    have hrew : (-Complex.I * ((s + t : ℝ) : ℂ)) • A =
        (-Complex.I * (s : ℂ)) • A + (-Complex.I * (t : ℂ)) • A := by
      rw [Complex.ofReal_add, mul_add, add_smul]
    rw [hrew]
    exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
      (((Commute.refl A).smul_left _).smul_right _)
      ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
  hasDeriv_op := fun t => by
    let B : H →L[ℂ] H := (-Complex.I) • A
    have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • B)) (NormedSpace.exp (t • B) * B) t :=
      hasDerivAt_exp_smul_const B t
    have hcomm : NormedSpace.exp (t • B) * B = B * NormedSpace.exp (t • B) :=
      (((Commute.refl B).smul_left t).exp_left).eq
    rw [hcomm] at h1
    have hsmul : ∀ s : ℝ, s • B = (-Complex.I * (s : ℂ)) • A := fun s => by
      dsimp [B]
      rw [clm_real_smul_eq_complex s ((-Complex.I) • A), smul_smul, mul_comm]
    have hfun : (fun s : ℝ => NormedSpace.exp (s • B)) =
        fun s : ℝ => NormedSpace.exp ((-Complex.I * (s : ℂ)) • A) := by
      funext s; rw [hsmul s]
    rw [hfun, hsmul t] at h1
    simpa [B, smul_mul_assoc] using h1
  comm_A := fun t =>
    (((Commute.refl A).smul_left (-Complex.I * (t : ℂ))).exp_left).eq

theorem vacuum_phase_cancel (E0 t : ℝ) (u v : H) :
    ‖Complex.exp ((-Complex.I * (t : ℂ)) * (E0 : ℂ)) • u -
      Complex.exp ((-Complex.I * (t : ℂ)) * (E0 : ℂ)) • v‖ = ‖u - v‖ := by
  rw [← smul_sub, norm_smul]
  have hnorm : ‖Complex.exp ((-Complex.I * (t : ℂ)) * (E0 : ℂ))‖ = 1 := by
    have heq : (-Complex.I * (t : ℂ)) * (E0 : ℂ) = ((-(t * E0) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm, one_mul]

theorem hard_wall_duhamel_error
    (A A_L P_L Wproj : H →L[ℂ] H)
    (U : UnitaryGroup H A) (U_L : UnitaryGroup H A_L)
    (Win : Submodule ℂ H)
    (E ε_e : ℝ) (_hE : 0 ≤ E) (hε_e : 0 ≤ ε_e)
    (hWin_A : ∀ φ ∈ Win, A φ ∈ Win)
    (hWin_U : ∀ t, ∀ φ ∈ Win, U.U t φ ∈ Win)
    (hWin_norm : ∀ φ ∈ Win, ‖A φ‖ ≤ E * ‖φ‖)
    (hPL_sa : IsSelfAdjoint P_L)
    (hPL_idem : P_L * P_L = P_L)
    (hPL_norm : ‖P_L‖ ≤ 1)
    (hPL_W : P_L * Wproj = Wproj)
    (hAL_W : ∀ φ : H, (A_L + 1) (Wproj φ) = P_L ((A + 1) φ))
    (hW_err : ∀ φ ∈ Win, ‖φ - Wproj φ‖ ≤ ε_e * ‖φ‖)
    (ψ : H) (hψ : ψ ∈ Win) (hψ_norm : ‖ψ‖ = 1) (t : ℝ) :
    ‖U_L.U t (P_L ψ) - U.U t ψ‖ ≤ (2 + |t| * (1 + E)) * ε_e ∧
    (0 < ‖P_L ψ‖ →
      ‖U_L.U t (((‖P_L ψ‖⁻¹ : ℝ) : ℂ) • P_L ψ) - U.U t ψ‖ ≤ (3 + |t| * (1 + E)) * ε_e) := by
  let F : ℝ → H := fun r => U_L.U (t - r) (Wproj (U.U r ψ))
  let G : ℝ → H := fun s => Complex.I • U_L.U (t - s) (P_L ((1 - Wproj) ((A + 1) (U.U s ψ))))
  have hderiv : ∀ s : ℝ, HasDerivAt F (G s) s := by
    intro s
    have hsub : HasDerivAt (fun r : ℝ => t - r) (-1 : ℝ) s := (hasDerivAt_id s).const_sub t
    have hUL : HasDerivAt (fun r : ℝ => U_L.U (t - r)) (Complex.I • (A_L * U_L.U (t - s))) s := by
      have h1 := (U_L.hasDeriv_op (t - s)).scomp s hsub
      apply h1.congr_deriv
      rw [clm_real_smul_eq_complex (-1) ((-Complex.I) • (A_L * U_L.U (t - s))), smul_smul]
      simp
    have hU : HasDerivAt (fun r : ℝ => U.U r ψ) ((-Complex.I) • A (U.U s ψ)) s := by
      have h1 := ((ContinuousLinearMap.apply ℂ H ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (U.hasDeriv_op s)
      simpa [Function.comp_def, clm_smul_apply, clm_mul_apply] using h1
    have hWU : HasDerivAt (fun r : ℝ => Wproj (U.U r ψ))
        (Wproj ((-Complex.I) • A (U.U s ψ))) s :=
      (Wproj.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hU
    have hbilin : IsBoundedBilinearMap ℝ (fun p : (H →L[ℂ] H) × H => p.1 p.2) :=
      { add_left := fun _ _ _ => rfl
        smul_left := fun _ _ _ => rfl
        add_right := fun f x1 x2 => map_add f x1 x2
        smul_right := fun r f x => by
          rw [clm_real_smul_eq_complex, map_smul, ← clm_real_smul_eq_complex]
        bound := ⟨1, zero_lt_one, fun f x => by simpa using ContinuousLinearMap.le_opNorm f x⟩ }
    have hprod := (hbilin.hasFDerivAt (U_L.U (t - s), Wproj (U.U s ψ))).comp_hasDerivAt s
      (HasDerivAt.prodMk hUL hWU)
    apply hprod.congr_deriv
    rw [IsBoundedBilinearMap.deriv_apply]
    have hcomm := congrArg (fun L : H →L[ℂ] H => L (Wproj (U.U s ψ))) (U_L.comm_A (t - s))
    change U_L.U (t - s) (A_L (Wproj (U.U s ψ))) = A_L (U_L.U (t - s) (Wproj (U.U s ψ))) at hcomm
    have hAL_eq : A_L (Wproj (U.U s ψ)) = P_L ((A + 1) (U.U s ψ)) - Wproj (U.U s ψ) := by
      have h := hAL_W (U.U s ψ)
      simp only [clm_add_apply, clm_one_apply] at h
      exact eq_sub_of_add_eq h
    have hPLW : ∀ v : H, P_L (Wproj v) = Wproj v := fun v =>
      congrArg (fun L : H →L[ℂ] H => L v) hPL_W
    have hinner : A_L (Wproj (U.U s ψ)) - Wproj (A (U.U s ψ)) =
        P_L ((1 - Wproj) ((A + 1) (U.U s ψ))) := by
      rw [hAL_eq]
      simp only [clm_sub_apply, clm_one_apply, clm_add_apply, map_sub, map_add, hPLW]
      abel
    dsimp only [G]
    rw [clm_smul_apply, clm_mul_apply, ← hcomm, map_smul, map_smul, neg_smul,
      add_comm, ← sub_eq_add_neg, ← smul_sub, ← map_sub, hinner]
  have hcont_G : Continuous G := by
    have hUL_cont : Continuous (fun s : ℝ => U_L.U (t - s)) :=
      (continuous_iff_continuousAt.mpr fun r => (U_L.hasDeriv_op r).continuousAt).comp
        (continuous_const.sub continuous_id)
    have hU_cont : Continuous (fun s : ℝ => U.U s ψ) :=
      (ContinuousLinearMap.apply ℂ H ψ).continuous.comp
        (continuous_iff_continuousAt.mpr fun r => (U.hasDeriv_op r).continuousAt)
    exact continuous_const.smul
      (hUL_cont.clm_apply ((P_L.comp ((1 - Wproj).comp (A + 1))).continuous.comp hU_cont))
  have hG_bound : ∀ s : ℝ, ‖G s‖ ≤ (1 + E) * ε_e := by
    intro s
    have hUs : U.U s ψ ∈ Win := hWin_U s ψ hψ
    have hA1 : (A + 1) (U.U s ψ) ∈ Win := Win.add_mem (hWin_A _ hUs) hUs
    have hA1_norm : ‖(A + 1) (U.U s ψ)‖ ≤ 1 + E := by
      calc
        ‖(A + 1) (U.U s ψ)‖ = ‖A (U.U s ψ) + U.U s ψ‖ := rfl
        _ ≤ ‖A (U.U s ψ)‖ + ‖U.U s ψ‖ := norm_add_le _ _
        _ ≤ E * ‖U.U s ψ‖ + ‖U.U s ψ‖ := by linarith [hWin_norm _ hUs]
        _ = 1 + E := by rw [U.unitary_norm s ψ, hψ_norm]; ring
    dsimp [G]
    rw [norm_smul, Complex.norm_I, one_mul, U_L.unitary_norm]
    calc
      ‖P_L ((1 - Wproj) ((A + 1) (U.U s ψ)))‖
          ≤ ‖P_L‖ * ‖(1 - Wproj) ((A + 1) (U.U s ψ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖(A + 1) (U.U s ψ) - Wproj ((A + 1) (U.U s ψ))‖ :=
        mul_le_mul_of_nonneg_right hPL_norm (norm_nonneg _)
      _ ≤ ε_e * ‖(A + 1) (U.U s ψ)‖ := by rw [one_mul]; exact hW_err _ hA1
      _ ≤ ε_e * (1 + E) := mul_le_mul_of_nonneg_left hA1_norm hε_e
      _ = (1 + E) * ε_e := mul_comm _ _
  have hftc : ∫ s in (0 : ℝ)..t, G s = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont_G.intervalIntegrable 0 t)
  have hduhamel : ‖Wproj (U.U t ψ) - U_L.U t (Wproj ψ)‖ ≤ |t| * (1 + E) * ε_e := by
    have hFt : F t = Wproj (U.U t ψ) := by
      simp [F, sub_self, U_L.zero_eq]
    have hF0 : F 0 = U_L.U t (Wproj ψ) := by
      simp [F, sub_zero, U.zero_eq]
    rw [← hFt, ← hF0, ← hftc]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := G) (C := (1 + E) * ε_e) (fun s _ => hG_bound s)
    simp only [sub_zero] at hint
    linarith
  have hPLW : ∀ v : H, P_L (Wproj v) = Wproj v := fun v =>
    congrArg (fun L : H →L[ℂ] H => L v) hPL_W
  have hstep1 : ‖U_L.U t (P_L ψ) - U_L.U t (Wproj ψ)‖ ≤ ε_e := by
    rw [← map_sub, U_L.unitary_norm, ← hPLW ψ, ← map_sub]
    calc
      ‖P_L (ψ - Wproj ψ)‖ ≤ ‖P_L‖ * ‖ψ - Wproj ψ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (ε_e * ‖ψ‖) := mul_le_mul hPL_norm (hW_err ψ hψ) (norm_nonneg _) (by norm_num)
      _ = ε_e := by rw [hψ_norm]; ring
  have hstep2 : ‖Wproj (U.U t ψ) - U.U t ψ‖ ≤ ε_e := by
    rw [norm_sub_rev]
    have h := hW_err (U.U t ψ) (hWin_U t ψ hψ)
    rwa [U.unitary_norm t ψ, hψ_norm, mul_one] at h
  have hbase : ‖U_L.U t (P_L ψ) - U.U t ψ‖ ≤ (2 + |t| * (1 + E)) * ε_e := by
    have hsplit : U_L.U t (P_L ψ) - U.U t ψ =
        (U_L.U t (P_L ψ) - U_L.U t (Wproj ψ)) +
          ((U_L.U t (Wproj ψ) - Wproj (U.U t ψ)) + (Wproj (U.U t ψ) - U.U t ψ)) := by abel
    rw [hsplit]
    have htri : ‖(U_L.U t (P_L ψ) - U_L.U t (Wproj ψ)) +
          ((U_L.U t (Wproj ψ) - Wproj (U.U t ψ)) + (Wproj (U.U t ψ) - U.U t ψ))‖ ≤
        ‖U_L.U t (P_L ψ) - U_L.U t (Wproj ψ)‖ +
          (‖U_L.U t (Wproj ψ) - Wproj (U.U t ψ)‖ + ‖Wproj (U.U t ψ) - U.U t ψ‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    rw [norm_sub_rev (U_L.U t (Wproj ψ))] at htri
    linarith
  refine ⟨hbase, ?_⟩
  intro hpos
  have hnorm_diff : ‖((‖P_L ψ‖⁻¹ : ℝ) : ℂ) • P_L ψ - P_L ψ‖ ≤ ε_e := by
    have hfac : ((‖P_L ψ‖⁻¹ : ℝ) : ℂ) • P_L ψ - P_L ψ =
        (((‖P_L ψ‖⁻¹ - 1 : ℝ) : ℂ)) • P_L ψ := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [hfac, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hrew : |‖P_L ψ‖⁻¹ - 1| * ‖P_L ψ‖ = |1 - ‖P_L ψ‖| := by
      conv_lhs => arg 2; rw [← abs_of_pos hpos]
      rw [← abs_mul]
      congr 1
      field_simp [hpos.ne']
    rw [hrew]
    have hle1 : ‖P_L ψ‖ ≤ 1 := by
      calc
        ‖P_L ψ‖ ≤ ‖P_L‖ * ‖ψ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * 1 := mul_le_mul hPL_norm (le_of_eq hψ_norm) (norm_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
    have hbest : ‖ψ - P_L ψ‖ ≤ ‖ψ - Wproj ψ‖ := by
      have hpyth : ‖ψ - Wproj ψ‖ ^ 2 = ‖ψ - P_L ψ‖ ^ 2 + ‖P_L ψ - Wproj ψ‖ ^ 2 := by
        have hsp : ψ - Wproj ψ = (ψ - P_L ψ) + (P_L ψ - Wproj ψ) := by abel
        have horth : ⟪ψ - P_L ψ, P_L ψ - Wproj ψ⟫_ℂ = 0 := by
          have hid : ∀ v : H, P_L (P_L v) = P_L v := fun v =>
            congrArg (fun L : H →L[ℂ] H => L v) hPL_idem
          have hPsub : P_L ψ - Wproj ψ = P_L (ψ - Wproj ψ) := by rw [map_sub, hPLW]
          rw [hPsub, ← isSelfAdjoint_inner hPL_sa, map_sub, hid, sub_self, inner_zero_left]
        rw [hsp, norm_add_sq (𝕜 := ℂ), horth]
        simp
      nlinarith [norm_nonneg (ψ - P_L ψ), norm_nonneg (ψ - Wproj ψ), sq_nonneg ‖P_L ψ - Wproj ψ‖]
    have hlow : 1 - ε_e ≤ ‖P_L ψ‖ := by
      have htri : ‖ψ‖ - ‖P_L ψ‖ ≤ ‖ψ - P_L ψ‖ := norm_sub_norm_le ψ (P_L ψ)
      have hw := hW_err ψ hψ
      rw [hψ_norm, mul_one] at hw
      linarith
    linarith
  have hsplit : U_L.U t (((‖P_L ψ‖⁻¹ : ℝ) : ℂ) • P_L ψ) - U.U t ψ =
      U_L.U t (((‖P_L ψ‖⁻¹ : ℝ) : ℂ) • P_L ψ - P_L ψ) + (U_L.U t (P_L ψ) - U.U t ψ) := by
    rw [map_sub]; abel
  rw [hsplit]
  have htri := norm_add_le (U_L.U t (((‖P_L ψ‖⁻¹ : ℝ) : ℂ) • P_L ψ - P_L ψ))
    (U_L.U t (P_L ψ) - U.U t ψ)
  rw [U_L.unitary_norm] at htri
  linarith

theorem sufficient_cutoff_radius {g c A L0 : ℝ} (hg0 : 0 < g)
    (hc : 0 < c) (hA : 1 ≤ A) (hL : L0 = 32 * (c⁻¹ + 1) * (g⁻¹ * Real.sqrt A + A)) :
    (c / 4) * (g ^ 2)⁻¹ * agmonF (g ^ 2 * L0) ≥ A := by
  set q := g ^ 2 * L0
  have hq_nn : 0 ≤ q := by dsimp [q]; rw [hL]; positivity
  by_cases hq1 : q ≤ 1
  · have hF := agmonF_ge_small hq_nn hq1
    have hq_ge : 32 * (c⁻¹ + 1) * g * Real.sqrt A ≤ q := by
      dsimp [q]; rw [hL]
      have h1 : g ^ 2 * (32 * (c⁻¹ + 1) * (g⁻¹ * Real.sqrt A + A)) =
          32 * (c⁻¹ + 1) * g * Real.sqrt A + 32 * (c⁻¹ + 1) * g ^ 2 * A := by
        field_simp [hg0.ne']
      rw [h1]
      have hnn : 0 ≤ 32 * (c⁻¹ + 1) * g ^ 2 * A := by positivity
      linarith
    have hq2 : 1024 * (c⁻¹ + 1) ^ 2 * g ^ 2 * A ≤ q ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hq_ge 2
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at h1
      linarith
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hF2 : q ^ 2 / 4 ≤ agmonF q :=
      (div_le_div_of_nonneg_left (sq_nonneg q) (by positivity) (by linarith)).trans hF
    have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg0.ne'
    have hc1 : 1 ≤ c * (c⁻¹ + 1) ^ 2 := by
      have : c * (c⁻¹ + 1) ^ 2 = c⁻¹ + 2 + c := by field_simp [hc.ne']; ring
      rw [this]; linarith [inv_pos.mpr hc]
    have hstep : (c / 4) * (g ^ 2)⁻¹ * (1024 * (c⁻¹ + 1) ^ 2 * g ^ 2 * A / 4) =
        64 * (c * (c⁻¹ + 1) ^ 2) * A := by
      field_simp [hg2]; ring
    calc
      (c / 4) * (g ^ 2)⁻¹ * agmonF q ≥ (c / 4) * (g ^ 2)⁻¹ * (q ^ 2 / 4) := by gcongr
      _ ≥ (c / 4) * (g ^ 2)⁻¹ * (1024 * (c⁻¹ + 1) ^ 2 * g ^ 2 * A / 4) := by gcongr
      _ = 64 * (c * (c⁻¹ + 1) ^ 2) * A := hstep
      _ ≥ A := by nlinarith
  · push Not at hq1
    have hF := agmonF_ge_large hq1.le
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log (1 + q) := by
      have h1 : Real.log 2 ≤ Real.log (1 + q) := Real.log_le_log (by norm_num) (by linarith)
      linarith [two_thirds_lt_log_two]
    have hq_ge : 32 * (c⁻¹ + 1) * g ^ 2 * A ≤ q := by
      dsimp [q]; rw [hL]
      have hnn : 0 ≤ 32 * (c⁻¹ + 1) * g ^ 2 * (g⁻¹ * Real.sqrt A) := by positivity
      linarith
    have hF2 : q / 8 ≤ agmonF q := by
      have h1 : q * (1 / 2) / 4 ≤ q * Real.log (1 + q) / 4 := by gcongr
      linarith
    have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg0.ne'
    have hc1 : 1 ≤ c * (c⁻¹ + 1) := by
      have : c * (c⁻¹ + 1) = 1 + c := by field_simp [hc.ne']
      linarith
    have hstep : (c / 4) * (g ^ 2)⁻¹ * (32 * (c⁻¹ + 1) * g ^ 2 * A / 8) =
        (c * (c⁻¹ + 1)) * A := by
      field_simp [hg2]; ring
    calc
      (c / 4) * (g ^ 2)⁻¹ * agmonF q ≥ (c / 4) * (g ^ 2)⁻¹ * (q / 8) := by gcongr
      _ ≥ (c / 4) * (g ^ 2)⁻¹ * (32 * (c⁻¹ + 1) * g ^ 2 * A / 8) := by gcongr
      _ = (c * (c⁻¹ + 1)) * A := hstep
      _ ≥ A := by nlinarith

end FormProjectionAndDuhamel

section PeterWeylDimension

def weylCasimir {N : ℕ} (lam : Fin N → ℕ) : ℝ :=
  ∑ i : Fin N, (lam i : ℝ) * ((lam i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) -
    (∑ i : Fin N, (lam i : ℝ)) ^ 2 / (N : ℝ)

def weylDim {N : ℕ} (lam : Fin N → ℕ) : ℝ :=
  ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
    (((lam i : ℝ) - (lam j : ℝ) + ((j.1 : ℝ) - (i.1 : ℝ))) / ((j.1 : ℝ) - (i.1 : ℝ)))

theorem weylCasimir_ge_half_sq {N : ℕ} [Fact (2 ≤ N)] (lam : Fin N → ℕ)
    (hanti : Antitone lam) (hlast : lam ⟨N - 1, by have h : 2 ≤ N := Fact.out; omega⟩ = 0) :
    (lam ⟨0, by have h : 2 ≤ N := Fact.out; omega⟩ : ℝ) ^ 2 / 2 ≤ weylCasimir lam := by
  have hN : 2 ≤ N := Fact.out
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let i0 : Fin N := ⟨0, by omega⟩
  let iL : Fin N := ⟨N - 1, by omega⟩
  have hne : i0 ≠ iL := by
    intro h; have := congrArg Fin.val h; dsimp [i0, iL] at this; omega
  set μ := (∑ i : Fin N, (lam i : ℝ)) / (N : ℝ)
  have hvar : ∑ i : Fin N, (lam i : ℝ) ^ 2 - (∑ i : Fin N, (lam i : ℝ)) ^ 2 / (N : ℝ) =
      ∑ i : Fin N, ((lam i : ℝ) - μ) ^ 2 := by
    have hsum_μ : ∑ i : Fin N, (lam i : ℝ) = (N : ℝ) * μ := by
      dsimp [μ]; field_simp [hNpos.ne']
    have hexp : ∀ i : Fin N, ((lam i : ℝ) - μ) ^ 2 =
        (lam i : ℝ) ^ 2 - 2 * μ * (lam i : ℝ) + μ ^ 2 := fun i => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_μ]
    field_simp [hNpos.ne']
    ring
  have hlin : 0 ≤ ∑ i : Fin N, (lam i : ℝ) * ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) := by
    have hrev : ∑ i : Fin N, (lam i : ℝ) * ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) =
        ∑ i : Fin N, (lam i.rev : ℝ) * -((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ ?_
      intro i
      simp only [Fin.revPerm_apply, Fin.val_rev, Fin.rev_rev]
      have hcast : ((N - (i.1 + 1) : ℕ) : ℝ) = (N : ℝ) - ((i.1 : ℝ) + 1) := by
        have hlt : i.1 + 1 ≤ N := i.2
        rw [Nat.cast_sub hlt]; push_cast; ring
      rw [hcast]; ring
    have havg : 2 * ∑ i : Fin N, (lam i : ℝ) * ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) =
        ∑ i : Fin N, ((lam i : ℝ) - (lam i.rev : ℝ)) * ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) := by
      have h1 : ∑ i : Fin N, (lam i : ℝ) * ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) +
          ∑ i : Fin N, (lam i.rev : ℝ) * -((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) =
          ∑ i : Fin N, ((lam i : ℝ) - (lam i.rev : ℝ)) * ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      linarith
    have hnn : 0 ≤ ∑ i : Fin N, ((lam i : ℝ) - (lam i.rev : ℝ)) * ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) := by
      apply Finset.sum_nonneg
      intro i _
      rcases le_total i i.rev with hle | hle
      · have hlam : (lam i.rev : ℝ) ≤ (lam i : ℝ) := by exact_mod_cast hanti hle
        have hidx : 2 * ((i.1 : ℝ) + 1) ≤ (N : ℝ) + 1 := by
          have hv : i.1 ≤ N - (i.1 + 1) := hle
          have : 2 * (i.1 + 1) ≤ N + 1 := by omega
          exact_mod_cast this
        exact mul_nonneg (by linarith) (by linarith)
      · have hlam : (lam i : ℝ) ≤ (lam i.rev : ℝ) := by exact_mod_cast hanti hle
        have hidx : (N : ℝ) + 1 ≤ 2 * ((i.1 : ℝ) + 1) := by
          have hv : N - (i.1 + 1) ≤ i.1 := hle
          have : N + 1 ≤ 2 * (i.1 + 1) := by omega
          exact_mod_cast this
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith
  have htwo : ((lam i0 : ℝ) - μ) ^ 2 + ((lam iL : ℝ) - μ) ^ 2 ≤
      ∑ i : Fin N, ((lam i : ℝ) - μ) ^ 2 := by
    have hsub : ({i0, iL} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin N => ((lam i : ℝ) - μ) ^ 2)
      hsub (fun _ _ _ => sq_nonneg _)
    simpa [Finset.sum_pair hne] using hs
  have hpair : (lam i0 : ℝ) ^ 2 / 2 ≤ ((lam i0 : ℝ) - μ) ^ 2 + ((lam iL : ℝ) - μ) ^ 2 := by
    rw [hlast, Nat.cast_zero]
    nlinarith [sq_nonneg ((lam i0 : ℝ) - 2 * μ)]
  have hsplit : weylCasimir lam =
      (∑ i : Fin N, (lam i : ℝ) ^ 2 - (∑ i : Fin N, (lam i : ℝ)) ^ 2 / (N : ℝ)) +
      ∑ i : Fin N, (lam i : ℝ) * ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) := by
    unfold weylCasimir
    have h1 : ∀ i : Fin N, (lam i : ℝ) * ((lam i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) =
        (lam i : ℝ) ^ 2 + (lam i : ℝ) * ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib]; ring
  rw [hsplit, hvar]
  linarith

theorem weylDim_le {N : ℕ} [Fact (2 ≤ N)] (lam : Fin N → ℕ) (hanti : Antitone lam) :
    let i0 : Fin N := ⟨0, by have h : 2 ≤ N := Fact.out; omega⟩
    0 ≤ weylDim lam ∧ weylDim lam ≤ (1 + (lam i0 : ℝ)) ^ (N * (N - 1) / 2) := by
  intro i0
  have hfac (i j : Fin N) (hij : i < j) :
      0 ≤ ((lam i : ℝ) - (lam j : ℝ) + ((j.1 : ℝ) - (i.1 : ℝ))) / ((j.1 : ℝ) - (i.1 : ℝ)) ∧
      ((lam i : ℝ) - (lam j : ℝ) + ((j.1 : ℝ) - (i.1 : ℝ))) / ((j.1 : ℝ) - (i.1 : ℝ)) ≤
        1 + (lam i0 : ℝ) := by
    have hji : (1 : ℝ) ≤ (j.1 : ℝ) - (i.1 : ℝ) := by
      have : i.1 + 1 ≤ j.1 := hij
      have hcast : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast this
      linarith
    have hlam_ge : (lam j : ℝ) ≤ (lam i : ℝ) := by exact_mod_cast hanti hij.le
    have hlam_le : (lam i : ℝ) ≤ (lam i0 : ℝ) := by
      exact_mod_cast hanti (show i0 ≤ i from Nat.zero_le i.1)
    have hpos : 0 < (j.1 : ℝ) - (i.1 : ℝ) := by linarith
    constructor
    · apply div_nonneg (by linarith) hpos.le
    · rw [div_le_iff₀ hpos]
      have hdiff : (lam i : ℝ) - (lam j : ℝ) ≤ (lam i0 : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (lam j)]
      nlinarith
  have hpairs : ∑ i : Fin N, (Finset.univ.filter (fun j : Fin N => i < j)).card =
      N * (N - 1) / 2 := by
    have hcard (i : Fin N) : (Finset.univ.filter (fun j : Fin N => i < j)).card = N - 1 - i.1 := by
      have hbij : (Finset.univ.filter (fun j : Fin N => i < j)).card =
          (Finset.Ioo i.1 N).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ioo]; exact ⟨(Finset.mem_filter.mp hj).2, j.2⟩
        · intro j1 _ j2 _ h; exact Fin.ext h
        · intro k hk
          rw [Finset.mem_Ioo] at hk
          exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
      rw [hbij, Nat.card_Ioo]; omega
    simp_rw [hcard]
    have hsum : ∀ n : ℕ, ∑ i : Fin n, (n - 1 - i.1) = n * (n - 1) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        have hstep : ∑ i : Fin n, (n - i.1) = ∑ i : Fin n, (n - 1 - i.1) + n := by
          cases n with
          | zero => simp
          | succ m =>
            have h1 : ∀ i : Fin (m + 1), m + 1 - i.1 = (m - i.1) + 1 := fun i => by omega
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_one, Nat.add_sub_cancel]
        simp only [Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last, Nat.sub_self, add_zero]
        rw [hstep, ih]
        cases n with
        | zero => simp
        | succ m =>
          have hmul : (m + 1) * m / 2 + (m + 1) = (m + 1) * (m + 2) / 2 := by
            have heven : 2 ∣ (m + 1) * m := by
              rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · exact ⟨(2 * k + 1) * k, by ring⟩
              · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
            obtain ⟨q, hq⟩ := heven
            have h1 : (m + 1) * (m + 2) = 2 * (q + (m + 1)) := by linarith
            rw [hq, h1, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
          simpa [mul_comm] using hmul
    exact hsum N
  constructor
  · exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
      (hfac i j (Finset.mem_filter.mp hj).2).1
  · calc
      weylDim lam ≤ ∏ i : Fin N, ∏ _j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (1 + (lam i0 : ℝ)) :=
        Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j hj =>
          (hfac i j (Finset.mem_filter.mp hj).2).1)
          (fun i _ => Finset.prod_le_prod₀ (fun j hj => (hfac i j (Finset.mem_filter.mp hj).2).1)
            (fun j hj => (hfac i j (Finset.mem_filter.mp hj).2).2))
      _ = ∏ i : Fin N, (1 + (lam i0 : ℝ)) ^ (Finset.univ.filter (fun j : Fin N => i < j)).card := by
        simp [Finset.prod_const]
      _ = (1 + (lam i0 : ℝ)) ^ ∑ i : Fin N, (Finset.univ.filter (fun j : Fin N => i < j)).card :=
        Finset.prod_pow_eq_pow_sum _ _ _
      _ = (1 + (lam i0 : ℝ)) ^ (N * (N - 1) / 2) := by rw [hpairs]

theorem peter_weyl_dim_bound {N : ℕ} [Fact (2 ≤ N)] {L : ℝ} (hL : 0 ≤ L) :
    let B := Nat.floor (Real.sqrt 2 * L)
    let Weights := (Finset.univ : Finset (Fin (N - 1) → Fin (B + 1))).image
      (fun f : Fin (N - 1) → Fin (B + 1) =>
        fun i : Fin N => if h : i.1 < N - 1 then (f ⟨i.1, h⟩).1 else 0)
    let Active := Weights.filter fun lam =>
      Antitone lam ∧ lam ⟨N - 1, by have h : 2 ≤ N := Fact.out; omega⟩ = 0 ∧
        weylCasimir lam ≤ L ^ 2
    ∑ lam ∈ Active, weylDim lam ^ 2 ≤ (1 + Real.sqrt 2 * L) ^ (N ^ 2 - 1) := by
  intro B Weights Active
  have hN : 2 ≤ N := Fact.out
  let i0 : Fin N := ⟨0, by omega⟩
  have hB : (B : ℝ) ≤ Real.sqrt 2 * L := Nat.floor_le (by positivity)
  have hcard : Active.card ≤ (B + 1) ^ (N - 1) := by
    calc
      Active.card ≤ Weights.card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin (N - 1) → Fin (B + 1))).card := Finset.card_image_le
      _ = (B + 1) ^ (N - 1) := by simp
  have hterm (lam : Fin N → ℕ) (hlam : lam ∈ Active) :
      weylDim lam ^ 2 ≤ (1 + Real.sqrt 2 * L) ^ (N * (N - 1)) := by
    have hp := (Finset.mem_filter.mp hlam).2
    have hcas := weylCasimir_ge_half_sq lam hp.1 hp.2.1
    have hlam0_sq : (lam i0 : ℝ) ^ 2 ≤ (Real.sqrt 2 * L) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [hp.2.2]
    have hlam0 : (lam i0 : ℝ) ≤ Real.sqrt 2 * L := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (lam i0), mul_nonneg (Real.sqrt_nonneg 2) hL]
    obtain ⟨hdim0, hdim_le⟩ := weylDim_le lam hp.1
    have hdim_L : weylDim lam ≤ (1 + Real.sqrt 2 * L) ^ (N * (N - 1) / 2) :=
      hdim_le.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
    have hsq := pow_le_pow_left₀ hdim0 hdim_L 2
    rw [← pow_mul] at hsq
    have heven : N * (N - 1) / 2 * 2 = N * (N - 1) := by
      have hdvd : 2 ∣ N * (N - 1) := by
        rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by
            cases k with
            | zero => simp
            | succ m => rw [show m + 1 + (m + 1) - 1 = m + 1 + m by omega]; ring⟩
        · exact ⟨(2 * k + 1) * k, by simp; ring⟩
      exact Nat.div_mul_cancel hdvd
    rwa [heven] at hsq
  calc
    ∑ lam ∈ Active, weylDim lam ^ 2
        ≤ ∑ _lam ∈ Active, (1 + Real.sqrt 2 * L) ^ (N * (N - 1)) := Finset.sum_le_sum hterm
    _ = (Active.card : ℝ) * (1 + Real.sqrt 2 * L) ^ (N * (N - 1)) := by simp
    _ ≤ (((B + 1 : ℕ) : ℝ) ^ (N - 1)) * (1 + Real.sqrt 2 * L) ^ (N * (N - 1)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard
    _ ≤ (1 + Real.sqrt 2 * L) ^ (N - 1) * (1 + Real.sqrt 2 * L) ^ (N * (N - 1)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      push_cast; linarith
    _ = (1 + Real.sqrt 2 * L) ^ (N - 1 + N * (N - 1)) := (pow_add _ _ _).symm
    _ = (1 + Real.sqrt 2 * L) ^ (N ^ 2 - 1) := by
      congr 1
      have h1 : N - 1 + N * (N - 1) = (N + 1) * (N - 1) := by ring
      rw [h1]
      zify [show 1 ≤ N by omega, show 1 ≤ N ^ 2 by nlinarith]
      ring

end PeterWeylDimension

section SingleLinkLowerBound

variable {N : ℕ} [Fact (2 ≤ N)]

private theorem lie_inner_smul_right (x y : sunLieAlgebra N) (r : ℝ) :
    inner ℝ x (r • y) = r * inner ℝ x y := by
  change (x.valᴴ * (r • y.val)).trace.re = r * (x.valᴴ * y.val).trace.re
  rw [Matrix.mul_smul, Matrix.trace_smul]
  simp

private theorem frob_norm_mul_le (A B : Mat N) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have hsq : ‖A * B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc
      ∑ i : Fin N, ∑ j : Fin N, ‖(A * B) i j‖ ^ 2
          ≤ ∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        rw [Matrix.mul_apply]
        have h1 : ‖∑ k : Fin N, A i k * B k j‖ ≤ ∑ k : Fin N, ‖A i k‖ * ‖B k j‖ := by
          calc
            _ ≤ ∑ k : Fin N, ‖A i k * B k j‖ := norm_sum_le _ _
            _ = _ := Finset.sum_congr rfl fun k _ => norm_mul _ _
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖A i k‖) (fun k => ‖B k j‖))
      _ = (∑ i : Fin N, ∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ∑ j : Fin N, ‖B k j‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1; exact Finset.sum_comm
  nlinarith [norm_nonneg (A * B), mul_nonneg (norm_nonneg A) (norm_nonneg B)]

private theorem frob_norm_pow_le (A : Mat N) (n : ℕ) (hn : 1 ≤ n) : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [pow_succ, pow_succ]
      exact (frob_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (ih (Nat.succ_pos _)) (norm_nonneg _))

private theorem frob_pow_sub_pow_le (A B : Mat N) (r : ℝ) (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) :
    ∀ n : ℕ, ‖A ^ n - B ^ n‖ ≤ (n : ℝ) * r ^ (n - 1) * ‖A - B‖
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have hr : 0 ≤ r := (norm_nonneg A).trans hA
    have hsplit : A ^ (n + 2) - B ^ (n + 2) =
        A ^ (n + 1) * (A - B) + (A ^ (n + 1) - B ^ (n + 1)) * B := by
      noncomm_ring
    rw [hsplit]
    have hih := frob_pow_sub_pow_le A B r hA hB (n + 1)
    have h1 : ‖A ^ (n + 1) * (A - B)‖ ≤ r ^ (n + 1) * ‖A - B‖ := by
      calc
        _ ≤ ‖A ^ (n + 1)‖ * ‖A - B‖ := frob_norm_mul_le _ _
        _ ≤ ‖A‖ ^ (n + 1) * ‖A - B‖ :=
          mul_le_mul_of_nonneg_right (frob_norm_pow_le A (n + 1) (Nat.succ_pos _)) (norm_nonneg _)
        _ ≤ r ^ (n + 1) * ‖A - B‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg A) hA _) (norm_nonneg _)
    have h2 : ‖(A ^ (n + 1) - B ^ (n + 1)) * B‖ ≤ ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) * ‖A - B‖ := by
      calc
        _ ≤ ‖A ^ (n + 1) - B ^ (n + 1)‖ * ‖B‖ := frob_norm_mul_le _ _
        _ ≤ (((n + 1 : ℕ) : ℝ) * r ^ n * ‖A - B‖) * r :=
          mul_le_mul hih hB (norm_nonneg B) (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) * ‖A - B‖ := by rw [pow_succ]; ring
    have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
    have hcast : ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) * ‖A - B‖ =
        r ^ (n + 1) * ‖A - B‖ + ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) * ‖A - B‖ := by
      push_cast; ring
    rw [show n + 2 - 1 = n + 1 by omega]
    linarith [htri, hcast]

theorem exp_lower_bilipschitz (X Y : sunLieAlgebra N)
    (hX : ‖X.val‖ ≤ 1 / 4) (hY : ‖Y.val‖ ≤ 1 / 4) :
    (1 / 2 : ℝ) * ‖X.val - Y.val‖ ≤ ‖(lieFlow X 1).val - (lieFlow Y 1).val‖ := by
  have hseries (A : Mat N) : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℂ) • A ^ n)
      (NormedSpace.exp A) := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have hdiff_sum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℂ) • (X.val ^ n - Y.val ^ n))
      (NormedSpace.exp X.val - NormedSpace.exp Y.val) := by
    have hsub := (hseries X.val).sub (hseries Y.val)
    simpa only [smul_sub] using hsub
  have hrem_sum : HasSum (fun n : ℕ => ((n + 2).factorial : ℝ)⁻¹ • (X.val ^ (n + 2) - Y.val ^ (n + 2)))
      ((NormedSpace.exp X.val - NormedSpace.exp Y.val) - (X.val - Y.val)) := by
    have h2 := (hasSum_nat_add_iff' 2).mpr hdiff_sum
    have h01 : ∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹ : ℂ) • (X.val ^ i - Y.val ^ i) =
        X.val - Y.val := by
      simp [Finset.sum_range_succ]
    rw [h01] at h2
    convert h2 using 1
    funext n
    rw [← smul_one_smul ℂ ((n + 2).factorial : ℝ)⁻¹, Complex.real_smul, mul_one,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have hbound_term (n : ℕ) :
      ‖((n + 2).factorial : ℝ)⁻¹ • (X.val ^ (n + 2) - Y.val ^ (n + 2))‖ ≤
        (((n + 1).factorial : ℝ)⁻¹ * (1 / 4 : ℝ) ^ (n + 1)) * ‖X.val - Y.val‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hp := frob_pow_sub_pow_le X.val Y.val (1 / 4) hX hY (n + 2)
    have hfac : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    calc
      ((n + 2).factorial : ℝ)⁻¹ * ‖X.val ^ (n + 2) - Y.val ^ (n + 2)‖
          ≤ ((n + 2).factorial : ℝ)⁻¹ * (((n + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) * ‖X.val - Y.val‖) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (((n + 1).factorial : ℝ)⁻¹ * (1 / 4 : ℝ) ^ (n + 1)) * ‖X.val - Y.val‖ := by
        rw [hfac]; field_simp [hpos.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)))]
  have hexp_sum : HasSum (fun n : ℕ => ((n + 1).factorial : ℝ)⁻¹ * (1 / 4 : ℝ) ^ (n + 1))
      (Real.exp (1 / 4) - 1) := by
    have h0 : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (1 / 4 : ℝ) ^ n) (Real.exp (1 / 4)) := by
      simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (1 / 4 : ℝ)
    have h1 := (hasSum_nat_add_iff' 1).mpr h0
    simpa [Finset.sum_range_one] using h1
  have hrem_le : ‖(NormedSpace.exp X.val - NormedSpace.exp Y.val) - (X.val - Y.val)‖ ≤
      (Real.exp (1 / 4) - 1) * ‖X.val - Y.val‖ := by
    have hnorm_sum := hrem_sum.norm_le_of_bounded (hexp_sum.mul_right ‖X.val - Y.val‖) hbound_term
    exact hnorm_sum
  have he14 : Real.exp (1 / 4 : ℝ) - 1 ≤ 1 / 2 := by
    have he : Real.exp (1 : ℝ) < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h4 : Real.exp (1 / 4 : ℝ) ^ 4 < (3 / 2 : ℝ) ^ 4 := by
      rw [← Real.exp_natCast_mul]
      have hm : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
      rw [hm]
      linarith
    have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
    have hlt : Real.exp (1 / 4 : ℝ) < 3 / 2 := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hge 4
      linarith
    linarith
  have htri : ‖X.val - Y.val‖ - ‖NormedSpace.exp X.val - NormedSpace.exp Y.val‖ ≤
      ‖(NormedSpace.exp X.val - NormedSpace.exp Y.val) - (X.val - Y.val)‖ := by
    have h1 := norm_sub_norm_le (X.val - Y.val) (NormedSpace.exp X.val - NormedSpace.exp Y.val)
    rw [norm_sub_rev (X.val - Y.val)] at h1
    exact h1
  have hcoe : (lieFlow X 1).val = NormedSpace.exp X.val ∧
      (lieFlow Y 1).val = NormedSpace.exp Y.val := by
    simp [lieFlow]
  rw [hcoe.1, hcoe.2]
  nlinarith [norm_nonneg (X.val - Y.val)]

theorem sunHaar_matrixCap_le (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      (sunHaar N).real (matrixCap N r) ≤ C * r ^ (N ^ 2 - 1) := by
  have hN : 0 < N := by have h : 2 ≤ N := Fact.out; omega
  let d := Module.finrank ℝ (sunLieAlgebra N)
  have hd_eq : d = N ^ 2 - 1 := sunLie_finrank hN
  have hd_pos : 0 < d := by rw [hd_eq]; have hh : 2 ≤ N := Fact.out; exact Nat.sub_pos_of_lt (by nlinarith)
  let r0 : ℝ := 1 / (16 * Real.sqrt (d : ℝ))
  have hr0 : 0 < r0 := by positivity
  refine ⟨(32 * Real.sqrt (d : ℝ)) ^ d, by positivity, ?_⟩
  intro r hr
  rw [← hd_eq]
  by_cases hbig : r0 ≤ r
  · have hprob : (sunHaar N).real (matrixCap N r) ≤ 1 := by
      have h1 : sunHaar N (matrixCap N r) ≤ sunHaar N Set.univ := measure_mono (Set.subset_univ _)
      rw [measure_univ] at h1
      simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top h1
    have hge1 : 1 ≤ (32 * Real.sqrt (d : ℝ)) ^ d * r ^ d := by
      rw [← mul_pow]
      apply one_le_pow₀
      have : 1 ≤ 32 * Real.sqrt (d : ℝ) * r0 := by
        dsimp [r0]
        have hs : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd_pos)).ne'
        field_simp [hs]; norm_num
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    exact hprob.trans hge1
  · push Not at hbig
    let m : ℕ := Nat.floor (1 / (16 * r * Real.sqrt (d : ℝ)))
    have hm_pos : 1 ≤ m := by
      apply Nat.le_floor
      have h1 : 16 * r * Real.sqrt (d : ℝ) < 1 := by
        have := (lt_div_iff₀ (by positivity : 0 < 16 * Real.sqrt (d : ℝ))).mp hbig
        linarith
      rw [Nat.cast_one, one_le_div (by positivity)]
      exact h1.le
    have hm_ge : 1 / (32 * r * Real.sqrt (d : ℝ)) ≤ (m : ℝ) := by
      have hfl := Nat.lt_floor_add_one (1 / (16 * r * Real.sqrt (d : ℝ)))
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have h2 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
      have hlt : 1 / (16 * r * Real.sqrt (d : ℝ)) < 2 * (m : ℝ) := lt_of_lt_of_le hfl h2
      have heq : 1 / (32 * r * Real.sqrt (d : ℝ)) = (1 / (16 * r * Real.sqrt (d : ℝ))) / 2 := by ring
      rw [heq]; linarith
    let pt : (Axis N → Fin m) → sunLieAlgebra N := fun k =>
      ∑ i : Axis N, (4 * r * (k i : ℝ)) • sunLieBasis N i
    have hpt_inner (k : Axis N → Fin m) (i : Axis N) :
        inner ℝ (sunLieBasis N i) (pt k) = 4 * r * (k i : ℝ) := by
      have horth := orthonormal_iff_ite.1 (sunLieBasis N).orthonormal
      have hsum : inner ℝ (sunLieBasis N i) (pt k) =
          ∑ j : Axis N, inner ℝ (sunLieBasis N i) ((4 * r * (k j : ℝ)) • sunLieBasis N j) := by
        change (((sunLieBasis N i).val)ᴴ * (∑ j : Axis N, (4 * r * (k j : ℝ)) • sunLieBasis N j).val).trace.re = _
        rw [Submodule.coe_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        rfl
      rw [hsum]
      calc
        ∑ j : Axis N, inner ℝ (sunLieBasis N i) ((4 * r * (k j : ℝ)) • sunLieBasis N j)
            = ∑ j : Axis N, (4 * r * (k j : ℝ)) * inner ℝ (sunLieBasis N i) (sunLieBasis N j) :=
          Finset.sum_congr rfl fun j _ => lie_inner_smul_right _ _ _
        _ = (4 * r * (k i : ℝ)) * inner ℝ (sunLieBasis N i) (sunLieBasis N i) := by
          refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i) h)
          rw [horth i j, ite_eq_right (Ne.symm hji), mul_zero]
        _ = 4 * r * (k i : ℝ) := by rw [horth i i, ite_eq_left rfl, mul_one]
    have hpt_norm (k : Axis N → Fin m) : ‖(pt k).val‖ ≤ 1 / 4 := by
      have hsq : ‖pt k‖ ^ 2 = ∑ i : Axis N, (4 * r * (k i : ℝ)) ^ 2 := by
        have hh := (sunLieBasis N).sum_inner_mul_inner (pt k) (pt k)
        rw [real_inner_self_eq_norm_sq] at hh
        rw [← hh]
        apply Finset.sum_congr rfl; intro i _
        rw [real_inner_comm (sunLieBasis N i) (pt k), hpt_inner k i, sq]
      have hki (i : Axis N) : (4 * r * (k i : ℝ)) ^ 2 ≤ (1 / (4 * Real.sqrt (d : ℝ))) ^ 2 := by
        have hkm : (k i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (k i).2.le
        have hmle : (m : ℝ) ≤ 1 / (16 * r * Real.sqrt (d : ℝ)) := Nat.floor_le (by positivity)
        have hprod : 4 * r * (k i : ℝ) ≤ 1 / (4 * Real.sqrt (d : ℝ)) := by
          have h1 : 4 * r * (k i : ℝ) ≤ 4 * r * (1 / (16 * r * Real.sqrt (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (hkm.trans hmle) (by positivity)
          have h2 : 4 * r * (1 / (16 * r * Real.sqrt (d : ℝ))) = 1 / (4 * Real.sqrt (d : ℝ)) := by
            have hs : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd_pos)).ne'
            field_simp [hr.ne', hs]; ring
          linarith
        exact pow_le_pow_left₀ (by positivity) hprod 2
      have hsum_le : ‖pt k‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [hsq]
        calc
          ∑ i : Axis N, (4 * r * (k i : ℝ)) ^ 2
              ≤ ∑ _i : Axis N, (1 / (4 * Real.sqrt (d : ℝ))) ^ 2 := Finset.sum_le_sum fun i _ => hki i
          _ = (d : ℝ) * (1 / (4 * Real.sqrt (d : ℝ))) ^ 2 := by simp [Axis, d]
          _ = (1 / 4 : ℝ) ^ 2 := by
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ))]
            have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
            field_simp [hdne]
      change ‖pt k‖ ≤ 1 / 4
      nlinarith [norm_nonneg (pt k)]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Axis N → Fin m))
        (fun k => matrixBall (lieFlow (pt k) 1) r) := by
      intro k1 _ k2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro u hu1 hu2
      have hsep : 4 * r ≤ ‖(pt k1).val - (pt k2).val‖ := by
        have hex : ∃ i : Axis N, k1 i ≠ k2 i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨i0, hi0⟩ := hex
        have hdiff_sq : ‖pt k1 - pt k2‖ ^ 2 = ∑ i : Axis N, (4 * r * ((k1 i : ℝ) - (k2 i : ℝ))) ^ 2 := by
          have hrepr : ∀ i : Axis N, inner ℝ (sunLieBasis N i) (pt k1 - pt k2) =
              4 * r * ((k1 i : ℝ) - (k2 i : ℝ)) := by
            intro i
            rw [inner_sub_right, hpt_inner k1 i, hpt_inner k2 i]
            ring
          have hh := (sunLieBasis N).sum_inner_mul_inner (pt k1 - pt k2) (pt k1 - pt k2)
          rw [real_inner_self_eq_norm_sq] at hh
          rw [← hh]
          apply Finset.sum_congr rfl; intro i _
          rw [real_inner_comm (sunLieBasis N i) (pt k1 - pt k2), hrepr i, sq]
        have hone : (1 : ℝ) ≤ |(k1 i0 : ℝ) - (k2 i0 : ℝ)| := by
          have hne_val : (k1 i0).1 ≠ (k2 i0).1 := fun h => hi0 (Fin.ext h)
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have h1 : ((k1 i0).1 : ℝ) + 1 ≤ ((k2 i0).1 : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have h1 : ((k2 i0).1 : ℝ) + 1 ≤ ((k1 i0).1 : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        have hsq1 : (4 * r) ^ 2 ≤ ‖pt k1 - pt k2‖ ^ 2 := by
          rw [hdiff_sq]
          calc
            (4 * r) ^ 2 ≤ (4 * r * ((k1 i0 : ℝ) - (k2 i0 : ℝ))) ^ 2 := by
              conv_rhs => rw [mul_pow, ← sq_abs ((k1 i0 : ℝ) - (k2 i0 : ℝ))]
              have h1 : (1 : ℝ) ≤ |(k1 i0 : ℝ) - (k2 i0 : ℝ)| ^ 2 := by nlinarith
              nlinarith [sq_nonneg (4 * r)]
            _ ≤ _ := Finset.single_le_sum (f := fun i : Axis N => (4 * r * ((k1 i : ℝ) - (k2 i : ℝ))) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i0)
        change 4 * r ≤ ‖pt k1 - pt k2‖
        nlinarith [norm_nonneg (pt k1 - pt k2)]
      have hbilip := exp_lower_bilipschitz (pt k1) (pt k2) (hpt_norm k1) (hpt_norm k2)
      have htri : ‖(lieFlow (pt k1) 1).val - (lieFlow (pt k2) 1).val‖ ≤
          ‖u.val - (lieFlow (pt k1) 1).val‖ + ‖u.val - (lieFlow (pt k2) 1).val‖ := by
        have heq : (lieFlow (pt k1) 1).val - (lieFlow (pt k2) 1).val =
            (u.val - (lieFlow (pt k2) 1).val) - (u.val - (lieFlow (pt k1) 1).val) := by abel
        rw [heq]
        linarith [norm_sub_le (u.val - (lieFlow (pt k2) 1).val) (u.val - (lieFlow (pt k1) 1).val)]
      change ‖u.val - (lieFlow (pt k1) 1).val‖ < r at hu1
      change ‖u.val - (lieFlow (pt k2) 1).val‖ < r at hu2
      linarith
    have hmeas : ∑ k : Axis N → Fin m, sunHaar N (matrixBall (lieFlow (pt k) 1) r) ≤ 1 := by
      have hopen : ∀ k : Axis N → Fin m, MeasurableSet (matrixBall (lieFlow (pt k) 1) r) := fun k =>
        (isOpen_lt (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet
      rw [← measure_biUnion_finset hdisj (fun k _ => hopen k)]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    simp_rw [matrixBall_measure] at hmeas
    have hcard_grid : (Finset.univ : Finset (Axis N → Fin m)).card = m ^ d := by
      simp [Axis, d]
    rw [Finset.sum_const, hcard_grid, nsmul_eq_mul] at hmeas
    have hreal : ((m ^ d : ℕ) : ℝ) * (sunHaar N).real (matrixCap N r) ≤ 1 := by
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hmeas
      simpa [measureReal_def, ENNReal.toReal_mul] using h1
    have hmd : (1 / (32 * r * Real.sqrt (d : ℝ))) ^ d ≤ (m : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) hm_ge d
    have hreal2 : (1 / (32 * r * Real.sqrt (d : ℝ))) ^ d * (sunHaar N).real (matrixCap N r) ≤ 1 := by
      have hcast : ((m ^ d : ℕ) : ℝ) = (m : ℝ) ^ d := by push_cast; rfl
      rw [hcast] at hreal
      exact (mul_le_mul_of_nonneg_right hmd ENNReal.toReal_nonneg).trans hreal
    have hpos_fac : 0 < (32 * r * Real.sqrt (d : ℝ)) ^ d := by positivity
    rw [one_div, inv_pow, inv_mul_le_iff₀ hpos_fac, mul_one] at hreal2
    calc
      (sunHaar N).real (matrixCap N r) ≤ (32 * r * Real.sqrt (d : ℝ)) ^ d := hreal2
      _ = (32 * Real.sqrt (d : ℝ)) ^ d * r ^ d := by
        rw [← mul_pow]; congr 1; ring

theorem haar_cap_rank_average {d : ℕ} (φ : Fin d → SUN N → ℂ)
    (hcont : ∀ k, Continuous (φ k))
    (hnorm : ∀ k, ∫ u : SUN N, ‖φ k u‖ ^ 2 ∂sunHaar N = 1) (r : ℝ) :
    ∫ v : SUN N, (∑ k : Fin d, ∫ u : SUN N,
        (matrixBall v r).indicator (fun u => ‖φ k u‖ ^ 2) u ∂sunHaar N) ∂sunHaar N =
      (d : ℝ) * (sunHaar N).real (matrixCap N r) := by
  have hmeas_pair : MeasurableSet {p : SUN N × SUN N | ‖p.2.val - p.1.val‖ < r} :=
    (isOpen_lt ((continuous_subtypeVal.comp continuous_snd).sub
      (continuous_subtypeVal.comp continuous_fst)).norm continuous_const).measurableSet
  have hterm (k : Fin d) :
      ∫ v : SUN N, (∫ u : SUN N,
          (matrixBall v r).indicator (fun u => ‖φ k u‖ ^ 2) u ∂sunHaar N) ∂sunHaar N =
        (sunHaar N).real (matrixCap N r) := by
    have hjoint : Integrable (fun p : SUN N × SUN N =>
        {q : SUN N × SUN N | ‖q.2.val - q.1.val‖ < r}.indicator
          (fun q => ‖φ k q.2‖ ^ 2) p) ((sunHaar N).prod (sunHaar N)) :=
      (((hcont k).comp continuous_snd).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.indicator hmeas_pair
    have hrew : ∀ v u : SUN N,
        (matrixBall v r).indicator (fun u => ‖φ k u‖ ^ 2) u =
          {q : SUN N × SUN N | ‖q.2.val - q.1.val‖ < r}.indicator
            (fun q => ‖φ k q.2‖ ^ 2) (v, u) := by
      intro v u
      by_cases h : ‖u.val - v.val‖ < r
      · simp [matrixBall, Set.indicator_of_mem, h]
      · simp [matrixBall, Set.indicator_of_notMem, h]
    simp_rw [hrew]
    rw [integral_integral_swap hjoint]
    have hinner (u : SUN N) :
        ∫ v : SUN N, {q : SUN N × SUN N | ‖q.2.val - q.1.val‖ < r}.indicator
          (fun q => ‖φ k q.2‖ ^ 2) (v, u) ∂sunHaar N =
          (sunHaar N).real (matrixCap N r) * ‖φ k u‖ ^ 2 := by
      have hind : (fun v : SUN N =>
          {q : SUN N × SUN N | ‖q.2.val - q.1.val‖ < r}.indicator
            (fun q => ‖φ k q.2‖ ^ 2) (v, u)) =
          (matrixBall u r).indicator (fun _ => ‖φ k u‖ ^ 2) := by
        funext v
        by_cases h : ‖u.val - v.val‖ < r
        · have h' : ‖v.val - u.val‖ < r := by rwa [norm_sub_rev]
          simp [matrixBall, Set.indicator_of_mem, h, h']
        · have h' : ¬‖v.val - u.val‖ < r := by rwa [norm_sub_rev]
          simp [matrixBall, Set.indicator_of_notMem, h, h']
      have hm : MeasurableSet (matrixBall u r) :=
        (isOpen_lt (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet
      rw [hind, integral_indicator_const _ hm, smul_eq_mul, measureReal_def, matrixBall_measure,
        ← measureReal_def]
    simp_rw [hinner, integral_const_mul, hnorm k, mul_one]
  rw [integral_finset_sum]
  · simp_rw [hterm]; simp
  · intro k _
    have hjoint : Integrable (fun p : SUN N × SUN N =>
        {q : SUN N × SUN N | ‖q.2.val - q.1.val‖ < r}.indicator
          (fun q => ‖φ k q.2‖ ^ 2) p) ((sunHaar N).prod (sunHaar N)) :=
      (((hcont k).comp continuous_snd).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.indicator hmeas_pair
    refine (hjoint.integral_prod_left).congr (Filter.Eventually.of_forall fun v => ?_)
    apply integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases h : ‖u.val - v.val‖ < r <;> simp [matrixBall, h]

theorem single_link_rank_lower_bound (N : ℕ) [Fact (2 ≤ N)] :
    ∃ c : ℝ, 0 < c ∧ ∀ (A g η δ : ℝ), 0 < A → 0 < g → 0 ≤ δ → Real.sqrt δ < η →
      ∀ (d : ℕ),
        (η - Real.sqrt δ) ^ 2 ≤ (d : ℝ) * (sunHaar N).real (matrixCap N (A * g)) →
        c * (η - Real.sqrt δ) ^ 2 * (A * g)⁻¹ ^ (N ^ 2 - 1) ≤ (d : ℝ) := by
  obtain ⟨C, hC, hvol⟩ := sunHaar_matrixCap_le N
  refine ⟨1 / (C + 1), by positivity, ?_⟩
  intro A g η δ hA hg hδ hη d hretain
  have hAg : 0 < A * g := mul_pos hA hg
  have hv := hvol (A * g) hAg
  have h1 : (η - Real.sqrt δ) ^ 2 ≤ (d : ℝ) * ((C + 1) * (A * g) ^ (N ^ 2 - 1)) := by
    have hC1 : C * (A * g) ^ (N ^ 2 - 1) ≤ (C + 1) * (A * g) ^ (N ^ 2 - 1) := by
      have : 0 ≤ (A * g) ^ (N ^ 2 - 1) := by positivity
      nlinarith
    exact hretain.trans (mul_le_mul_of_nonneg_left (hv.trans hC1) (Nat.cast_nonneg d))
  rw [inv_pow]
  have hpos : 0 < (C + 1) * (A * g) ^ (N ^ 2 - 1) := by positivity
  have hdiv : (η - Real.sqrt δ) ^ 2 / ((C + 1) * (A * g) ^ (N ^ 2 - 1)) ≤ (d : ℝ) :=
    (div_le_iff₀ hpos).mpr (by linarith)
  have hC1_ne : C + 1 ≠ 0 := by linarith
  have hAg_ne : (A * g) ^ (N ^ 2 - 1) ≠ 0 := by positivity
  calc
    1 / (C + 1) * (η - Real.sqrt δ) ^ 2 * ((A * g) ^ (N ^ 2 - 1))⁻¹
        = (η - Real.sqrt δ) ^ 2 / ((C + 1) * (A * g) ^ (N ^ 2 - 1)) := by field_simp [hC1_ne, hAg_ne]
    _ ≤ (d : ℝ) := hdiv

end SingleLinkLowerBound

end Digitization.HardWall
