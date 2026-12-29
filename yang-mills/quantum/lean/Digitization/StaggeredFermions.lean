module

public import Digitization.AgmonWeight
public import Digitization.HardWall
public import Digitization.MagneticFastForward
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

open scoped BigOperators InnerProductSpace
open Set Finset Real Filter Topology
open Digitization.AgmonWeight
open Digitization.HardWall
open Digitization.MagneticFastForward

namespace Digitization.StaggeredFermions

section FixedVolumeStaggeredFermions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem staggered_phys_bottom_bounds
    (H_g F : H →L[ℂ] H) (phys : Submodule ℂ H) (Eg Ephys BF : ℝ)
    (_hBF : 0 ≤ BF)
    (hF_norm : ∀ v : H, |(⟪v, F v⟫_ℂ).re| ≤ BF * ‖v‖ ^ 2)
    (hEg_lb : ∀ v : H, Eg * ‖v‖ ^ 2 ≤ (⟪v, H_g v⟫_ℂ).re)
    (hphys_lb : ∀ v ∈ phys, Ephys * ‖v‖ ^ 2 ≤ (⟪v, (H_g + F) v⟫_ℂ).re)
    (hphys_inf : ∀ ε : ℝ, 0 < ε → ∃ v ∈ phys, ‖v‖ = 1 ∧ (⟪v, (H_g + F) v⟫_ℂ).re ≤ Ephys + ε)
    (htrial : ∀ ε : ℝ, 0 < ε → ∃ v ∈ phys, ‖v‖ = 1 ∧ (⟪v, H_g v⟫_ℂ).re ≤ Eg + ε) :
    Eg - BF ≤ Ephys ∧ Ephys ≤ Eg + BF := by
  constructor
  · by_contra hlt
    push Not at hlt
    have hε : 0 < (Eg - BF - Ephys) / 2 := by linarith
    obtain ⟨v, _, hv1, hle⟩ := hphys_inf ((Eg - BF - Ephys) / 2) hε
    have h1 := hEg_lb v
    have h2 := (abs_le.mp (hF_norm v)).1
    have hadd : (⟪v, (H_g + F) v⟫_ℂ).re = (⟪v, H_g v⟫_ℂ).re + (⟪v, F v⟫_ℂ).re := by
      simp [inner_add_right]
    rw [hv1, one_pow, mul_one] at h1 h2
    linarith
  · by_contra hlt
    push Not at hlt
    have hε : 0 < (Ephys - (Eg + BF)) / 2 := by linarith
    obtain ⟨v, hv_mem, hv1, hle⟩ := htrial ((Ephys - (Eg + BF)) / 2) hε
    have h1 := hphys_lb v hv_mem
    have h2 := (abs_le.mp (hF_norm v)).2
    have hadd : (⟪v, (H_g + F) v⟫_ℂ).re = (⟪v, H_g v⟫_ℂ).re + (⟪v, F v⟫_ℂ).re := by
      simp [inner_add_right]
    rw [hv1, one_pow, mul_one] at h1 h2
    linarith

theorem staggered_simultaneous_freezing {M : ℕ}
    (H_g F : H →L[ℂ] H) (T : Fin M → H →L[ℂ] H)
    (Eg Ephys BF C : ℝ)
    (hF_norm : ∀ v : H, |(⟪v, F v⟫_ℂ).re| ≤ BF * ‖v‖ ^ 2)
    (hEphys_ub : Ephys ≤ Eg + BF)
    (hpure_freeze : ∀ (S : Finset (Fin M)) (u : H),
      ∑ e ∈ S, (⟪u, T e u⟫_ℂ).re ≤
        ((⟪u, H_g u⟫_ℂ).re - Eg * ‖u‖ ^ 2) + C * (S.card : ℝ) * ‖u‖ ^ 2) :
    ∀ (S : Finset (Fin M)) (u : H),
      ∑ e ∈ S, (⟪u, T e u⟫_ℂ).re ≤
        ((⟪u, (H_g + F) u⟫_ℂ).re - Ephys * ‖u‖ ^ 2) +
          (C * (S.card : ℝ) + 2 * BF) * ‖u‖ ^ 2 := by
  intro S u
  have h1 := hpure_freeze S u
  have h2 := (abs_le.mp (hF_norm u)).1
  have hadd : (⟪u, (H_g + F) u⟫_ℂ).re = (⟪u, H_g u⟫_ℂ).re + (⟪u, F u⟫_ℂ).re := by
    simp [inner_add_right]
  have h3 : (Ephys - Eg) * ‖u‖ ^ 2 ≤ BF * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hexp : (C * (S.card : ℝ) + 2 * BF) * ‖u‖ ^ 2 =
      C * (S.card : ℝ) * ‖u‖ ^ 2 + 2 * (BF * ‖u‖ ^ 2) := by ring
  have h4 : (Ephys - Eg) * ‖u‖ ^ 2 = Ephys * ‖u‖ ^ 2 - Eg * ‖u‖ ^ 2 := by ring
  linarith

theorem staggered_agmon_uniform_bound {M P : ℕ}
    (sys : ShellSystem H M P) (Win : Submodule ℂ H) [FiniteDimensional ℂ Win]
    (E BF : ℝ) (hE : 0 ≤ E) (hBF : 0 ≤ BF)
    (hWin_inv : ∀ ψ ∈ Win, sys.A ψ ∈ Win)
    (hWin_norm : ∀ ψ ∈ Win, ‖sys.A ψ‖ ≤ (E + 2 * BF) * ‖ψ‖)
    (S : Finset (Fin M)) (b : ℝ) :
    let α := sys.agmonAlpha
    let W := sys.diagWeight (sys.agmonWeight S α b)
    let C1 := sys.C0 + 1
    ∀ φ ∈ Win, ‖W φ‖ ≤ Real.sqrt 2 * Real.exp (2 * α * ((E + 2 * BF) + C1 * (S.card : ℝ))) * ‖φ‖ :=
  sys.agmon_uniform_bound Win (E + 2 * BF) (by linarith) hWin_inv hWin_norm S b

theorem staggered_fixed_volume_gate_bound
    (C_par C_poly : ℝ) (deg_poly : ℕ)
    (hCpar : 1 ≤ C_par) (hCpoly : 0 < C_poly) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (M P : ℕ) (g E BF T ε R b0 m δ G_evol : ℝ),
        1 ≤ M → 0 < g → g ≤ 1 →
        0 ≤ E → 0 ≤ BF → 0 ≤ T → 0 < ε → ε ≤ 1 → 0 ≤ R →
        (P : ℝ) ≤ C_par * (M : ℝ) → BF ≤ C_par * (M : ℝ) →
        (∀ Af, Af = 1 + E + BF + Real.log (((2 + (M : ℝ)) * (2 + T)) / ε) →
          R ≤ C_par * (Real.sqrt Af + g * Af) ∧ b0 ≤ C_par * (g⁻¹ * Real.sqrt Af + Af)) →
        0 ≤ b0 →
        m ≤ C_par * ((1 + T) * (2 * (P : ℝ) / g ^ 2 + (M : ℝ) * (1 + R ^ 2) + BF) +
          Real.log (2 / ε) + 1) →
        0 ≤ m →
        ε / (C_par * (1 + T) * (M : ℝ) * (1 + R ^ 2 + BF)) ≤ δ →
        0 < δ → δ ≤ 1 →
        let L : ℝ := Real.log (((2 + (M : ℝ)) * (2 + T) * (2 + E) * (2 + g⁻¹)) / ε)
        G_evol ≤ C_poly * (M : ℝ) * (1 + T * (1 + R ^ 2)) *
          (1 + Real.log (1 + b0 + m) + Real.log (1 / δ)) ^ deg_poly →
        G_evol ≤ K * (M : ℝ) * (1 + T * (1 + R ^ 2)) * (1 + L) ^ deg_poly := by
  have hCpar_pos : 0 < C_par := by linarith
  have hCpar2 : C_par ≤ C_par ^ 2 := le_self_pow₀ hCpar (by norm_num)
  have hCpar14 : C_par ≤ C_par ^ 4 := le_self_pow₀ hCpar (by norm_num)
  have hCpar04 : 1 ≤ C_par ^ 4 := one_le_pow₀ hCpar
  have hCpar05 : 1 ≤ C_par ^ 5 := one_le_pow₀ hCpar
  have hCpar25 : C_par ^ 2 ≤ C_par ^ 5 := pow_le_pow_right₀ hCpar (by norm_num)
  have hCpar15 : C_par ≤ C_par ^ 5 := le_self_pow₀ hCpar (by norm_num)
  let c0 : ℝ := 79 * C_par ^ 5
  have hc0_ge1 : 1 ≤ c0 := by dsimp [c0]; linarith
  have hlogc0_nn : 0 ≤ Real.log c0 := Real.log_nonneg hc0_ge1
  let B : ℝ := 9 + 2 * Real.log c0
  have hB_pos : 0 < B := by dsimp [B]; linarith
  refine ⟨C_poly * B ^ deg_poly, by positivity, ?_⟩
  intro M P g E BF T ε R b0 m δ G_evol hM hg0 hg1 hE hBF hT hε hε1 hR0
    hP_le hBF_le hA_def hb0_nn hm_le hm_nn hδ_ge hδ0 hδ1 L hG
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hg_inv_ge1 : 1 ≤ g⁻¹ := (one_le_inv₀ hg0).mpr hg1
  have hA : (3 : ℝ) ≤ 2 + (M : ℝ) := by linarith
  have hB' : (2 : ℝ) ≤ 2 + T := by linarith
  have hC' : (2 : ℝ) ≤ 2 + E := by linarith
  have hD' : (3 : ℝ) ≤ 2 + g⁻¹ := by linarith
  have hAB : (6 : ℝ) ≤ (2 + (M : ℝ)) * (2 + T) := by
    calc (6 : ℝ) = 3 * 2 := by norm_num
      _ ≤ (2 + (M : ℝ)) * (2 + T) := mul_le_mul hA hB' (by norm_num) (by linarith)
  have hABC : (12 : ℝ) ≤ (2 + (M : ℝ)) * (2 + T) * (2 + E) := by
    calc (12 : ℝ) = 6 * 2 := by norm_num
      _ ≤ ((2 + (M : ℝ)) * (2 + T)) * (2 + E) := mul_le_mul hAB hC' (by norm_num) (by linarith)
  have hnum36 : (36 : ℝ) ≤ (2 + (M : ℝ)) * (2 + T) * (2 + E) * (2 + g⁻¹) := by
    calc (36 : ℝ) = 12 * 3 := by norm_num
      _ ≤ ((2 + (M : ℝ)) * (2 + T) * (2 + E)) * (2 + g⁻¹) := mul_le_mul hABC hD' (by norm_num) (by linarith)
  obtain ⟨Z, hZ_eq⟩ : ∃ Z : ℝ, Z = ((2 + (M : ℝ)) * (2 + T) * (2 + E) * (2 + g⁻¹)) / ε := ⟨_, rfl⟩
  obtain ⟨Af, hAf_eq⟩ : ∃ Af : ℝ, Af = 1 + E + BF + Real.log (((2 + (M : ℝ)) * (2 + T)) / ε) := ⟨_, rfl⟩
  have hL_eq : L = Real.log Z := by dsimp only [L]; rw [hZ_eq]
  have hlog_mono : Real.log (((2 + (M : ℝ)) * (2 + T)) / ε) ≤ Real.log Z := by
    rw [hZ_eq]
    apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_right _ hε.le
    calc
      (2 + (M : ℝ)) * (2 + T)
          ≤ (2 + (M : ℝ)) * (2 + T) * (2 + E) := le_mul_of_one_le_right (by linarith) (by linarith)
      _ ≤ (2 + (M : ℝ)) * (2 + T) * (2 + E) * (2 + g⁻¹) :=
        le_mul_of_one_le_right (by linarith) (by linarith)
  have hAf_ge1 : 1 ≤ Af := by
    have h1 : 1 ≤ ((2 + (M : ℝ)) * (2 + T)) / ε := by
      rw [one_le_div hε]; linarith
    have h2 : 0 ≤ Real.log (((2 + (M : ℝ)) * (2 + T)) / ε) := Real.log_nonneg h1
    rw [hAf_eq]; linarith
  obtain ⟨hR_le, hb0_le⟩ := hA_def Af hAf_eq
  have hle_Z : ∀ x : ℝ, x ≤ (2 + (M : ℝ)) * (2 + T) * (2 + E) * (2 + g⁻¹) → x ≤ Z := fun x hx => by
    rw [hZ_eq]
    exact hx.trans (le_div_self (by linarith) hε hε1)
  have hZ_ge : 36 ≤ Z := hle_Z 36 hnum36
  have hZ1 : (1 : ℝ) ≤ Z := by linarith
  have hZ_pos : 0 < Z := by linarith
  have hM_le_Z : (M : ℝ) ≤ Z := hle_Z _ (by
    calc
      (M : ℝ) ≤ 2 + (M : ℝ) := by linarith
      _ ≤ (2 + (M : ℝ)) * (2 + T) := le_mul_of_one_le_right (by linarith) (by linarith)
      _ ≤ (2 + (M : ℝ)) * (2 + T) * (2 + E) := le_mul_of_one_le_right (by linarith) (by linarith)
      _ ≤ (2 + (M : ℝ)) * (2 + T) * (2 + E) * (2 + g⁻¹) :=
        le_mul_of_one_le_right (by linarith) (by linarith))
  have hT_le_Z : 1 + T ≤ Z := hle_Z _ (by
    calc
      1 + T ≤ 2 + T := by linarith
      _ ≤ (2 + (M : ℝ)) * (2 + T) := le_mul_of_one_le_left (by linarith) (by linarith)
      _ ≤ (2 + (M : ℝ)) * (2 + T) * (2 + E) := le_mul_of_one_le_right (by linarith) (by linarith)
      _ ≤ (2 + (M : ℝ)) * (2 + T) * (2 + E) * (2 + g⁻¹) :=
        le_mul_of_one_le_right (by linarith) (by linarith))
  have hE_le_Z : E ≤ Z := hle_Z _ (by
    calc
      E ≤ 2 + E := by linarith
      _ ≤ ((2 + (M : ℝ)) * (2 + T)) * (2 + E) := le_mul_of_one_le_left (by linarith) (by linarith)
      _ ≤ (2 + (M : ℝ)) * (2 + T) * (2 + E) * (2 + g⁻¹) :=
        le_mul_of_one_le_right (by linarith) (by linarith))
  have hg_le_Z : g⁻¹ ≤ Z := hle_Z _ (by
    calc
      g⁻¹ ≤ 2 + g⁻¹ := by linarith
      _ ≤ ((2 + (M : ℝ)) * (2 + T) * (2 + E)) * (2 + g⁻¹) :=
        le_mul_of_one_le_left (by linarith) (by linarith))
  have hε_le_Z : 1 / ε ≤ Z := by
    rw [hZ_eq]
    exact div_le_div_of_nonneg_right (by linarith) hε.le
  have hlogZ_nn : 0 ≤ Real.log Z := Real.log_nonneg hZ1
  have hlogZ_le_Z : Real.log Z ≤ Z := by
    have h1 : Real.log Z ≤ Z - 1 := Real.log_le_sub_one_of_pos hZ_pos
    linarith
  have hP_le_Z : (P : ℝ) ≤ C_par * Z :=
    hP_le.trans (mul_le_mul_of_nonneg_left hM_le_Z hCpar_pos.le)
  have hBF_le_Z : BF ≤ C_par * Z :=
    hBF_le.trans (mul_le_mul_of_nonneg_left hM_le_Z hCpar_pos.le)
  have hZ_pow02 : 1 ≤ Z ^ 2 := one_le_pow₀ hZ1
  have hZ_pow12 : Z ≤ Z ^ 2 := le_self_pow₀ hZ1 (by norm_num)
  have hZ_pow13 : Z ≤ Z ^ 3 := le_self_pow₀ hZ1 (by norm_num)
  have hZ_pow04 : 1 ≤ Z ^ 4 := one_le_pow₀ hZ1
  have hZ_pow14 : Z ≤ Z ^ 4 := le_self_pow₀ hZ1 (by norm_num)
  have hZ_pow24 : Z ^ 2 ≤ Z ^ 4 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hAf_le_Z : Af ≤ 4 * C_par * Z := by
    have hZ_le_CZ : Z ≤ C_par * Z := le_mul_of_one_le_left hZ_pos.le hCpar
    rw [hAf_eq]
    linarith
  have hsqrt_Af : Real.sqrt Af ≤ Af :=
    Real.sqrt_le_iff.mpr ⟨by linarith, le_self_pow₀ hAf_ge1 (by norm_num)⟩
  have hR_le_Z : R ≤ 8 * C_par ^ 2 * Z := by
    have hgAf : g * Af ≤ Af := mul_le_of_le_one_left (by linarith) hg1
    have hsum : Real.sqrt Af + g * Af ≤ 8 * C_par * Z := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hCpar_pos.le
    exact hR_le.trans (hmul.trans_eq (by ring))
  have hb0_le_Z : b0 ≤ 8 * C_par ^ 2 * Z ^ 2 := by
    have h1 : g⁻¹ * Real.sqrt Af ≤ Z * (4 * C_par * Z) :=
      mul_le_mul hg_le_Z (hsqrt_Af.trans hAf_le_Z) (Real.sqrt_nonneg _) hZ_pos.le
    have h2 : Af ≤ 4 * C_par * Z ^ 2 :=
      hAf_le_Z.trans (mul_le_mul_of_nonneg_left hZ_pow12 (by positivity))
    have hsum : g⁻¹ * Real.sqrt Af + Af ≤ 8 * C_par * Z ^ 2 := by
      have hrew : Z * (4 * C_par * Z) = 4 * C_par * Z ^ 2 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hCpar_pos.le
    exact hb0_le.trans (hmul.trans_eq (by ring))
  have hR2_le : 1 + R ^ 2 ≤ 65 * C_par ^ 4 * Z ^ 2 := by
    have hsq : R ^ 2 ≤ (8 * C_par ^ 2 * Z) ^ 2 := pow_le_pow_left₀ hR0 hR_le_Z 2
    have hrew : (8 * C_par ^ 2 * Z) ^ 2 = 64 * C_par ^ 4 * Z ^ 2 := by ring
    have h1le : 1 ≤ C_par ^ 4 * Z ^ 2 := one_le_mul_of_one_le_of_one_le hCpar04 hZ_pow02
    linarith
  have hm_le_Z : m ≤ 70 * C_par ^ 5 * Z ^ 4 := by
    have hterm1 : 2 * (P : ℝ) / g ^ 2 ≤ 2 * C_par * Z ^ 3 := by
      rw [div_eq_mul_inv, ← inv_pow]
      have hg2 : g⁻¹ ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (by positivity) hg_le_Z 2
      have h1 : 2 * (P : ℝ) * g⁻¹ ^ 2 ≤ (2 * C_par * Z) * Z ^ 2 :=
        mul_le_mul (by linarith) hg2 (by positivity) (by positivity)
      exact h1.trans_eq (by ring)
    have hterm2 : (M : ℝ) * (1 + R ^ 2) ≤ 65 * C_par ^ 4 * Z ^ 3 := by
      have h1 := mul_le_mul hM_le_Z hR2_le (by positivity) hZ_pos.le
      exact h1.trans_eq (by ring)
    have hterm1' : 2 * (P : ℝ) / g ^ 2 ≤ 2 * C_par ^ 4 * Z ^ 3 :=
      hterm1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCpar14 (by norm_num)) (by positivity))
    have hBF3 : BF ≤ C_par ^ 4 * Z ^ 3 :=
      hBF_le_Z.trans (mul_le_mul hCpar14 hZ_pow13 hZ_pos.le (by positivity))
    have hbrack : 2 * (P : ℝ) / g ^ 2 + (M : ℝ) * (1 + R ^ 2) + BF ≤ 68 * C_par ^ 4 * Z ^ 3 := by
      linarith
    have hprod : (1 + T) * (2 * (P : ℝ) / g ^ 2 + (M : ℝ) * (1 + R ^ 2) + BF) ≤ 68 * C_par ^ 4 * Z ^ 4 := by
      have h1 := mul_le_mul hT_le_Z hbrack (by positivity) hZ_pos.le
      exact h1.trans_eq (by ring)
    have hlog2 : Real.log (2 / ε) + 1 ≤ 2 * C_par ^ 4 * Z ^ 4 := by
      have h1 : Real.log (2 / ε) ≤ 2 / ε - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : 2 / ε = 2 * (1 / ε) := by ring
      have h3 : Z ≤ C_par ^ 4 * Z ^ 4 :=
        hZ_pow14.trans (le_mul_of_one_le_left (by positivity) hCpar04)
      linarith
    have hsum : (1 + T) * (2 * (P : ℝ) / g ^ 2 + (M : ℝ) * (1 + R ^ 2) + BF) + Real.log (2 / ε) + 1 ≤
        70 * C_par ^ 4 * Z ^ 4 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hCpar_pos.le
    exact hm_le.trans (hmul.trans_eq (by ring))
  have h1bm : 1 + b0 + m ≤ c0 * Z ^ 4 := by
    have h1le : 1 ≤ C_par ^ 5 * Z ^ 4 := one_le_mul_of_one_le_of_one_le hCpar05 hZ_pow04
    have hb0' : b0 ≤ 8 * C_par ^ 5 * Z ^ 4 :=
      hb0_le_Z.trans (by
        have h1 := mul_le_mul hCpar25 hZ_pow24 (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)
        linarith [show 8 * (C_par ^ 2 * Z ^ 2) = 8 * C_par ^ 2 * Z ^ 2 by ring,
          show 8 * (C_par ^ 5 * Z ^ 4) = 8 * C_par ^ 5 * Z ^ 4 by ring])
    dsimp [c0]
    linarith
  have hinv_δ : 1 / δ ≤ c0 * Z ^ 5 := by
    have hBF2 : BF ≤ C_par ^ 4 * Z ^ 2 :=
      hBF_le_Z.trans (mul_le_mul hCpar14 hZ_pow12 hZ_pos.le (by positivity))
    have hR2BF : 1 + R ^ 2 + BF ≤ 66 * C_par ^ 4 * Z ^ 2 := by linarith
    have h1 : 1 / δ ≤ C_par * (1 + T) * (M : ℝ) * (1 + R ^ 2 + BF) / ε := by
      rw [one_div, inv_le_comm₀ hδ0 (by positivity)]
      rw [inv_div]
      exact hδ_ge
    have hprod : C_par * (1 + T) * (M : ℝ) * (1 + R ^ 2 + BF) / ε ≤ 66 * C_par ^ 5 * Z ^ 5 := by
      rw [div_eq_mul_inv]
      have hTM : (1 + T) * (M : ℝ) ≤ Z ^ 2 :=
        (mul_le_mul hT_le_Z hM_le_Z (by positivity) hZ_pos.le).trans_eq (by ring)
      have hTM_R : (1 + T) * (M : ℝ) * (1 + R ^ 2 + BF) ≤ 66 * C_par ^ 4 * Z ^ 4 :=
        (mul_le_mul hTM hR2BF (by positivity) (by positivity)).trans_eq (by ring)
      have h1e : ε⁻¹ ≤ Z := by simpa [one_div] using hε_le_Z
      have hmul := mul_le_mul hTM_R h1e (by positivity) (by positivity)
      have hmulC := mul_le_mul_of_nonneg_left hmul hCpar_pos.le
      have hrew : C_par * (1 + T) * (M : ℝ) * (1 + R ^ 2 + BF) * ε⁻¹ =
          C_par * ((1 + T) * (M : ℝ) * (1 + R ^ 2 + BF) * ε⁻¹) := by ring
      rw [hrew]
      exact hmulC.trans_eq (by ring)
    have h66 : 66 * C_par ^ 5 * Z ^ 5 ≤ c0 * Z ^ 5 := by
      dsimp [c0]; linarith [show 0 ≤ C_par ^ 5 * Z ^ 5 by positivity]
    exact h1.trans (hprod.trans h66)
  have hlog1 : Real.log (1 + b0 + m) ≤ Real.log c0 + 4 * L := by
    have h := Real.log_le_log (by linarith) h1bm
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, ← hL_eq] at h
    push_cast at h; exact h
  have hlog2 : Real.log (1 / δ) ≤ Real.log c0 + 5 * L := by
    have h := Real.log_le_log (by positivity) hinv_δ
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, ← hL_eq] at h
    push_cast at h; exact h
  have hL_nn : 0 ≤ L := by rw [hL_eq]; exact hlogZ_nn
  have hsum_log : 1 + Real.log (1 + b0 + m) + Real.log (1 / δ) ≤ B * (1 + L) := by
    have hB_exp : B * (1 + L) = 9 + 2 * Real.log c0 + 9 * L + 2 * Real.log c0 * L := by
      dsimp [B]; ring
    have hnn : 0 ≤ 2 * Real.log c0 * L := by positivity
    linarith
  have hpow : (1 + Real.log (1 + b0 + m) + Real.log (1 / δ)) ^ deg_poly ≤
      B ^ deg_poly * (1 + L) ^ deg_poly := by
    rw [← mul_pow]
    have hnn : 0 ≤ 1 + Real.log (1 + b0 + m) + Real.log (1 / δ) := by
      have h1 : 0 ≤ Real.log (1 + b0 + m) := Real.log_nonneg (by linarith)
      have h2 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
      linarith
    exact pow_le_pow_left₀ hnn hsum_log deg_poly
  calc
    G_evol ≤ C_poly * (M : ℝ) * (1 + T * (1 + R ^ 2)) *
        (1 + Real.log (1 + b0 + m) + Real.log (1 / δ)) ^ deg_poly := hG
    _ ≤ C_poly * (M : ℝ) * (1 + T * (1 + R ^ 2)) * (B ^ deg_poly * (1 + L) ^ deg_poly) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (C_poly * B ^ deg_poly) * (M : ℝ) * (1 + T * (1 + R ^ 2)) * (1 + L) ^ deg_poly := by ring

end FixedVolumeStaggeredFermions

section PhysicalLimitScaling

theorem physical_limit_gate_scaling (D p α β : ℕ)
    (C_gate C_V C_g c_ε t_phys E_phys : ℝ)
    (hC_gate : 0 < C_gate) (hC_V : 1 ≤ C_V) (hC_g : 1 ≤ C_g)
    (hc_ε : 0 < c_ε) (hc_ε1 : c_ε ≤ 1)
    (ht : 0 ≤ t_phys) (hE : 0 ≤ E_phys) :
    ∃ (K : ℝ) (q : ℕ), 0 < K ∧
      ∀ (a M g ε G_evol : ℝ),
        0 < a → a ≤ 1 →
        1 ≤ M → M ≤ C_V * a⁻¹ ^ D →
        0 < g → g ≤ 1 → g⁻¹ ≤ C_g * a⁻¹ ^ α →
        c_ε * a ^ β ≤ ε → ε ≤ 1 →
        let T : ℝ := t_phys / a
        let E : ℝ := a * E_phys
        let L : ℝ := Real.log (((2 + M) * (2 + T) * (2 + E) * (2 + g⁻¹)) / ε)
        G_evol ≤ C_gate * M * (1 + T * (1 + L ^ 2)) * (1 + L) ^ p →
        G_evol ≤ K * a⁻¹ ^ (D + 1) * (1 + Real.log (2 + a⁻¹)) ^ q := by
  let degTot : ℕ := D + 1 + α + β + 1
  let B0 : ℝ := 3 * C_V * (2 + t_phys) * (2 + E_phys) * (3 * C_g) / c_ε
  have hB0_ge1 : 1 ≤ B0 := by
    dsimp [B0]
    have hnum : 1 ≤ 3 * C_V * (2 + t_phys) * (2 + E_phys) * (3 * C_g) := by
      calc
        (1 : ℝ) ≤ 3 * C_V := by linarith
        _ ≤ 3 * C_V * (2 + t_phys) := le_mul_of_one_le_right (by linarith) (by linarith)
        _ ≤ 3 * C_V * (2 + t_phys) * (2 + E_phys) := le_mul_of_one_le_right (by positivity) (by linarith)
        _ ≤ 3 * C_V * (2 + t_phys) * (2 + E_phys) * (3 * C_g) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
    exact hnum.trans (le_div_self (by positivity) hc_ε hc_ε1)
  have hlogB_nn : 0 ≤ Real.log B0 := Real.log_nonneg hB0_ge1
  let cLog : ℝ := Real.log B0 + (degTot : ℝ) + 1
  have hcLog_ge1 : 1 ≤ cLog := by
    dsimp [cLog]; linarith [Nat.cast_nonneg (α := ℝ) degTot]
  have hcLog_pos : 0 < cLog := by linarith
  refine ⟨C_gate * C_V * (1 + t_phys) * (2 * cLog) ^ (p + 2), p + 2, by positivity, ?_⟩
  intro a M g ε G_evol ha0 ha1 hM1 hM_le hg0 hg1 hg_le hε_ge hε1 T E L hG
  have ha_inv_ge1 : 1 ≤ a⁻¹ := (one_le_inv₀ ha0).mpr ha1
  have h2M : 2 + M ≤ 3 * C_V * a⁻¹ ^ D := by
    have h1 : 1 ≤ C_V * a⁻¹ ^ D := one_le_mul_of_one_le_of_one_le hC_V (one_le_pow₀ ha_inv_ge1)
    linarith
  have h2T : 2 + T ≤ (2 + t_phys) * a⁻¹ := by
    dsimp [T]; rw [div_eq_mul_inv]
    have : 2 ≤ 2 * a⁻¹ := by linarith
    linarith
  have h2E : 2 + E ≤ 2 + E_phys := by
    dsimp [E]; linarith [mul_le_of_le_one_left hE ha1]
  have h2g : 2 + g⁻¹ ≤ 3 * C_g * a⁻¹ ^ α := by
    have h1 : 1 ≤ C_g * a⁻¹ ^ α := one_le_mul_of_one_le_of_one_le hC_g (one_le_pow₀ ha_inv_ge1)
    linarith
  have hε_inv : ε⁻¹ ≤ c_ε⁻¹ * a⁻¹ ^ β := by
    have hpos : 0 < c_ε * a ^ β := by positivity
    rw [inv_pow]
    have h1 : ε⁻¹ ≤ (c_ε * a ^ β)⁻¹ := inv_anti₀ hpos hε_ge
    rwa [mul_inv] at h1
  have hZ_ub : ((2 + M) * (2 + T) * (2 + E) * (2 + g⁻¹)) / ε ≤ B0 * (2 + a⁻¹) ^ degTot := by
    rw [div_eq_mul_inv]
    have h1 : (2 + M) * (2 + T) ≤ (3 * C_V * (2 + t_phys)) * a⁻¹ ^ (D + 1) := by
      have hm := mul_le_mul h2M h2T (by positivity) (by positivity)
      exact hm.trans_eq (by rw [pow_succ]; ring)
    have h2 : (2 + E) * (2 + g⁻¹) ≤ ((2 + E_phys) * (3 * C_g)) * a⁻¹ ^ α := by
      have hm := mul_le_mul h2E h2g (by positivity) (by positivity)
      exact hm.trans_eq (by ring)
    have h3 : (2 + M) * (2 + T) * (2 + E) * (2 + g⁻¹) ≤
        (3 * C_V * (2 + t_phys) * (2 + E_phys) * (3 * C_g)) * a⁻¹ ^ (D + 1 + α) := by
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hrew : (2 + M) * (2 + T) * (2 + E) * (2 + g⁻¹) = ((2 + M) * (2 + T)) * ((2 + E) * (2 + g⁻¹)) := by ring
      rw [hrew]
      exact hm.trans_eq (by rw [pow_add]; ring)
    have h4 : (2 + M) * (2 + T) * (2 + E) * (2 + g⁻¹) * ε⁻¹ ≤ B0 * a⁻¹ ^ (D + 1 + α + β) := by
      have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε_ge
      have hm := mul_le_mul h3 hε_inv (by positivity) (by positivity)
      dsimp [B0]
      exact hm.trans_eq (by rw [div_eq_mul_inv, pow_add]; ring)
    have h5 : a⁻¹ ^ (D + 1 + α + β) ≤ (2 + a⁻¹) ^ degTot := by
      have hstep1 : a⁻¹ ^ (D + 1 + α + β) ≤ a⁻¹ ^ degTot :=
        pow_le_pow_right₀ ha_inv_ge1 (by dsimp [degTot]; omega)
      have hstep2 : a⁻¹ ^ degTot ≤ (2 + a⁻¹) ^ degTot :=
        pow_le_pow_left₀ (by positivity) (by linarith) degTot
      exact hstep1.trans hstep2
    exact h4.trans (mul_le_mul_of_nonneg_left h5 (by linarith))
  have hlog2a_ge1 : 1 ≤ Real.log (2 + a⁻¹) := by
    have h3 : Real.exp 1 ≤ 2 + a⁻¹ := by
      have := Real.exp_one_lt_d9
      linarith
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 + a⁻¹) := Real.log_le_log (Real.exp_pos 1) h3
  have hL_le : L ≤ cLog * Real.log (2 + a⁻¹) := by
    have hpos : 0 < ((2 + M) * (2 + T) * (2 + E) * (2 + g⁻¹)) / ε := by
      have : 0 < ε := lt_of_lt_of_le (by positivity) hε_ge
      have : 0 ≤ T := by dsimp [T]; positivity
      have : 0 ≤ E := by dsimp [E]; positivity
      positivity
    have h1 := Real.log_le_log hpos hZ_ub
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
    have h2 : Real.log B0 + (degTot : ℝ) * Real.log (2 + a⁻¹) ≤
        (Real.log B0 + (degTot : ℝ)) * Real.log (2 + a⁻¹) := by
      have : Real.log B0 ≤ Real.log B0 * Real.log (2 + a⁻¹) := le_mul_of_one_le_right hlogB_nn hlog2a_ge1
      linarith
    have h3 : (Real.log B0 + (degTot : ℝ)) * Real.log (2 + a⁻¹) ≤ cLog * Real.log (2 + a⁻¹) :=
      mul_le_mul_of_nonneg_right (by dsimp [cLog]; linarith) (by linarith)
    exact h1.trans (h2.trans h3)
  have hL_nn : 0 ≤ L := by
    apply Real.log_nonneg
    have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_ge
    rw [one_le_div hε_pos]
    have hT0 : 0 ≤ T := by dsimp [T]; positivity
    have hE0 : 0 ≤ E := by dsimp [E]; positivity
    have hg_inv_nn : 0 ≤ g⁻¹ := inv_nonneg.mpr hg0.le
    have hprod1 : (1 : ℝ) ≤ (2 + M) * (2 + T) * (2 + E) * (2 + g⁻¹) := by
      calc
        (1 : ℝ) ≤ 2 + M := by linarith
        _ ≤ (2 + M) * (2 + T) := le_mul_of_one_le_right (by linarith) (by linarith)
        _ ≤ (2 + M) * (2 + T) * (2 + E) := le_mul_of_one_le_right (by positivity) (by linarith)
        _ ≤ (2 + M) * (2 + T) * (2 + E) * (2 + g⁻¹) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  have h1L : 1 + L ≤ 2 * cLog * (1 + Real.log (2 + a⁻¹)) := by
    have h1 : 1 ≤ cLog := hcLog_ge1
    have h2 : cLog * Real.log (2 + a⁻¹) ≤ 2 * cLog * Real.log (2 + a⁻¹) := by
      have : 0 ≤ cLog * Real.log (2 + a⁻¹) := by positivity
      linarith
    linarith [show 2 * cLog * (1 + Real.log (2 + a⁻¹)) = 2 * cLog + 2 * cLog * Real.log (2 + a⁻¹) by ring]
  have h1TL : 1 + T * (1 + L ^ 2) ≤ (1 + t_phys) * a⁻¹ * (1 + L) ^ 2 := by
    have hsq : 1 + L ^ 2 ≤ (1 + L) ^ 2 := by
      linarith [show (1 + L) ^ 2 = 1 + 2 * L + L ^ 2 by ring]
    have h1 : 1 ≤ a⁻¹ * (1 + L) ^ 2 := one_le_mul_of_one_le_of_one_le ha_inv_ge1 (one_le_pow₀ (by linarith))
    have hT_eq : T = t_phys * a⁻¹ := by dsimp [T]; rw [div_eq_mul_inv]
    rw [hT_eq]
    have h2 : t_phys * a⁻¹ * (1 + L ^ 2) ≤ t_phys * a⁻¹ * (1 + L) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith [show (1 + t_phys) * a⁻¹ * (1 + L) ^ 2 = a⁻¹ * (1 + L) ^ 2 + t_phys * a⁻¹ * (1 + L) ^ 2 by ring]
  have hMT : M * (1 + T * (1 + L ^ 2)) ≤ C_V * (1 + t_phys) * a⁻¹ ^ (D + 1) * (1 + L) ^ 2 := by
    have h1 := mul_le_mul hM_le h1TL (by positivity) (by positivity)
    exact h1.trans_eq (by rw [pow_succ]; ring)
  have hpow : (1 + L) ^ (p + 2) ≤ (2 * cLog) ^ (p + 2) * (1 + Real.log (2 + a⁻¹)) ^ (p + 2) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h1L (p + 2)
  calc
    G_evol ≤ C_gate * M * (1 + T * (1 + L ^ 2)) * (1 + L) ^ p := hG
    _ = C_gate * (M * (1 + T * (1 + L ^ 2))) * (1 + L) ^ p := by ring
    _ ≤ C_gate * (C_V * (1 + t_phys) * a⁻¹ ^ (D + 1) * (1 + L) ^ 2) * (1 + L) ^ p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMT hC_gate.le) (by positivity)
    _ = C_gate * C_V * (1 + t_phys) * a⁻¹ ^ (D + 1) * (1 + L) ^ (p + 2) := by
      rw [pow_add]; ring
    _ ≤ C_gate * C_V * (1 + t_phys) * a⁻¹ ^ (D + 1) *
        ((2 * cLog) ^ (p + 2) * (1 + Real.log (2 + a⁻¹)) ^ (p + 2)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (C_gate * C_V * (1 + t_phys) * (2 * cLog) ^ (p + 2)) *
        a⁻¹ ^ (D + 1) * (1 + Real.log (2 + a⁻¹)) ^ (p + 2) := by ring

theorem physical_limit_readout_convergence
    (y y_sim : ℝ → ℝ) (y_lim C_O : ℝ) (γ : ℕ)
    (hconv : Tendsto y (nhdsWithin 0 (Ioi 0)) (nhds y_lim))
    (_hC : 0 ≤ C_O)
    (herr : ∀ a : ℝ, 0 < a → a ≤ 1 → |y_sim a - y a| ≤ (C_O * a⁻¹ ^ γ) * a ^ (γ + 1)) :
    Tendsto y_sim (nhdsWithin 0 (Ioi 0)) (nhds y_lim) := by
  have hdiff : Tendsto (fun a => y_sim a - y a) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine squeeze_zero_norm' (a := fun a => C_O * a) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with a ha0 ha1
      rw [Real.norm_eq_abs]
      have h1 := herr a ha0 ha1.2.le
      have hcancel : (C_O * a⁻¹ ^ γ) * a ^ (γ + 1) = C_O * a := by
        rw [pow_succ, ← mul_assoc, mul_assoc C_O, ← mul_pow, inv_mul_cancel₀ ha0.ne', one_pow, mul_one]
      rwa [hcancel] at h1
    · have hc : ContinuousAt (fun a : ℝ => C_O * a) 0 := continuousAt_const.mul continuousAt_id
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsum := hdiff.add hconv
  simpa using hsum

end PhysicalLimitScaling

end Digitization.StaggeredFermions
