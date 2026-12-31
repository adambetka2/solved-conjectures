module

public import ClampedPlate.VibratingPlate

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff BigOperators Real

namespace ClampedPlate

lemma cuboid3d_odd_algebra {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hprod : x * y * z = 1) :
    (80 / 3 : ℝ) + (5 / 6 : ℝ) * ((x ^ 2 + y ^ 2 + z ^ 2) / 3 - 1) ≤
      16 * x ^ 2 + 5 * y ^ 2 + 5 * z ^ 2 + 2 * x⁻¹ + 8 * y⁻¹ + 8 * z⁻¹ := by
  let t : ℝ := Real.sqrt x
  have ht : 0 < t := Real.sqrt_pos.mpr hx
  have ht2 : t ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hyz : y * z = x⁻¹ := by
    field_simp [ne_of_gt hx]; linarith
  have hy2z2 : 2 * x⁻¹ ≤ y ^ 2 + z ^ 2 := by
    nlinarith [sq_nonneg (y - z), hyz]
  have hyz_inv : 2 * t ≤ y⁻¹ + z⁻¹ := by
    have hsum_sq : 4 * x⁻¹ ≤ (y + z) ^ 2 := by nlinarith [sq_nonneg (y - z), hyz]
    have hsum_lb : 2 * t⁻¹ ≤ y + z := by
      have h1 : (2 * t⁻¹) ^ 2 = 4 * x⁻¹ := by
        rw [← ht2]; field_simp [ne_of_gt ht]; ring
      nlinarith [h1, hsum_sq, inv_pos.mpr ht]
    have hinv_eq : y⁻¹ + z⁻¹ = x * (y + z) := by
      have hy_ne : y ≠ 0 := ne_of_gt hy
      have hz_ne : z ≠ 0 := ne_of_gt hz
      have h1 : y⁻¹ + z⁻¹ = (y + z) / (y * z) := by field_simp [hy_ne, hz_ne]; ring
      rw [h1, hyz, div_inv_eq_mul, mul_comm]
    rw [hinv_eq, ← ht2]
    have hmul := mul_le_mul_of_nonneg_left hsum_lb (sq_nonneg t)
    have hsimp : t ^ 2 * (2 * t⁻¹) = 2 * t := by field_simp [ne_of_gt ht]
    linarith
  have hpoly : 0 ≤ 283 * t ^ 6 + 288 * t ^ 3 - 465 * t ^ 2 + 206 := by
    have hid : 283 * t ^ 6 + 288 * t ^ 3 - 465 * t ^ 2 + 206 =
        (t ^ 2 - 3 / 5) ^ 2 * (283 * t ^ 2 + 1698 / 5) + (141 / 25) * t ^ 2 + 3468 / 125 +
        (t - 1 / 2) ^ 2 * (288 * t + 123) + 51 * t + 101 / 4 := by ring
    rw [hid]
    have h1 : 0 ≤ (t ^ 2 - 3 / 5) ^ 2 * (283 * t ^ 2 + 1698 / 5) := by positivity
    have h2 : 0 ≤ (t - 1 / 2) ^ 2 * (288 * t + 123) := by positivity
    linarith [sq_nonneg t, ht]
  have hdiv : 0 ≤ (283 * t ^ 6 + 288 * t ^ 3 - 465 * t ^ 2 + 206) / (18 * t ^ 2) :=
    div_nonneg hpoly (by positivity)
  have hdiv_eq : (283 * t ^ 6 + 288 * t ^ 3 - 465 * t ^ 2 + 206) / (18 * t ^ 2) =
      (283 / 18 : ℝ) * x ^ 2 + (103 / 9 : ℝ) * x⁻¹ + 16 * t - 155 / 6 := by
    rw [← ht2]
    field_simp [ne_of_gt ht]
    ring
  linarith [hy2z2, hyz_inv, hdiv, hdiv_eq]

lemma cuboid3d_sector_odd {x₁ x₂ x₃ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃)
    (hprod : x₁ * x₂ * x₃ = 1)
    {u : (Fin 3 → ℝ) → ℝ} (hu : IsTestFun (unitCube 3) u)
    (j : Fin 3) (hodd : ∀ x, reflectFun j u x = -(u x)) :
    (clampedPlate3D 1 1 1 + (5 / 6 : ℝ) * Real.pi ^ 4 * ((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / 3 - 1)) *
      ∫ x, (u x) ^ 2 ≤
      x₁ ^ 2 * (∫ x, (secondPartial 0 0 u x) ^ 2) +
      x₂ ^ 2 * (∫ x, (secondPartial 1 1 u x) ^ 2) +
      x₃ ^ 2 * (∫ x, (secondPartial 2 2 u x) ^ 2) +
      2 * x₁⁻¹ * (∫ x, (secondPartial 1 2 u x) ^ 2) +
      2 * x₂⁻¹ * (∫ x, (secondPartial 0 2 u x) ^ 2) +
      2 * x₃⁻¹ * (∫ x, (secondPartial 0 1 u x) ^ 2) := by
  have hL₀ : clampedPlate3D 1 1 1 ≤ (80 / 3 : ℝ) * Real.pi ^ 4 := clampedPlate3D_unit_le
  have hpi2 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  have hnu : 0 ≤ ∫ x, (u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hodd_mix : ∀ (p q : Fin 3), (∀ x, reflectFun p u x = -(u x)) →
      4 * Real.pi ^ 4 * ∫ x, (u x) ^ 2 ≤ ∫ x, (secondPartial p q u x) ^ 2 := by
    intro p q hp
    have h1 := odd_mixed_grad hu p q hp
    have h2 := poincare_dirichlet hu q
    nlinarith [h1, h2, show 4 * Real.pi ^ 4 = 4 * Real.pi ^ 2 * Real.pi ^ 2 by ring]
  have hcomm : ∀ p q : Fin 3,
      ∫ x, (secondPartial p q u x) ^ 2 = ∫ x, (secondPartial q p u x) ^ 2 := fun p q => by
    congr 1; ext x; rw [secondPartial_comm hu.contDiff p q x]
  match j with
  | 0 =>
      have halg := cuboid3d_odd_algebra hx₁ hx₂ hx₃ hprod
      have h00 := odd_beam_1d hu 0 hodd
      have h11 := beam_1d hu 1
      have h22 := beam_1d hu 2
      have h12 := poincare_mixed_u hu (1 : Fin 3) (2 : Fin 3)
      have h02 := hodd_mix 0 2 hodd
      have h01 := hodd_mix 0 1 hodd
      have hcoeff : clampedPlate3D 1 1 1 + (5 / 6 : ℝ) * Real.pi ^ 4 * ((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / 3 - 1) ≤
          (16 * x₁ ^ 2 + 5 * x₂ ^ 2 + 5 * x₃ ^ 2 + 2 * x₁⁻¹ + 8 * x₂⁻¹ + 8 * x₃⁻¹) * Real.pi ^ 4 := by
        nlinarith
      have h0 := mul_le_mul_of_nonneg_right hcoeff hnu
      have r00 := mul_le_mul_of_nonneg_left h00 (sq_nonneg x₁)
      have r11 := mul_le_mul_of_nonneg_left h11 (sq_nonneg x₂)
      have r22 := mul_le_mul_of_nonneg_left h22 (sq_nonneg x₃)
      have r12 := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 2 * x₁⁻¹)
      have r02 := mul_le_mul_of_nonneg_left h02 (by positivity : 0 ≤ 2 * x₂⁻¹)
      have r01 := mul_le_mul_of_nonneg_left h01 (by positivity : 0 ≤ 2 * x₃⁻¹)
      linarith
  | 1 =>
      have halg := cuboid3d_odd_algebra hx₂ hx₁ hx₃ (by linarith)
      have h00 := beam_1d hu 0
      have h11 := odd_beam_1d hu 1 hodd
      have h22 := beam_1d hu 2
      have h12 := hodd_mix 1 2 hodd
      have h02 := poincare_mixed_u hu (0 : Fin 3) (2 : Fin 3)
      have h01 : 4 * Real.pi ^ 4 * ∫ x, (u x) ^ 2 ≤ ∫ x, (secondPartial 0 1 u x) ^ 2 := by
        rw [hcomm 0 1]; exact hodd_mix 1 0 hodd
      have hcoeff : clampedPlate3D 1 1 1 + (5 / 6 : ℝ) * Real.pi ^ 4 * ((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / 3 - 1) ≤
          (5 * x₁ ^ 2 + 16 * x₂ ^ 2 + 5 * x₃ ^ 2 + 8 * x₁⁻¹ + 2 * x₂⁻¹ + 8 * x₃⁻¹) * Real.pi ^ 4 := by
        nlinarith
      have h0 := mul_le_mul_of_nonneg_right hcoeff hnu
      have r00 := mul_le_mul_of_nonneg_left h00 (sq_nonneg x₁)
      have r11 := mul_le_mul_of_nonneg_left h11 (sq_nonneg x₂)
      have r22 := mul_le_mul_of_nonneg_left h22 (sq_nonneg x₃)
      have r12 := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 2 * x₁⁻¹)
      have r02 := mul_le_mul_of_nonneg_left h02 (by positivity : 0 ≤ 2 * x₂⁻¹)
      have r01 := mul_le_mul_of_nonneg_left h01 (by positivity : 0 ≤ 2 * x₃⁻¹)
      linarith
  | 2 =>
      have halg := cuboid3d_odd_algebra hx₃ hx₁ hx₂ (by linarith)
      have h00 := beam_1d hu 0
      have h11 := beam_1d hu 1
      have h22 := odd_beam_1d hu 2 hodd
      have h12 : 4 * Real.pi ^ 4 * ∫ x, (u x) ^ 2 ≤ ∫ x, (secondPartial 1 2 u x) ^ 2 := by
        rw [hcomm 1 2]; exact hodd_mix 2 1 hodd
      have h02 : 4 * Real.pi ^ 4 * ∫ x, (u x) ^ 2 ≤ ∫ x, (secondPartial 0 2 u x) ^ 2 := by
        rw [hcomm 0 2]; exact hodd_mix 2 0 hodd
      have h01 := poincare_mixed_u hu (0 : Fin 3) (1 : Fin 3)
      have hcoeff : clampedPlate3D 1 1 1 + (5 / 6 : ℝ) * Real.pi ^ 4 * ((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / 3 - 1) ≤
          (5 * x₁ ^ 2 + 5 * x₂ ^ 2 + 16 * x₃ ^ 2 + 8 * x₁⁻¹ + 8 * x₂⁻¹ + 2 * x₃⁻¹) * Real.pi ^ 4 := by
        nlinarith
      have h0 := mul_le_mul_of_nonneg_right hcoeff hnu
      have r00 := mul_le_mul_of_nonneg_left h00 (sq_nonneg x₁)
      have r11 := mul_le_mul_of_nonneg_left h11 (sq_nonneg x₂)
      have r22 := mul_le_mul_of_nonneg_left h22 (sq_nonneg x₃)
      have r12 := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 2 * x₁⁻¹)
      have r02 := mul_le_mul_of_nonneg_left h02 (by positivity : 0 ≤ 2 * x₂⁻¹)
      have r01 := mul_le_mul_of_nonneg_left h01 (by positivity : 0 ≤ 2 * x₃⁻¹)
      linarith

def pair3 (i : Fin 3) : Fin 3 × Fin 3 :=
  match i with
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

lemma cuboid3d_sector_even {x₁ x₂ x₃ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃)
    (hprod : x₁ * x₂ * x₃ = 1)
    {u : (Fin 3 → ℝ) → ℝ} (hu : IsTestFun (unitCube 3) u)
    (heven : ∀ j : Fin 3, ∀ x, reflectFun j u x = u x) :
    (clampedPlate3D 1 1 1 + (5 / 6 : ℝ) * Real.pi ^ 4 * ((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / 3 - 1)) *
      ∫ x, (u x) ^ 2 ≤
      x₁ ^ 2 * (∫ x, (secondPartial 0 0 u x) ^ 2) +
      x₂ ^ 2 * (∫ x, (secondPartial 1 1 u x) ^ 2) +
      x₃ ^ 2 * (∫ x, (secondPartial 2 2 u x) ^ 2) +
      2 * x₁⁻¹ * (∫ x, (secondPartial 1 2 u x) ^ 2) +
      2 * x₂⁻¹ * (∫ x, (secondPartial 0 2 u x) ^ 2) +
      2 * x₃⁻¹ * (∫ x, (secondPartial 0 1 u x) ^ 2) := by
  let v := symPart u
  let w := antiPart u
  have hv : IsTestFun (unitCube 3) v := hu.symPart
  have hw : IsTestFun (unitCube 3) w := hu.antiPart
  have hvsym : ∀ σ : Equiv.Perm (Fin 3), ∀ x, permFun σ v x = v x := fun σ x => permFun_symPart σ u x
  have hwanti : ∀ x, ∑ σ : Equiv.Perm (Fin 3), permFun σ w x = 0 := sum_permFun_antiPart u
  have hweven : ∀ j : Fin 3, ∀ x, reflectFun j w x = w x :=
    fun j x => antiPart_preserves_even heven j x
  have hvw_orth : ∫ x, v x * w x = 0 :=
    integral_mul_eq_zero_of_sym_anti (fun τ => hv.integrable_mul (hw.perm τ)) hvsym hwanti
  let nv := ∫ x, (v x) ^ 2
  let nw := ∫ x, (w x) ^ 2
  let pv : Fin 3 → ℝ := fun i => (∫ x, (secondPartial i i v x) ^ 2) - 5 * Real.pi ^ 4 * nv
  let pw : Fin 3 → ℝ := fun i => (∫ x, (secondPartial i i w x) ^ 2) - 5 * Real.pi ^ 4 * nw
  let pvw : Fin 3 → ℝ := fun i => ∫ x, secondPartial i i v x * secondPartial i i w x
  let mv : Fin 3 → ℝ := fun i =>
    2 * (∫ x, (secondPartial (pair3 i).1 (pair3 i).2 v x) ^ 2) - 2 * Real.pi ^ 4 * nv
  let mw : Fin 3 → ℝ := fun i =>
    2 * (∫ x, (secondPartial (pair3 i).1 (pair3 i).2 w x) ^ 2) - 2 * Real.pi ^ 4 * nw
  let mvw : Fin 3 → ℝ := fun i =>
    2 * (∫ x, secondPartial (pair3 i).1 (pair3 i).2 v x *
      secondPartial (pair3 i).1 (pair3 i).2 w x)
  have hnv : 0 ≤ nv := integral_nonneg fun _ => sq_nonneg _
  have hnw : 0 ≤ nw := integral_nonneg fun _ => sq_nonneg _
  have hpv_nn : ∀ i, 0 ≤ pv i := fun i => by simp only [pv, nv]; linarith [beam_1d hv i]
  have hpw_nn : ∀ i, 0 ≤ pw i := fun i => by simp only [pw, nw]; linarith [beam_1d hw i]
  have hmv_nn : ∀ i, 0 ≤ mv i := fun i => by
    simp only [mv, nv]; linarith [poincare_mixed_u hv (pair3 i).1 (pair3 i).2]
  have hmw_nn : ∀ i, 0 ≤ mw i := fun i => by
    simp only [mw, nw]; linarith [poincare_mixed_u hw (pair3 i).1 (pair3 i).2]
  have hf_sq : ∀ t : ℝ, ∫ x, (v x + t * w x) ^ 2 = nv + t ^ 2 * nw := fun t => by
    have h := integral_sq_add_mul hv hw t
    rw [hvw_orth] at h
    simp only [nv, nw] at h ⊢
    linarith
  have hf_sp_sq : ∀ (p q : Fin 3) (t : ℝ),
      ∫ x, (secondPartial p q (fun y => v y + t * w y) x) ^ 2 =
        (∫ x, (secondPartial p q v x) ^ 2) +
          2 * t * (∫ x, secondPartial p q v x * secondPartial p q w x) +
          t ^ 2 * (∫ x, (secondPartial p q w x) ^ 2) := fun p q t => by
    have hsp : ∀ x, secondPartial p q (fun y => v y + t * w y) x =
        secondPartial p q v x + t * secondPartial p q w x := fun x => by
      rw [secondPartial_add p q hv.contDiff (hw.smul t).contDiff x,
        secondPartial_smul p q t hw.contDiff x]
    simp_rw [hsp]
    exact integral_sq_add_mul (hv.secondPartial p q) (hw.secondPartial p q) t
  have hpcs : ∀ i, pvw i ^ 2 ≤ pv i * pw i := fun i => by
    refine sq_le_mul_of_quad_nonneg (hpw_nn i) fun t => ?_
    have hbm := beam_1d (hv.add (hw.smul t)) i
    have h1 := hf_sq t
    have h2 := hf_sp_sq i i t
    rw [h1, h2] at hbm
    simp only [pv, pw, pvw]
    linarith [show 5 * Real.pi ^ 4 * (nv + t ^ 2 * nw) =
      5 * Real.pi ^ 4 * nv + t ^ 2 * (5 * Real.pi ^ 4 * nw) by ring,
      show t ^ 2 * ((∫ x, (secondPartial i i w x) ^ 2) - 5 * Real.pi ^ 4 * nw) =
        t ^ 2 * (∫ x, (secondPartial i i w x) ^ 2) - t ^ 2 * (5 * Real.pi ^ 4 * nw) by ring]
  have hmcs : ∀ i, mvw i ^ 2 ≤ mv i * mw i := fun i => by
    refine sq_le_mul_of_quad_nonneg (hmw_nn i) fun t => ?_
    have hpm := poincare_mixed_u (hv.add (hw.smul t)) (pair3 i).1 (pair3 i).2
    have h1 := hf_sq t
    have h2 := hf_sp_sq (pair3 i).1 (pair3 i).2 t
    rw [h1, h2] at hpm
    simp only [mv, mw, mvw]
    linarith [show 2 * (Real.pi ^ 4 * (nv + t ^ 2 * nw)) =
      2 * Real.pi ^ 4 * nv + t ^ 2 * (2 * Real.pi ^ 4 * nw) by ring,
      show t ^ 2 * (2 * (∫ x, (secondPartial (pair3 i).1 (pair3 i).2 w x) ^ 2) - 2 * Real.pi ^ 4 * nw) =
        2 * (t ^ 2 * (∫ x, (secondPartial (pair3 i).1 (pair3 i).2 w x) ^ 2)) - t ^ 2 * (2 * Real.pi ^ 4 * nw) by ring,
      show 2 * t * (2 * (∫ x, secondPartial (pair3 i).1 (pair3 i).2 v x * secondPartial (pair3 i).1 (pair3 i).2 w x)) =
        2 * (2 * t * (∫ x, secondPartial (pair3 i).1 (pair3 i).2 v x * secondPartial (pair3 i).1 (pair3 i).2 w x)) by ring]
  have hpeq : ∀ i : Fin 3, pv i = (∑ j : Fin 3, pv j) / 3 := fun i => by
    have h01 : pv 0 = pv 1 := by
      simp only [pv]; rw [integral_secondPartial_diag_sq_sym_eq hv hvsym 0 1]
    have h02 : pv 0 = pv 2 := by
      simp only [pv]; rw [integral_secondPartial_diag_sq_sym_eq hv hvsym 0 2]
    rw [Fin.sum_univ_three]
    match i with | 0 => linarith | 1 => linarith | 2 => linarith
  have hmeq : ∀ i : Fin 3, mv i = (∑ j : Fin 3, mv j) / 3 := fun i => by
    have h01 : mv 0 = mv 1 := by
      simp only [mv, pair3]
      rw [integral_secondPartial_offdiag_sq_sym_eq hv hvsym (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)]
    have h02 : mv 0 = mv 2 := by
      simp only [mv, pair3]
      rw [integral_secondPartial_offdiag_sq_sym_eq hv hvsym (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)]
    rw [Fin.sum_univ_three]
    match i with | 0 => linarith | 1 => linarith | 2 => linarith
  have hporth : ∑ i : Fin 3, pvw i = 0 :=
    integral_sum_secondPartial_diag_mul_sym_anti hv hw hvsym hwanti
  have hmorth : ∑ i : Fin 3, mvw i = 0 := by
    have hall := integral_sum_secondPartial_all_mul_sym_anti hv hw hvsym hwanti
    have hdiag := integral_sum_secondPartial_diag_mul_sym_anti hv hw hvsym hwanti
    simp only [Fin.sum_univ_three] at hall hdiag ⊢
    have hc : ∀ p q : Fin 3,
        ∫ x, secondPartial p q v x * secondPartial p q w x =
        ∫ x, secondPartial q p v x * secondPartial q p w x := fun p q => by
      congr 1; ext x; rw [secondPartial_comm hv.contDiff p q x, secondPartial_comm hw.contDiff p q x]
    rw [hc 2 1, hc 2 0, hc 1 0] at hall
    simp only [mvw, pair3]
    linarith
  have hQ₀v : clampedPlate3D 1 1 1 * nv ≤
      (∑ i : Fin 3, pv i) + (∑ i : Fin 3, mv i) + 21 * Real.pi ^ 4 * nv := by
    have hlap : ∫ x, (laplacian v x) ^ 2 =
        (∑ i : Fin 3, pv i) + (∑ i : Fin 3, mv i) + 21 * Real.pi ^ 4 * nv := by
      rw [integral_laplacian_sq hv]
      simp only [Fin.sum_univ_three, pv, mv, pair3, nv]
      have hc : ∀ p q : Fin 3,
          ∫ x, (secondPartial p q v x) ^ 2 = ∫ x, (secondPartial q p v x) ^ 2 := fun p q => by
        congr 1; ext x; rw [secondPartial_comm hv.contDiff p q x]
      rw [hc 2 1, hc 2 0, hc 1 0]
      ring
    rw [← hlap]
    by_cases hnv0 : nv = 0
    · rw [hnv0, mul_zero]; exact integral_nonneg fun _ => sq_nonneg _
    · have hnv_pos : 0 < nv := lt_of_le_of_ne hnv (Ne.symm hnv0)
      have hle := clampedPlateEigenvalue_le_of_unitCube hv hnv_pos
      rw [← clampedPlate3D_unit_eq] at hle
      exact (le_div_iff₀ hnv_pos).mp hle
  have hgapw : 25 * Real.pi ^ 4 * nw ≤ ∑ i : Fin 3, pw i := by
    have hgap := anti3d_vibrating_gap hw hweven hwanti
    simp only [Fin.sum_univ_three, pw, nw] at hgap ⊢
    linarith
  have halg := cuboid3d_unit_vol_algebra x₁ x₂ x₃ (clampedPlate3D 1 1 1) nv nw pv pw pvw mv mw mvw
    hx₁ hx₂ hx₃ hprod clampedPlate3D_unit_le hnv hnw
    hpv_nn hpw_nn hpcs hpeq hporth hmv_nn hmw_nn hmcs hmeq hmorth hQ₀v hgapw
  have hu_eq : u = fun x => v x + 1 * w x := funext fun x => by
    have := symPart_add_antiPart u x; linarith
  have hnu_eq : ∫ x, (u x) ^ 2 = nv + nw := by
    rw [hu_eq, hf_sq 1]; ring
  have hsp_eq : ∀ p q : Fin 3, ∫ x, (secondPartial p q u x) ^ 2 =
      (∫ x, (secondPartial p q v x) ^ 2) +
        2 * (∫ x, secondPartial p q v x * secondPartial p q w x) +
        (∫ x, (secondPartial p q w x) ^ 2) := fun p q => by
    rw [hu_eq, hf_sp_sq p q 1]; ring
  have hrhs_eq :
      x₁ ^ 2 * (∫ x, (secondPartial 0 0 u x) ^ 2) +
      x₂ ^ 2 * (∫ x, (secondPartial 1 1 u x) ^ 2) +
      x₃ ^ 2 * (∫ x, (secondPartial 2 2 u x) ^ 2) +
      2 * x₁⁻¹ * (∫ x, (secondPartial 1 2 u x) ^ 2) +
      2 * x₂⁻¹ * (∫ x, (secondPartial 0 2 u x) ^ 2) +
      2 * x₃⁻¹ * (∫ x, (secondPartial 0 1 u x) ^ 2) =
      (∑ i : Fin 3, (![x₁ ^ 2, x₂ ^ 2, x₃ ^ 2] : Fin 3 → ℝ) i * (pv i + 2 * pvw i + pw i)) +
      (∑ i : Fin 3, (![x₁⁻¹, x₂⁻¹, x₃⁻¹] : Fin 3 → ℝ) i * (mv i + 2 * mvw i + mw i)) +
      (5 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) + 2 * (x₁⁻¹ + x₂⁻¹ + x₃⁻¹)) * Real.pi ^ 4 * (nv + nw) := by
    rw [hsp_eq 0 0, hsp_eq 1 1, hsp_eq 2 2, hsp_eq 1 2, hsp_eq 0 2, hsp_eq 0 1]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pv, pw, pvw, mv, mw, mvw, pair3, nv, nw]
    ring
  rw [hnu_eq, hrhs_eq]
  exact halg

lemma cuboid3d_unit_vol_stability {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a * b * c = 1) :
    clampedPlate3D 1 1 1 + (5 / 18 : ℝ) * Real.pi ^ 4 * ((a ^ 4)⁻¹ + (b ^ 4)⁻¹ + (c ^ 4)⁻¹ - 3) ≤
      clampedPlate3D a b c := by
  let x₁ : ℝ := (a ^ 2)⁻¹
  let x₂ : ℝ := (b ^ 2)⁻¹
  let x₃ : ℝ := (c ^ 2)⁻¹
  have hx₁ : 0 < x₁ := by positivity
  have hx₂ : 0 < x₂ := by positivity
  have hx₃ : 0 < x₃ := by positivity
  have hxprod : x₁ * x₂ * x₃ = 1 := by
    have h2 : a ^ 2 * b ^ 2 * c ^ 2 = 1 := by
      have : a ^ 2 * b ^ 2 * c ^ 2 = (a * b * c) ^ 2 := by ring
      rw [this, habc, one_pow]
    simp only [x₁, x₂, x₃]
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc]
    linarith
  have habc_vec : ∀ i : Fin 3, 0 < (![a, b, c] : Fin 3 → ℝ) i := by
    intro i; match i with | 0 => exact ha | 1 => exact hb | 2 => exact hc
  change clampedPlate3D 1 1 1 + (5 / 18 : ℝ) * Real.pi ^ 4 * ((a ^ 4)⁻¹ + (b ^ 4)⁻¹ + (c ^ 4)⁻¹ - 3) ≤
    clampedPlateEigenvalue ![a, b, c]
  refine le_csInf (clampedPlateEigenvalue_set_nonempty habc_vec) ?_
  rintro r ⟨u, hu, hpos, rfl⟩
  rw [hu.integral_sq_on_eq (measurableSet_openBox _)] at hpos
  rw [hu.integral_laplacian_sq_on_eq (measurableSet_openBox _),
    hu.integral_sq_on_eq (measurableSet_openBox _)]
  rw [le_div_iff₀ hpos]
  let U := rescaleTestFun ![a, b, c] u
  have hU : IsTestFun (unitCube 3) U := hu.rescale habc_vec
  have hdet : ∏ i : Fin 3, (![a, b, c] : Fin 3 → ℝ) i = 1 := by
    rw [Fin.prod_univ_three]; exact habc
  have hden_eq : ∫ x, (u x) ^ 2 = ∫ x, (U x) ^ 2 := by
    rw [integral_sq_unscaled habc_vec hu, hdet, one_mul]
  have hnum_eq : ∫ x, (laplacian u x) ^ 2 =
      x₁ ^ 2 * (∫ x, (secondPartial 0 0 U x) ^ 2) +
      x₂ ^ 2 * (∫ x, (secondPartial 1 1 U x) ^ 2) +
      x₃ ^ 2 * (∫ x, (secondPartial 2 2 U x) ^ 2) +
      2 * x₁⁻¹ * (∫ x, (secondPartial 1 2 U x) ^ 2) +
      2 * x₂⁻¹ * (∫ x, (secondPartial 0 2 U x) ^ 2) +
      2 * x₃⁻¹ * (∫ x, (secondPartial 0 1 U x) ^ 2) := by
    rw [integral_laplacian_sq_unscaled habc_vec hu, hdet, one_mul]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hcomm : ∀ p q : Fin 3,
        ∫ x, (secondPartial p q U x) ^ 2 = ∫ x, (secondPartial q p U x) ^ 2 := fun p q => by
      congr 1; ext x; rw [secondPartial_comm hU.contDiff p q x]
    rw [hcomm 2 1, hcomm 2 0, hcomm 1 0]
    have hx23 : (b ^ 2)⁻¹ * (c ^ 2)⁻¹ = x₁⁻¹ := by
      change x₂ * x₃ = x₁⁻¹; field_simp [ne_of_gt hx₁]; linarith
    have hx13 : (a ^ 2)⁻¹ * (c ^ 2)⁻¹ = x₂⁻¹ := by
      change x₁ * x₃ = x₂⁻¹; field_simp [ne_of_gt hx₂]; linarith
    have hx12 : (a ^ 2)⁻¹ * (b ^ 2)⁻¹ = x₃⁻¹ := by
      change x₁ * x₂ = x₃⁻¹; field_simp [ne_of_gt hx₃]; linarith
    have hd1 : (a ^ 2)⁻¹ * (a ^ 2)⁻¹ = x₁ ^ 2 := by simp only [x₁]; ring
    have hd2 : (b ^ 2)⁻¹ * (b ^ 2)⁻¹ = x₂ ^ 2 := by simp only [x₂]; ring
    have hd3 : (c ^ 2)⁻¹ * (c ^ 2)⁻¹ = x₃ ^ 2 := by simp only [x₃]; ring
    change ((a ^ 2)⁻¹ * (a ^ 2)⁻¹ * (∫ x, (secondPartial 0 0 U x) ^ 2) +
        (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * (∫ x, (secondPartial 0 1 U x) ^ 2) +
        (a ^ 2)⁻¹ * (c ^ 2)⁻¹ * (∫ x, (secondPartial 0 2 U x) ^ 2)) +
      ((b ^ 2)⁻¹ * (a ^ 2)⁻¹ * (∫ x, (secondPartial 0 1 U x) ^ 2) +
        (b ^ 2)⁻¹ * (b ^ 2)⁻¹ * (∫ x, (secondPartial 1 1 U x) ^ 2) +
        (b ^ 2)⁻¹ * (c ^ 2)⁻¹ * (∫ x, (secondPartial 1 2 U x) ^ 2)) +
      ((c ^ 2)⁻¹ * (a ^ 2)⁻¹ * (∫ x, (secondPartial 0 2 U x) ^ 2) +
        (c ^ 2)⁻¹ * (b ^ 2)⁻¹ * (∫ x, (secondPartial 1 2 U x) ^ 2) +
        (c ^ 2)⁻¹ * (c ^ 2)⁻¹ * (∫ x, (secondPartial 2 2 U x) ^ 2)) = _
    rw [hd1, hd2, hd3, hx12, hx13, hx23, mul_comm (b ^ 2)⁻¹ (a ^ 2)⁻¹,
      mul_comm (c ^ 2)⁻¹ (a ^ 2)⁻¹, mul_comm (c ^ 2)⁻¹ (b ^ 2)⁻¹, hx12, hx13, hx23]
    ring
  have hcoeff_eq :
      clampedPlate3D 1 1 1 + (5 / 18 : ℝ) * Real.pi ^ 4 * ((a ^ 4)⁻¹ + (b ^ 4)⁻¹ + (c ^ 4)⁻¹ - 3) =
      clampedPlate3D 1 1 1 + (5 / 6 : ℝ) * Real.pi ^ 4 * ((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / 3 - 1) := by
    have h1 : x₁ ^ 2 = (a ^ 4)⁻¹ := by simp only [x₁]; rw [inv_pow, ← pow_mul]
    have h2 : x₂ ^ 2 = (b ^ 4)⁻¹ := by simp only [x₂]; rw [inv_pow, ← pow_mul]
    have h3 : x₃ ^ 2 = (c ^ 4)⁻¹ := by simp only [x₃]; rw [inv_pow, ← pow_mul]
    rw [h1, h2, h3]; ring
  rw [hden_eq, hnum_eq, hcoeff_eq]
  let Ue := evenPart 0 U
  let Uo := oddPart 0 U
  have hUe : IsTestFun (unitCube 3) Ue := hU.evenPart 0
  have hUo : IsTestFun (unitCube 3) Uo := hU.oddPart 0
  let Uee := evenPart 1 Ue
  let Ueo := oddPart 1 Ue
  have hUee : IsTestFun (unitCube 3) Uee := hUe.evenPart 1
  have hUeo : IsTestFun (unitCube 3) Ueo := hUe.oddPart 1
  let Ueee := evenPart 2 Uee
  let Ueeo := oddPart 2 Uee
  have hUeee : IsTestFun (unitCube 3) Ueee := hUee.evenPart 2
  have hUeeo : IsTestFun (unitCube 3) Ueeo := hUee.oddPart 2
  have hsq_split : ∫ x, (U x) ^ 2 =
      (∫ x, (Ueee x) ^ 2) + (∫ x, (Ueeo x) ^ 2) + (∫ x, (Ueo x) ^ 2) + (∫ x, (Uo x) ^ 2) := by
    rw [integral_sq_even_odd_split 0 hU, integral_sq_even_odd_split 1 hUe,
      integral_sq_even_odd_split 2 hUee]
  have hsp_split : ∀ i j : Fin 3, ∫ x, (secondPartial i j U x) ^ 2 =
      (∫ x, (secondPartial i j Ueee x) ^ 2) + (∫ x, (secondPartial i j Ueeo x) ^ 2) +
        (∫ x, (secondPartial i j Ueo x) ^ 2) + (∫ x, (secondPartial i j Uo x) ^ 2) := fun i j => by
    rw [integral_secondPartial_sq_even_odd_split 0 i j hU,
      integral_secondPartial_sq_even_odd_split 1 i j hUe,
      integral_secondPartial_sq_even_odd_split 2 i j hUee]
  have hUeee_even : ∀ j : Fin 3, ∀ x, reflectFun j Ueee x = Ueee x := fun j x => by
    match j with
    | 0 => exact reflectFun_evenPart_other (reflectFun_evenPart_other (reflectFun_evenPart 0 U)) x
    | 1 => exact reflectFun_evenPart_other (reflectFun_evenPart 1 Ue) x
    | 2 => exact reflectFun_evenPart 2 Uee x
  have hbd_eee := cuboid3d_sector_even hx₁ hx₂ hx₃ hxprod hUeee hUeee_even
  have hbd_eeo := cuboid3d_sector_odd hx₁ hx₂ hx₃ hxprod hUeeo 2 (reflectFun_oddPart 2 Uee)
  have hbd_eo := cuboid3d_sector_odd hx₁ hx₂ hx₃ hxprod hUeo 1 (reflectFun_oddPart 1 Ue)
  have hbd_o := cuboid3d_sector_odd hx₁ hx₂ hx₃ hxprod hUo 0 (reflectFun_oddPart 0 U)
  rw [hsq_split, hsp_split 0 0, hsp_split 1 1, hsp_split 2 2,
    hsp_split 1 2, hsp_split 0 2, hsp_split 0 1]
  linarith

theorem clampedPlate3D_isochoric_stability : ClampedPlate3DIsochoricStability := by
  intro a b c ha hb hc
  dsimp only
  let g : ℝ := (a * b * c) ^ ((1 : ℝ) / 3)
  have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc
  have hg : 0 < g := Real.rpow_pos_of_pos habc_pos _
  have hg3 : g ^ 3 = a * b * c := by
    simp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt habc_pos)]
    norm_num
  let a' : ℝ := a / g
  let b' : ℝ := b / g
  let c' : ℝ := c / g
  have ha' : 0 < a' := div_pos ha hg
  have hb' : 0 < b' := div_pos hb hg
  have hc' : 0 < c' := div_pos hc hg
  have habc' : a' * b' * c' = 1 := by
    simp only [a', b', c']
    field_simp [ne_of_gt hg]
    linarith [hg3]
  have hscale_abc : clampedPlate3D a b c = (g ^ 4)⁻¹ * clampedPlate3D a' b' c' := by
    have hvec : (![a, b, c] : Fin 3 → ℝ) = fun i => g * (![a', b', c'] : Fin 3 → ℝ) i := by
      ext i; match i with
      | 0 => simp [a', mul_div_cancel₀ a (ne_of_gt hg)]
      | 1 => simp [b', mul_div_cancel₀ b (ne_of_gt hg)]
      | 2 => simp [c', mul_div_cancel₀ c (ne_of_gt hg)]
    unfold clampedPlate3D
    rw [hvec, clampedPlateEigenvalue_scale
      (fun i => by match i with | 0 => exact ha' | 1 => exact hb' | 2 => exact hc') hg]
  have hscale_ggg : clampedPlate3D g g g = (g ^ 4)⁻¹ * clampedPlate3D 1 1 1 := by
    have hvec : (![g, g, g] : Fin 3 → ℝ) = fun i => g * (![1, 1, 1] : Fin 3 → ℝ) i := by
      ext i; match i with | 0 => simp | 1 => simp | 2 => simp
    unfold clampedPlate3D
    rw [hvec, clampedPlateEigenvalue_scale
      (fun i => by match i with | 0 => exact zero_lt_one | 1 => exact zero_lt_one | 2 => exact zero_lt_one) hg]
  have hgap_eq : (a ^ 4)⁻¹ + (b ^ 4)⁻¹ + (c ^ 4)⁻¹ - 3 * (g ^ 4)⁻¹ =
      (g ^ 4)⁻¹ * ((a' ^ 4)⁻¹ + (b' ^ 4)⁻¹ + (c' ^ 4)⁻¹ - 3) := by
    simp only [a', b', c']
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc, ne_of_gt hg]
  rw [hscale_abc, hscale_ggg, hgap_eq]
  have hunit := cuboid3d_unit_vol_stability ha' hb' hc' habc'
  have hmul := mul_le_mul_of_nonneg_left hunit (inv_nonneg.mpr (pow_nonneg (le_of_lt hg) 4))
  linarith

lemma rpow_one_third_cube {x : ℝ} (hx : 0 < x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx)]
  norm_num

theorem clampedPlate3D_isochoric : ClampedPlate3DIsochoric := by
  intro a b c ha hb hc
  dsimp only
  let g : ℝ := (a * b * c) ^ ((1 : ℝ) / 3)
  have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc
  have hg : 0 < g := Real.rpow_pos_of_pos habc_pos _
  have hg3 : g ^ 3 = a * b * c := rpow_one_third_cube habc_pos
  have hstab := clampedPlate3D_isochoric_stability a b c ha hb hc
  dsimp only at hstab
  let u : ℝ := ((a ^ 4)⁻¹) ^ ((1 : ℝ) / 3)
  let v : ℝ := ((b ^ 4)⁻¹) ^ ((1 : ℝ) / 3)
  let w : ℝ := ((c ^ 4)⁻¹) ^ ((1 : ℝ) / 3)
  have hu : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hv : 0 < v := Real.rpow_pos_of_pos (by positivity) _
  have hw : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hu3 : u ^ 3 = (a ^ 4)⁻¹ := rpow_one_third_cube (by positivity)
  have hv3 : v ^ 3 = (b ^ 4)⁻¹ := rpow_one_third_cube (by positivity)
  have hw3 : w ^ 3 = (c ^ 4)⁻¹ := rpow_one_third_cube (by positivity)
  have huvw : u * v * w = (g ^ 4)⁻¹ := by
    have hcube : (u * v * w) ^ 3 = ((g ^ 4)⁻¹) ^ 3 := by
      calc (u * v * w) ^ 3 = u ^ 3 * v ^ 3 * w ^ 3 := by ring
        _ = (a ^ 4)⁻¹ * (b ^ 4)⁻¹ * (c ^ 4)⁻¹ := by rw [hu3, hv3, hw3]
        _ = ((a * b * c) ^ 4)⁻¹ := by field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc]
        _ = ((g ^ 3) ^ 4)⁻¹ := by rw [hg3]
        _ = ((g ^ 4)⁻¹) ^ 3 := by field_simp [ne_of_gt hg]
    have hpos1 : 0 < u * v * w := mul_pos (mul_pos hu hv) hw
    have hpos2 : 0 < (g ^ 4)⁻¹ := by positivity
    exact (pow_left_inj₀ (le_of_lt hpos1) (le_of_lt hpos2) (by norm_num : 3 ≠ 0)).mp hcube
  have hgap_id : (a ^ 4)⁻¹ + (b ^ 4)⁻¹ + (c ^ 4)⁻¹ - 3 * (g ^ 4)⁻¹ =
      (1 / 2 : ℝ) * (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by
    rw [← hu3, ← hv3, ← hw3, ← huvw]; ring
  have hgap_nn : 0 ≤ (5 / 18 : ℝ) * Real.pi ^ 4 * ((a ^ 4)⁻¹ + (b ^ 4)⁻¹ + (c ^ 4)⁻¹ - 3 * (g ^ 4)⁻¹) := by
    rw [hgap_id]; positivity
  refine ⟨by linarith, ⟨fun heq => ?_, fun ⟨hab, hbc⟩ => ?_⟩⟩
  · have hsum_zero : (u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2 = 0 := by
      have hle : (5 / 18 : ℝ) * Real.pi ^ 4 *
          ((1 / 2 : ℝ) * (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2)) ≤ 0 := by
        rw [← hgap_id]; linarith
      have hpos_fac : 0 < (5 / 18 : ℝ) * Real.pi ^ 4 * ((1 / 2 : ℝ) * (u + v + w)) := by positivity
      have hle0 : (u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2 ≤ 0 := by nlinarith
      exact le_antisymm hle0 (by positivity)
    have huv : u = v := by nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
    have hvw : v = w := by nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
    have ha4b4 : a ^ 4 = b ^ 4 := inv_injective (by rw [← hu3, ← hv3, huv])
    have hb4c4 : b ^ 4 = c ^ 4 := inv_injective (by rw [← hv3, ← hw3, hvw])
    have hab_eq : a = b :=
      (pow_left_inj₀ (le_of_lt ha) (le_of_lt hb) (by norm_num : 4 ≠ 0)).mp ha4b4
    have hbc_eq : b = c :=
      (pow_left_inj₀ (le_of_lt hb) (le_of_lt hc) (by norm_num : 4 ≠ 0)).mp hb4c4
    exact ⟨hab_eq, hbc_eq⟩
  · subst hab; subst hbc
    have hg_eq : (a * a * a) ^ ((1 : ℝ) / 3) = a := by
      have hcube : ((a * a * a) ^ ((1 : ℝ) / 3)) ^ 3 = a ^ 3 := by
        rw [rpow_one_third_cube (by positivity)]; ring
      exact (pow_left_inj₀ (le_of_lt (Real.rpow_pos_of_pos (by positivity) _))
        (le_of_lt ha) (by norm_num : 3 ≠ 0)).mp hcube
    rw [hg_eq]

theorem clampedPlate3D_isoperimetric : ClampedPlate3DIsoperimetric := by
  intro a b c ha hb hc
  dsimp only
  let g : ℝ := (a * b * c) ^ ((1 : ℝ) / 3)
  let s : ℝ := Real.sqrt ((a * b + b * c + c * a) / 3)
  have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc
  have hg : 0 < g := Real.rpow_pos_of_pos habc_pos _
  have hg3 : g ^ 3 = a * b * c := rpow_one_third_cube habc_pos
  have hs_arg : 0 < (a * b + b * c + c * a) / 3 := by positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hs_arg
  have hgs : g ≤ s := by
    let u : ℝ := (a * b) ^ ((1 : ℝ) / 3)
    let v : ℝ := (b * c) ^ ((1 : ℝ) / 3)
    let w : ℝ := (c * a) ^ ((1 : ℝ) / 3)
    have hu : 0 < u := Real.rpow_pos_of_pos (mul_pos ha hb) _
    have hv : 0 < v := Real.rpow_pos_of_pos (mul_pos hb hc) _
    have hw : 0 < w := Real.rpow_pos_of_pos (mul_pos hc ha) _
    have hu3 : u ^ 3 = a * b := rpow_one_third_cube (mul_pos ha hb)
    have hv3 : v ^ 3 = b * c := rpow_one_third_cube (mul_pos hb hc)
    have hw3 : w ^ 3 = c * a := rpow_one_third_cube (mul_pos hc ha)
    have huvw : u * v * w = g ^ 2 := by
      have hcube : (u * v * w) ^ 3 = (g ^ 2) ^ 3 := by
        calc (u * v * w) ^ 3 = u ^ 3 * v ^ 3 * w ^ 3 := by ring
          _ = (a * b) * (b * c) * (c * a) := by rw [hu3, hv3, hw3]
          _ = (a * b * c) ^ 2 := by ring
          _ = (g ^ 3) ^ 2 := by rw [hg3]
          _ = (g ^ 2) ^ 3 := by ring
      have hpos1 : 0 < u * v * w := mul_pos (mul_pos hu hv) hw
      have hpos2 : 0 < g ^ 2 := sq_pos_of_pos hg
      exact (pow_left_inj₀ (le_of_lt hpos1) (le_of_lt hpos2) (by norm_num : 3 ≠ 0)).mp hcube
    have hamgm : 3 * g ^ 2 ≤ a * b + b * c + c * a := by
      have hid : u ^ 3 + v ^ 3 + w ^ 3 - 3 * (u * v * w) =
          (1 / 2 : ℝ) * (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by ring
      have hnn : 0 ≤ u ^ 3 + v ^ 3 + w ^ 3 - 3 * (u * v * w) := by rw [hid]; positivity
      rw [hu3, hv3, hw3, huvw] at hnn
      linarith
    have hsq : g ^ 2 ≤ s ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hs_arg)]
      linarith
    nlinarith
  have hscale_s : clampedPlate3D s s s = (s ^ 4)⁻¹ * clampedPlate3D 1 1 1 := by
    have hvec : (![s, s, s] : Fin 3 → ℝ) = fun i => s * (![1, 1, 1] : Fin 3 → ℝ) i := by
      ext i; match i with | 0 => simp | 1 => simp | 2 => simp
    unfold clampedPlate3D
    rw [hvec, clampedPlateEigenvalue_scale
      (fun i => by match i with | 0 => exact zero_lt_one | 1 => exact zero_lt_one | 2 => exact zero_lt_one) hs]
  have hscale_g : clampedPlate3D g g g = (g ^ 4)⁻¹ * clampedPlate3D 1 1 1 := by
    have hvec : (![g, g, g] : Fin 3 → ℝ) = fun i => g * (![1, 1, 1] : Fin 3 → ℝ) i := by
      ext i; match i with | 0 => simp | 1 => simp | 2 => simp
    unfold clampedPlate3D
    rw [hvec, clampedPlateEigenvalue_scale
      (fun i => by match i with | 0 => exact zero_lt_one | 1 => exact zero_lt_one | 2 => exact zero_lt_one) hg]
  have hL_pos : 0 < clampedPlate3D 1 1 1 :=
    lt_of_lt_of_le (by positivity : 0 < 21 * Real.pi ^ 4) clampedPlate3D_unit_ge
  have hsg_le : clampedPlate3D s s s ≤ clampedPlate3D g g g := by
    rw [hscale_s, hscale_g]
    have hpow : g ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (le_of_lt hg) hgs 4
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hg 4) hpow) (le_of_lt hL_pos)
  have hiso := clampedPlate3D_isochoric a b c ha hb hc
  dsimp only at hiso
  refine ⟨le_trans hsg_le hiso.1, ⟨fun heq => ?_, fun ⟨hab, hbc⟩ => ?_⟩⟩
  · have hge : clampedPlate3D a b c = clampedPlate3D g g g := le_antisymm (by linarith) hiso.1
    exact hiso.2.mp hge
  · subst hab; subst hbc
    have hs_eq : Real.sqrt ((a * a + a * a + a * a) / 3) = a := by
      have harg : (a * a + a * a + a * a) / 3 = a * a := by ring
      rw [harg, Real.sqrt_mul_self (le_of_lt ha)]
    rw [hs_eq]

end ClampedPlate
