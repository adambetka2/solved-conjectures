module

public import ClampedPlate.HarmonicGap
public import ClampedPlate.TrialBound

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff BigOperators Real

namespace ClampedPlate

lemma sq_le_mul_of_quad_nonneg {a b c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  by_cases hc0 : c = 0
  · subst hc0
    have hb : b = 0 := by
      by_contra hne
      have h1 := hq (-(a + 1) / (2 * b))
      have h2 : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
        field_simp [hne]; ring
      linarith
    simp [hb]
  · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 := hq (-(b / c))
    have h2 := mul_nonneg h1 (le_of_lt hcp)
    have h3 : (a + 2 * -(b / c) * b + (-(b / c)) ^ 2 * c) * c = a * c - b ^ 2 := by
      field_simp [hc0]; ring
    linarith

lemma integral_sq_add_mul {d : ℕ} {Ω : Set (Fin d → ℝ)} {f g : (Fin d → ℝ) → ℝ}
    (hf : IsTestFun Ω f) (hg : IsTestFun Ω g) (t : ℝ) :
    ∫ x, (f x + t * g x) ^ 2 =
      (∫ x, (f x) ^ 2) + 2 * t * (∫ x, f x * g x) + t ^ 2 * (∫ x, (g x) ^ 2) := by
  have hexp : (fun x => (f x + t * g x) ^ 2) =
      fun x => (f x) ^ 2 + (2 * t) * (f x * g x) + t ^ 2 * (g x) ^ 2 := by
    ext x; ring
  rw [hexp, integral_add_three hf.integrable_sq
    ((hf.integrable_mul hg).const_mul (2 * t)) (hg.integrable_sq.const_mul (t ^ 2)),
    integral_const_mul, integral_const_mul]

lemma integral_sq_add {d : ℕ} {Ω : Set (Fin d → ℝ)} {f g : (Fin d → ℝ) → ℝ}
    (hf : IsTestFun Ω f) (hg : IsTestFun Ω g) :
    ∫ x, (f x + g x) ^ 2 =
      (∫ x, (f x) ^ 2) + 2 * (∫ x, f x * g x) + (∫ x, (g x) ^ 2) := by
  simpa using integral_sq_add_mul hf hg 1

lemma reflectMap_comm {d : ℕ} (i j : Fin d) (x : Fin d → ℝ) :
    reflectMap i (reflectMap j x) = reflectMap j (reflectMap i x) := by
  ext k
  by_cases hki : k = i
  · subst hki
    by_cases hkj : k = j
    · subst hkj; simp [reflectMap_apply]
    · simp [reflectMap_apply, hkj]
  · by_cases hkj : k = j
    · subst hkj; simp [reflectMap_apply, hki]
    · simp [reflectMap_apply, hki, hkj]

lemma reflectFun_evenPart_other {d : ℕ} {i j : Fin d} {u : (Fin d → ℝ) → ℝ}
    (heven : ∀ x, reflectFun i u x = u x) (x : Fin d → ℝ) :
    reflectFun i (evenPart j u) x = evenPart j u x := by
  simp only [reflectFun, evenPart]
  rw [reflectMap_comm j i x]
  have h1 : u (reflectMap i x) = u x := heven x
  have h2 : u (reflectMap i (reflectMap j x)) = u (reflectMap j x) := heven (reflectMap j x)
  rw [h1, h2]

lemma reflectFun_oddPart_other {d : ℕ} {i j : Fin d} {u : (Fin d → ℝ) → ℝ}
    (hodd : ∀ x, reflectFun i u x = -(u x)) (x : Fin d → ℝ) :
    reflectFun i (oddPart j u) x = -(oddPart j u x) := by
  simp only [reflectFun, oddPart]
  rw [reflectMap_comm j i x]
  have h1 : u (reflectMap i x) = -(u x) := hodd x
  have h2 : u (reflectMap i (reflectMap j x)) = -(u (reflectMap j x)) := hodd (reflectMap j x)
  rw [h1, h2]; ring

lemma reflectFun_evenPart_of_odd {d : ℕ} {i j : Fin d} {u : (Fin d → ℝ) → ℝ}
    (hodd : ∀ x, reflectFun i u x = -(u x)) (x : Fin d → ℝ) :
    reflectFun i (evenPart j u) x = -(evenPart j u x) := by
  simp only [reflectFun, evenPart]
  rw [reflectMap_comm j i x]
  have h1 : u (reflectMap i x) = -(u x) := hodd x
  have h2 : u (reflectMap i (reflectMap j x)) = -(u (reflectMap j x)) := hodd (reflectMap j x)
  rw [h1, h2]; ring

lemma plate2d_sector_odd0 {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u : (Fin 2 → ℝ) → ℝ} (hu : IsTestFun (unitCube 2) u)
    (hodd0 : ∀ x, reflectFun 0 u x = -(u x)) :
    (clampedPlate2D 1 1 + 7 * Real.pi ^ 4 * ((c₁ + c₂) / 2 - 1)) * ∫ x, (u x) ^ 2 ≤
      c₁ * (∫ x, (secondPartial 0 0 u x) ^ 2) + c₂ * (∫ x, (secondPartial 1 1 u x) ^ 2) +
        2 * (∫ x, (secondPartial 0 1 u x) ^ 2) := by
  have hL₀ : clampedPlate2D 1 1 ≤ (128 / 9 : ℝ) * Real.pi ^ 4 := clampedPlate2D_unit_le
  have h00 := odd_beam_1d hu 0 hodd0
  have h11 := beam_1d hu 1
  have h01a := odd_mixed_grad hu (0 : Fin 2) (1 : Fin 2) hodd0
  have h01b := poincare_dirichlet hu 1
  have h01 : 4 * Real.pi ^ 4 * ∫ x, (u x) ^ 2 ≤ ∫ x, (secondPartial 0 1 u x) ^ 2 := by
    have hpi2 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
    nlinarith [h01a, h01b, show 4 * Real.pi ^ 4 = 4 * Real.pi ^ 2 * Real.pi ^ 2 by ring]
  have hnu : 0 ≤ ∫ x, (u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  have hcoeff : clampedPlate2D 1 1 + 7 * Real.pi ^ 4 * ((c₁ + c₂) / 2 - 1) ≤
      (16 * c₁ + 5 * c₂ + 8) * Real.pi ^ 4 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hcoeff hnu
  have h2 := mul_le_mul_of_nonneg_left h00 (le_of_lt hc₁)
  have h3 := mul_le_mul_of_nonneg_left h11 (le_of_lt hc₂)
  linarith

lemma plate2d_sector_odd1 {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {u : (Fin 2 → ℝ) → ℝ} (hu : IsTestFun (unitCube 2) u)
    (hodd1 : ∀ x, reflectFun 1 u x = -(u x)) :
    (clampedPlate2D 1 1 + 7 * Real.pi ^ 4 * ((c₁ + c₂) / 2 - 1)) * ∫ x, (u x) ^ 2 ≤
      c₁ * (∫ x, (secondPartial 0 0 u x) ^ 2) + c₂ * (∫ x, (secondPartial 1 1 u x) ^ 2) +
        2 * (∫ x, (secondPartial 0 1 u x) ^ 2) := by
  have hL₀ : clampedPlate2D 1 1 ≤ (128 / 9 : ℝ) * Real.pi ^ 4 := clampedPlate2D_unit_le
  have h00 := beam_1d hu 0
  have h11 := odd_beam_1d hu 1 hodd1
  have h10a := odd_mixed_grad hu (1 : Fin 2) (0 : Fin 2) hodd1
  have h10b := poincare_dirichlet hu 0
  have hcomm : (fun x => (secondPartial 1 0 u x) ^ 2) = fun x => (secondPartial 0 1 u x) ^ 2 :=
    funext fun x => by rw [secondPartial_comm hu.contDiff 1 0 x]
  have h01 : 4 * Real.pi ^ 4 * ∫ x, (u x) ^ 2 ≤ ∫ x, (secondPartial 0 1 u x) ^ 2 := by
    rw [← hcomm]
    have hpi2 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
    nlinarith [h10a, h10b, show 4 * Real.pi ^ 4 = 4 * Real.pi ^ 2 * Real.pi ^ 2 by ring]
  have hnu : 0 ≤ ∫ x, (u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  have hcoeff : clampedPlate2D 1 1 + 7 * Real.pi ^ 4 * ((c₁ + c₂) / 2 - 1) ≤
      (5 * c₁ + 16 * c₂ + 8) * Real.pi ^ 4 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hcoeff hnu
  have h2 := mul_le_mul_of_nonneg_left h00 (le_of_lt hc₁)
  have h3 := mul_le_mul_of_nonneg_left h11 (le_of_lt hc₂)
  linarith

lemma plate2d_sector_even {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hprod : c₁ * c₂ = 1)
    {u : (Fin 2 → ℝ) → ℝ} (hu : IsTestFun (unitCube 2) u)
    (heven : ∀ j : Fin 2, ∀ x, reflectFun j u x = u x) :
    (clampedPlate2D 1 1 + 7 * Real.pi ^ 4 * ((c₁ + c₂) / 2 - 1)) * ∫ x, (u x) ^ 2 ≤
      c₁ * (∫ x, (secondPartial 0 0 u x) ^ 2) + c₂ * (∫ x, (secondPartial 1 1 u x) ^ 2) +
        2 * (∫ x, (secondPartial 0 1 u x) ^ 2) := by
  let v := symPart u
  let w := antiPart u
  have hv : IsTestFun (unitCube 2) v := hu.symPart
  have hw : IsTestFun (unitCube 2) w := hu.antiPart
  have hvsym : ∀ σ : Equiv.Perm (Fin 2), ∀ x, permFun σ v x = v x := fun σ x => permFun_symPart σ u x
  have hwanti : ∀ x, ∑ σ : Equiv.Perm (Fin 2), permFun σ w x = 0 := sum_permFun_antiPart u
  have hweven : ∀ j : Fin 2, ∀ x, reflectFun j w x = w x :=
    fun j x => antiPart_preserves_even heven j x
  have hvw_orth : ∫ x, v x * w x = 0 :=
    integral_mul_eq_zero_of_sym_anti (fun τ => hv.integrable_mul (hw.perm τ)) hvsym hwanti
  let nv := ∫ x, (v x) ^ 2
  let nw := ∫ x, (w x) ^ 2
  let pv₁ := (∫ x, (secondPartial 0 0 v x) ^ 2) - 5 * Real.pi ^ 4 * nv
  let pv₂ := (∫ x, (secondPartial 1 1 v x) ^ 2) - 5 * Real.pi ^ 4 * nv
  let pw₁ := (∫ x, (secondPartial 0 0 w x) ^ 2) - 5 * Real.pi ^ 4 * nw
  let pw₂ := (∫ x, (secondPartial 1 1 w x) ^ 2) - 5 * Real.pi ^ 4 * nw
  let pvw₁ := ∫ x, secondPartial 0 0 v x * secondPartial 0 0 w x
  let pvw₂ := ∫ x, secondPartial 1 1 v x * secondPartial 1 1 w x
  let mv := 2 * ∫ x, (secondPartial 0 1 v x) ^ 2
  let mw := 2 * ∫ x, (secondPartial 0 1 w x) ^ 2
  have hnv : 0 ≤ nv := integral_nonneg fun _ => sq_nonneg _
  have hnw : 0 ≤ nw := integral_nonneg fun _ => sq_nonneg _
  have hpv₁ : 0 ≤ pv₁ := by simp only [pv₁, nv]; linarith [beam_1d hv 0]
  have hpv₂ : 0 ≤ pv₂ := by simp only [pv₂, nv]; linarith [beam_1d hv 1]
  have hpw₁ : 0 ≤ pw₁ := by simp only [pw₁, nw]; linarith [beam_1d hw 0]
  have hpw₂ : 0 ≤ pw₂ := by simp only [pw₂, nw]; linarith [beam_1d hw 1]
  have hcs_gen : ∀ j : Fin 2,
      (∫ x, secondPartial j j v x * secondPartial j j w x) ^ 2 ≤
        ((∫ x, (secondPartial j j v x) ^ 2) - 5 * Real.pi ^ 4 * nv) *
        ((∫ x, (secondPartial j j w x) ^ 2) - 5 * Real.pi ^ 4 * nw) := by
    intro j
    refine sq_le_mul_of_quad_nonneg (by linarith [beam_1d hw j]) fun t => ?_
    let f : (Fin 2 → ℝ) → ℝ := fun x => v x + t * w x
    have hf : IsTestFun (unitCube 2) f := hv.add (hw.smul t)
    have hbm := beam_1d hf j
    have hf_sq : ∫ x, (f x) ^ 2 = nv + t ^ 2 * nw := by
      have h := integral_sq_add_mul hv hw t
      rw [hvw_orth] at h
      simp only [f, nv, nw] at h ⊢
      linarith
    have hf_sp : ∀ x, secondPartial j j f x = secondPartial j j v x + t * secondPartial j j w x := by
      intro x
      change secondPartial j j (fun y => v y + t * w y) x = _
      rw [secondPartial_add j j hv.contDiff (hw.smul t).contDiff x,
        secondPartial_smul j j t hw.contDiff x]
    have hf_sp_sq : ∫ x, (secondPartial j j f x) ^ 2 =
        (∫ x, (secondPartial j j v x) ^ 2) +
          2 * t * (∫ x, secondPartial j j v x * secondPartial j j w x) +
          t ^ 2 * (∫ x, (secondPartial j j w x) ^ 2) := by
      simp_rw [hf_sp]
      exact integral_sq_add_mul (hv.secondPartial j j) (hw.secondPartial j j) t
    rw [hf_sq, hf_sp_sq] at hbm
    linarith
  have heq_pv : pv₁ = pv₂ := by
    simp only [pv₁, pv₂]
    rw [integral_secondPartial_diag_sq_sym_eq hv hvsym 0 1]
  have horth_pvw : pvw₁ + pvw₂ = 0 := by
    have := integral_sum_secondPartial_diag_mul_sym_anti hv hw hvsym hwanti
    simpa [Fin.sum_univ_two, pvw₁, pvw₂] using this
  have hmv : 2 * Real.pi ^ 4 * nv ≤ mv := by
    simp only [mv, nv]; linarith [poincare_mixed_u hv (0 : Fin 2) (1 : Fin 2)]
  have hmw : 2 * Real.pi ^ 4 * nw ≤ mw := by
    simp only [mw, nw]; linarith [poincare_mixed_u hw (0 : Fin 2) (1 : Fin 2)]
  have hQ₀v : clampedPlate2D 1 1 * nv ≤ (pv₁ + pv₂) + 10 * Real.pi ^ 4 * nv + mv := by
    have hlap : ∫ x, (laplacian v x) ^ 2 = (pv₁ + pv₂) + 10 * Real.pi ^ 4 * nv + mv := by
      rw [integral_laplacian_sq hv]
      simp only [Fin.sum_univ_two]
      have hcomm : (fun x => (secondPartial 1 0 v x) ^ 2) = fun x => (secondPartial 0 1 v x) ^ 2 :=
        funext fun x => by rw [secondPartial_comm hv.contDiff 1 0 x]
      rw [hcomm]
      simp only [pv₁, pv₂, mv, nv]; ring
    rw [← hlap]
    by_cases hnv0 : nv = 0
    · rw [hnv0, mul_zero]; exact integral_nonneg fun _ => sq_nonneg _
    · have hnv_pos : 0 < nv := lt_of_le_of_ne hnv (Ne.symm hnv0)
      have hle := clampedPlateEigenvalue_le_of_unitCube hv hnv_pos
      rw [← clampedPlate2D_unit_eq] at hle
      exact (le_div_iff₀ hnv_pos).mp hle
  have hgapw : 70 * Real.pi ^ 4 * nw ≤ pw₁ + pw₂ := by
    have hgap := anti2d_vibrating_gap hw hweven hwanti
    simp only [pw₁, pw₂, nw]; linarith
  have halg := plate2d_unit_area_algebra c₁ c₂ (clampedPlate2D 1 1) nv nw pv₁ pv₂ pw₁ pw₂ pvw₁ pvw₂ mv mw
    hc₁ hc₂ hprod clampedPlate2D_unit_le hnv hnw hpv₁ hpv₂ hpw₁ hpw₂
    (hcs_gen 0) (hcs_gen 1) heq_pv horth_pvw hmv hmw hQ₀v hgapw
  have hu_eq : u = fun x => v x + w x := funext fun x => (symPart_add_antiPart u x).symm
  have hnu_split : ∫ x, (u x) ^ 2 = nv + nw := by
    have h := integral_sq_add hv hw
    rw [hvw_orth] at h
    rw [hu_eq, h]
    simp only [nv, nw]; ring
  have hsp_split : ∀ i j : Fin 2, ∫ x, (secondPartial i j u x) ^ 2 =
      (∫ x, (secondPartial i j v x) ^ 2) +
        2 * (∫ x, secondPartial i j v x * secondPartial i j w x) +
        (∫ x, (secondPartial i j w x) ^ 2) := by
    intro i j
    have h1 : ∀ x, secondPartial i j u x = secondPartial i j v x + secondPartial i j w x := fun x => by
      rw [hu_eq, secondPartial_add i j hv.contDiff hw.contDiff x]
    simp_rw [h1]
    exact integral_sq_add (hv.secondPartial i j) (hw.secondPartial i j)
  have hcross01 : ∫ x, secondPartial 0 1 v x * secondPartial 0 1 w x = 0 := by
    have hall := integral_sum_secondPartial_all_mul_sym_anti hv hw hvsym hwanti
    have hdiag := integral_sum_secondPartial_diag_mul_sym_anti hv hw hvsym hwanti
    simp only [Fin.sum_univ_two] at hall hdiag
    have hcomm : (fun x => secondPartial 1 0 v x * secondPartial 1 0 w x) =
        fun x => secondPartial 0 1 v x * secondPartial 0 1 w x :=
      funext fun x => by rw [secondPartial_comm hv.contDiff 1 0 x, secondPartial_comm hw.contDiff 1 0 x]
    rw [hcomm] at hall
    linarith
  have hrhs_eq :
      c₁ * (∫ x, (secondPartial 0 0 u x) ^ 2) + c₂ * (∫ x, (secondPartial 1 1 u x) ^ 2) +
        2 * (∫ x, (secondPartial 0 1 u x) ^ 2) =
      c₁ * (pv₁ + 2 * pvw₁ + pw₁) + c₂ * (pv₂ + 2 * pvw₂ + pw₂) +
        5 * Real.pi ^ 4 * (c₁ + c₂) * (nv + nw) + (mv + mw) := by
    rw [hsp_split 0 0, hsp_split 1 1, hsp_split 0 1, hcross01]
    simp only [pv₁, pv₂, pw₁, pw₂, pvw₁, pvw₂, mv, mw, nv, nw]
    ring
  rw [hnu_split, hrhs_eq]
  exact halg

lemma plate2d_unit_area_stability {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1) :
    clampedPlate2D 1 1 + (7 / 2 : ℝ) * Real.pi ^ 4 * ((a ^ 4)⁻¹ + (b ^ 4)⁻¹ - 2) ≤
      clampedPlate2D a b := by
  let c₁ : ℝ := (a ^ 4)⁻¹
  let c₂ : ℝ := (b ^ 4)⁻¹
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hprod : c₁ * c₂ = 1 := by
    simp only [c₁, c₂]
    have h4 : a ^ 4 * b ^ 4 = 1 := by
      rw [← mul_pow, hab, one_pow]
    field_simp [ne_of_gt ha, ne_of_gt hb]
    linarith
  have hab_vec : ∀ i : Fin 2, 0 < (![a, b] : Fin 2 → ℝ) i := by
    intro i; match i with | 0 => exact ha | 1 => exact hb
  change clampedPlate2D 1 1 + (7 / 2 : ℝ) * Real.pi ^ 4 * ((a ^ 4)⁻¹ + (b ^ 4)⁻¹ - 2) ≤
    clampedPlateEigenvalue ![a, b]
  refine le_csInf (clampedPlateEigenvalue_set_nonempty hab_vec) ?_
  rintro r ⟨u, hu, hpos, rfl⟩
  rw [hu.integral_sq_on_eq (measurableSet_openBox _)] at hpos
  rw [hu.integral_laplacian_sq_on_eq (measurableSet_openBox _),
    hu.integral_sq_on_eq (measurableSet_openBox _)]
  rw [le_div_iff₀ hpos]
  let U := rescaleTestFun ![a, b] u
  have hU : IsTestFun (unitCube 2) U := hu.rescale hab_vec
  have hdet : ∏ i : Fin 2, (![a, b] : Fin 2 → ℝ) i = 1 := by
    rw [Fin.prod_univ_two]; exact hab
  have hden_eq : ∫ x, (u x) ^ 2 = ∫ x, (U x) ^ 2 := by
    rw [integral_sq_unscaled hab_vec hu, hdet, one_mul]
  have hnum_eq : ∫ x, (laplacian u x) ^ 2 =
      c₁ * (∫ x, (secondPartial 0 0 U x) ^ 2) + c₂ * (∫ x, (secondPartial 1 1 U x) ^ 2) +
        2 * (∫ x, (secondPartial 0 1 U x) ^ 2) := by
    rw [integral_laplacian_sq_unscaled hab_vec hu, hdet, one_mul]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcomm : (fun x => (secondPartial 1 0 U x) ^ 2) = fun x => (secondPartial 0 1 U x) ^ 2 :=
      funext fun x => by rw [secondPartial_comm hU.contDiff 1 0 x]
    rw [hcomm]
    have hcross : (a ^ 2)⁻¹ * (b ^ 2)⁻¹ = 1 := by
      have h2 : a ^ 2 * b ^ 2 = 1 := by rw [← mul_pow, hab, one_pow]
      field_simp [ne_of_gt ha, ne_of_gt hb]; linarith
    have hc1_eq : (a ^ 2)⁻¹ * (a ^ 2)⁻¹ = c₁ := by
      simp only [c₁]; rw [← mul_inv, show a ^ 2 * a ^ 2 = a ^ 4 by ring]
    have hc2_eq : (b ^ 2)⁻¹ * (b ^ 2)⁻¹ = c₂ := by
      simp only [c₂]; rw [← mul_inv, show b ^ 2 * b ^ 2 = b ^ 4 by ring]
    have hcross' : (b ^ 2)⁻¹ * (a ^ 2)⁻¹ = 1 := by rw [mul_comm, hcross]
    change (a ^ 2)⁻¹ * (a ^ 2)⁻¹ * (∫ x, (secondPartial 0 0 U x) ^ 2) +
        (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * (∫ x, (secondPartial 0 1 U x) ^ 2) +
        ((b ^ 2)⁻¹ * (a ^ 2)⁻¹ * (∫ x, (secondPartial 0 1 U x) ^ 2) +
        (b ^ 2)⁻¹ * (b ^ 2)⁻¹ * (∫ x, (secondPartial 1 1 U x) ^ 2)) = _
    rw [hc1_eq, hc2_eq, hcross, hcross']
    ring
  rw [hden_eq, hnum_eq]
  let Ue := evenPart 0 U
  let Uo := oddPart 0 U
  have hUe : IsTestFun (unitCube 2) Ue := hU.evenPart 0
  have hUo : IsTestFun (unitCube 2) Uo := hU.oddPart 0
  let Uee := evenPart 1 Ue
  let Ueo := oddPart 1 Ue
  have hUee : IsTestFun (unitCube 2) Uee := hUe.evenPart 1
  have hUeo : IsTestFun (unitCube 2) Ueo := hUe.oddPart 1
  have hsq_split : ∫ x, (U x) ^ 2 =
      (∫ x, (Uee x) ^ 2) + (∫ x, (Ueo x) ^ 2) + (∫ x, (Uo x) ^ 2) := by
    rw [integral_sq_even_odd_split 0 hU, integral_sq_even_odd_split 1 hUe]
  have hsp_split : ∀ i j : Fin 2, ∫ x, (secondPartial i j U x) ^ 2 =
      (∫ x, (secondPartial i j Uee x) ^ 2) + (∫ x, (secondPartial i j Ueo x) ^ 2) +
        (∫ x, (secondPartial i j Uo x) ^ 2) := fun i j => by
    rw [integral_secondPartial_sq_even_odd_split 0 i j hU,
      integral_secondPartial_sq_even_odd_split 1 i j hUe]
  have hbd_ee : (clampedPlate2D 1 1 + 7 * Real.pi ^ 4 * ((c₁ + c₂) / 2 - 1)) * ∫ x, (Uee x) ^ 2 ≤
      c₁ * (∫ x, (secondPartial 0 0 Uee x) ^ 2) + c₂ * (∫ x, (secondPartial 1 1 Uee x) ^ 2) +
        2 * (∫ x, (secondPartial 0 1 Uee x) ^ 2) :=
    plate2d_sector_even hc₁ hc₂ hprod hUee (fun j x => by
      match j with
      | 0 => exact reflectFun_evenPart_other (reflectFun_evenPart 0 U) x
      | 1 => exact reflectFun_evenPart 1 Ue x)
  have hbd_eo : (clampedPlate2D 1 1 + 7 * Real.pi ^ 4 * ((c₁ + c₂) / 2 - 1)) * ∫ x, (Ueo x) ^ 2 ≤
      c₁ * (∫ x, (secondPartial 0 0 Ueo x) ^ 2) + c₂ * (∫ x, (secondPartial 1 1 Ueo x) ^ 2) +
        2 * (∫ x, (secondPartial 0 1 Ueo x) ^ 2) :=
    plate2d_sector_odd1 hc₁ hc₂ hUeo (reflectFun_oddPart 1 Ue)
  have hbd_o : (clampedPlate2D 1 1 + 7 * Real.pi ^ 4 * ((c₁ + c₂) / 2 - 1)) * ∫ x, (Uo x) ^ 2 ≤
      c₁ * (∫ x, (secondPartial 0 0 Uo x) ^ 2) + c₂ * (∫ x, (secondPartial 1 1 Uo x) ^ 2) +
        2 * (∫ x, (secondPartial 0 1 Uo x) ^ 2) :=
    plate2d_sector_odd0 hc₁ hc₂ hUo (reflectFun_oddPart 0 U)
  rw [hsq_split, hsp_split 0 0, hsp_split 1 1, hsp_split 0 1]
  have hcoeff_eq : clampedPlate2D 1 1 + (7 / 2 : ℝ) * Real.pi ^ 4 * ((a ^ 4)⁻¹ + (b ^ 4)⁻¹ - 2) =
      clampedPlate2D 1 1 + 7 * Real.pi ^ 4 * ((c₁ + c₂) / 2 - 1) := by
    simp only [c₁, c₂]; ring
  rw [hcoeff_eq]
  linarith

theorem clampedPlate2D_isochoric_stability : ClampedPlate2DIsochoricStability := by
  intro a b ha hb
  let g : ℝ := Real.sqrt (a * b)
  have hg : 0 < g := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hg_sq : g ^ 2 = a * b := Real.sq_sqrt (le_of_lt (mul_pos ha hb))
  have hg4 : g ^ 4 = (a * b) ^ 2 := by
    calc g ^ 4 = (g ^ 2) ^ 2 := by ring
      _ = (a * b) ^ 2 := by rw [hg_sq]
  let a' : ℝ := a / g
  let b' : ℝ := b / g
  have ha' : 0 < a' := div_pos ha hg
  have hb' : 0 < b' := div_pos hb hg
  have hab' : a' * b' = 1 := by
    simp only [a', b']
    field_simp [ne_of_gt hg]
    linarith [hg_sq]
  have hscale_ab : clampedPlate2D a b = (g ^ 4)⁻¹ * clampedPlate2D a' b' := by
    have hvec : (![a, b] : Fin 2 → ℝ) = fun i => g * (![a', b'] : Fin 2 → ℝ) i := by
      ext i; match i with
      | 0 => simp [a', mul_div_cancel₀ a (ne_of_gt hg)]
      | 1 => simp [b', mul_div_cancel₀ b (ne_of_gt hg)]
    unfold clampedPlate2D
    rw [hvec, clampedPlateEigenvalue_scale (fun i => by match i with | 0 => exact ha' | 1 => exact hb') hg]
  have hscale_gg : clampedPlate2D g g = (g ^ 4)⁻¹ * clampedPlate2D 1 1 := by
    have hvec : (![g, g] : Fin 2 → ℝ) = fun i => g * (![1, 1] : Fin 2 → ℝ) i := by
      ext i; match i with | 0 => simp | 1 => simp
    unfold clampedPlate2D
    rw [hvec, clampedPlateEigenvalue_scale (fun i => by match i with | 0 => exact zero_lt_one | 1 => exact zero_lt_one) hg]
  have hgap_eq : (a ^ 4)⁻¹ + (b ^ 4)⁻¹ - 2 * ((a * b) ^ 2)⁻¹ =
      (g ^ 4)⁻¹ * ((a' ^ 4)⁻¹ + (b' ^ 4)⁻¹ - 2) := by
    simp only [a', b', ← hg4]
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hg]
  rw [hscale_ab, hscale_gg, hgap_eq]
  have hunit := plate2d_unit_area_stability ha' hb' hab'
  have hmul := mul_le_mul_of_nonneg_left hunit (inv_nonneg.mpr (pow_nonneg (le_of_lt hg) 4))
  linarith

theorem clampedPlate2D_isochoric : ClampedPlate2DIsochoric := by
  intro a b ha hb
  have hstab := clampedPlate2D_isochoric_stability a b ha hb
  have hsq_id : (a ^ 4)⁻¹ + (b ^ 4)⁻¹ - 2 * ((a * b) ^ 2)⁻¹ = ((a ^ 2)⁻¹ - (b ^ 2)⁻¹) ^ 2 := by
    field_simp [ne_of_gt ha, ne_of_gt hb]; ring
  have hgap_nn : 0 ≤ (7 / 2 : ℝ) * Real.pi ^ 4 * ((a ^ 4)⁻¹ + (b ^ 4)⁻¹ - 2 * ((a * b) ^ 2)⁻¹) := by
    rw [hsq_id]; positivity
  refine ⟨by linarith, ⟨fun heq => ?_, fun hab => ?_⟩⟩
  · have hzero : ((a ^ 2)⁻¹ - (b ^ 2)⁻¹) ^ 2 = 0 := by
      have hle : (7 / 2 : ℝ) * Real.pi ^ 4 * ((a ^ 2)⁻¹ - (b ^ 2)⁻¹) ^ 2 ≤ 0 := by
        rw [← hsq_id]; linarith
      have hpos : 0 < (7 / 2 : ℝ) * Real.pi ^ 4 := by positivity
      have hle0 : ((a ^ 2)⁻¹ - (b ^ 2)⁻¹) ^ 2 ≤ 0 := by nlinarith
      exact le_antisymm hle0 (sq_nonneg _)
    have hinv_eq : (a ^ 2)⁻¹ = (b ^ 2)⁻¹ := sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
    have hsq_eq : a ^ 2 = b ^ 2 := inv_injective hinv_eq
    nlinarith
  · subst hab
    rw [Real.sqrt_mul_self (le_of_lt ha)]

theorem clampedPlate2D_isoperimetric : ClampedPlate2DIsoperimetric := by
  intro a b ha hb
  let g : ℝ := Real.sqrt (a * b)
  let m : ℝ := (a + b) / 2
  have hg : 0 < g := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hm : 0 < m := by simp only [m]; linarith
  have hgm : g ≤ m := by
    have h1 : g ^ 2 ≤ m ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt (mul_pos ha hb))]
      simp only [m]
      nlinarith [sq_nonneg (a - b)]
    nlinarith
  have hscale_m : clampedPlate2D m m = (m ^ 4)⁻¹ * clampedPlate2D 1 1 := by
    have hvec : (![m, m] : Fin 2 → ℝ) = fun i => m * (![1, 1] : Fin 2 → ℝ) i := by
      ext i; match i with | 0 => simp | 1 => simp
    unfold clampedPlate2D
    rw [hvec, clampedPlateEigenvalue_scale (fun i => by match i with | 0 => exact zero_lt_one | 1 => exact zero_lt_one) hm]
  have hscale_g : clampedPlate2D g g = (g ^ 4)⁻¹ * clampedPlate2D 1 1 := by
    have hvec : (![g, g] : Fin 2 → ℝ) = fun i => g * (![1, 1] : Fin 2 → ℝ) i := by
      ext i; match i with | 0 => simp | 1 => simp
    unfold clampedPlate2D
    rw [hvec, clampedPlateEigenvalue_scale (fun i => by match i with | 0 => exact zero_lt_one | 1 => exact zero_lt_one) hg]
  have hL_pos : 0 < clampedPlate2D 1 1 :=
    lt_of_lt_of_le (by positivity : 0 < 12 * Real.pi ^ 4) clampedPlate2D_unit_ge
  have hmg_le : clampedPlate2D m m ≤ clampedPlate2D g g := by
    rw [hscale_m, hscale_g]
    have hpow : g ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ (le_of_lt hg) hgm 4
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hg 4) hpow) (le_of_lt hL_pos)
  have hiso := clampedPlate2D_isochoric a b ha hb
  refine ⟨le_trans hmg_le hiso.1, ⟨fun heq => ?_, fun hab => ?_⟩⟩
  · have hge : clampedPlate2D a b = clampedPlate2D g g := le_antisymm (by linarith) hiso.1
    exact hiso.2.mp hge
  · subst hab
    have hm_eq : (a + a) / 2 = a := by ring
    rw [hm_eq]

end ClampedPlate
