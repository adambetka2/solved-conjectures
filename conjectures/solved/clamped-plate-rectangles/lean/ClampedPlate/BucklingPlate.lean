module

public import ClampedPlate.VibratingPlate

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff BigOperators Real

namespace ClampedPlate

lemma clampedBuckling2D_comm (a b : ℝ) :
    clampedBuckling2D a b = clampedBuckling2D b a := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 0 := by decide
  have hσi0 : σ⁻¹ 0 = 1 := by decide
  have hσi1 : σ⁻¹ 1 = 0 := by decide
  have hmap_test : ∀ {a₁ b₁ : ℝ} {u : (Fin 2 → ℝ) → ℝ},
      IsTestFun (openBox ![a₁, b₁]) u →
      IsTestFun (openBox ![b₁, a₁]) (permFun σ u) := by
    intro a₁ b₁ u hu
    have hcd : ContDiff ℝ ∞ (permFun σ u) := hu.contDiff.comp (permMap σ).contDiff
    have hinv : ∀ x : Fin 2 → ℝ, permMap σ (permMap σ x) = x := fun x => by
      ext i; simp only [permMap_apply]
      match i with
      | 0 => simp [hσ0, hσ1]
      | 1 => simp [hσ0, hσ1]
    let e : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
      { toFun := permMap σ
        invFun := permMap σ
        left_inv := hinv
        right_inv := hinv
        continuous_toFun := (permMap σ).continuous
        continuous_invFun := (permMap σ).continuous }
    have hcomp : HasCompactSupport (permFun σ u) :=
      hu.hasCompactSupport.comp_homeomorph e
    have hts : tsupport (permFun σ u) ⊆ openBox ![b₁, a₁] := by
      rw [show permFun σ u = u ∘ e from rfl, tsupport_comp_eq_preimage u e]
      intro x hx
      have hmem : permMap σ x ∈ openBox ![a₁, b₁] := hu.tsupport_subset hx
      simp only [openBox, Set.mem_pi, Set.mem_univ, forall_true_left, permMap_apply] at hmem ⊢
      intro i
      match i with
      | 0 => simpa [hσ1] using hmem 1
      | 1 => simpa [hσ0] using hmem 0
    exact ⟨hcd, hcomp, hts⟩
  have hlap_eq : ∀ {u : (Fin 2 → ℝ) → ℝ}, ContDiff ℝ ∞ u → ∀ x,
      laplacian (permFun σ u) x = laplacian u (permMap σ x) := by
    intro u hu x
    simp only [laplacian, Fin.sum_univ_two]
    rw [secondPartial_perm σ hu 0 0 x, secondPartial_perm σ hu 1 1 x, hσi0, hσi1]
    ring
  have hgrad_eq : ∀ {u : (Fin 2 → ℝ) → ℝ}, Differentiable ℝ u → ∀ x,
      gradSq (permFun σ u) x = gradSq u (permMap σ x) := by
    intro u hu x
    simp only [gradSq, Fin.sum_univ_two]
    rw [partialDeriv_perm σ hu 0 x, partialDeriv_perm σ hu 1 x, hσi0, hσi1]
    ring
  unfold clampedBuckling2D clampedBucklingEigenvalue
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, hpos, rfl⟩
    let v := permFun σ u
    have hv : IsTestFun (openBox ![b, a]) v := hmap_test hu
    have hgrad_int : ∫ x in openBox ![b, a], gradSq v x = ∫ x in openBox ![a, b], gradSq u x := by
      rw [hv.integral_gradSq_on_eq (measurableSet_openBox _),
        hu.integral_gradSq_on_eq (measurableSet_openBox _)]
      simp_rw [v, hgrad_eq hu.differentiable]
      exact integral_comp_perm σ (gradSq u)
    have hlap_int : ∫ x in openBox ![b, a], (laplacian v x) ^ 2 =
        ∫ x in openBox ![a, b], (laplacian u x) ^ 2 := by
      rw [hv.integral_laplacian_sq_on_eq (measurableSet_openBox _),
        hu.integral_laplacian_sq_on_eq (measurableSet_openBox _)]
      simp_rw [v, hlap_eq hu.contDiff]
      exact integral_comp_perm σ (fun y => (laplacian u y) ^ 2)
    exact ⟨v, hv, by rwa [hgrad_int], by rw [hlap_int, hgrad_int]⟩
  · rintro ⟨u, hu, hpos, rfl⟩
    let v := permFun σ u
    have hv : IsTestFun (openBox ![a, b]) v := hmap_test hu
    have hgrad_int : ∫ x in openBox ![a, b], gradSq v x = ∫ x in openBox ![b, a], gradSq u x := by
      rw [hv.integral_gradSq_on_eq (measurableSet_openBox _),
        hu.integral_gradSq_on_eq (measurableSet_openBox _)]
      simp_rw [v, hgrad_eq hu.differentiable]
      exact integral_comp_perm σ (gradSq u)
    have hlap_int : ∫ x in openBox ![a, b], (laplacian v x) ^ 2 =
        ∫ x in openBox ![b, a], (laplacian u x) ^ 2 := by
      rw [hv.integral_laplacian_sq_on_eq (measurableSet_openBox _),
        hu.integral_laplacian_sq_on_eq (measurableSet_openBox _)]
      simp_rw [v, hlap_eq hu.contDiff]
      exact integral_comp_perm σ (fun y => (laplacian u y) ^ 2)
    exact ⟨v, hv, by rwa [hgrad_int], by rw [hlap_int, hgrad_int]⟩

lemma integral_partialDeriv_sq_anti2d {w : (Fin 2 → ℝ) → ℝ}
    (hw : IsTestFun (unitCube 2) w)
    (hanti : ∀ x, ∑ σ : Equiv.Perm (Fin 2), permFun σ w x = 0) :
    ∫ x, (partialDeriv 0 w x) ^ 2 = ∫ x, (partialDeriv 1 w x) ^ 2 := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
  have hσi0 : σ⁻¹ 0 = 1 := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ σ := by decide
  have hpair : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, σ} := by decide
  have hneg : ∀ x, permFun σ w x = -(w x) := by
    intro x
    have h := hanti x
    rw [hpair, Finset.sum_pair hne] at h
    have h1 : permFun (1 : Equiv.Perm (Fin 2)) w x = w x := by
      simp only [permFun]
      congr 1
    linarith
  have hpd_eq : ∀ x, (partialDeriv 0 w x) ^ 2 = (partialDeriv 1 w (permMap σ x)) ^ 2 := by
    intro x
    have h1 : partialDeriv 0 (permFun σ w) x = partialDeriv 1 w (permMap σ x) := by
      rw [partialDeriv_perm σ hw.differentiable 0 x, hσi0]
    have h2 : permFun σ w = fun y => (-1 : ℝ) * w y := funext fun y => by rw [hneg y]; ring
    have h3 : partialDeriv 0 (permFun σ w) x = -(partialDeriv 0 w x) := by
      rw [h2, partialDeriv_smul 0 (-1 : ℝ) hw.differentiable x]; ring
    rw [← h1, h3]; ring
  simp_rw [hpd_eq]
  exact integral_comp_perm σ (fun y => (partialDeriv 1 w y) ^ 2)

lemma buckling2d_sector_large {s : ℝ} (hs : 7 / 5 ≤ s)
    {u : (Fin 2 → ℝ) → ℝ} (hu : IsTestFun (unitCube 2) u) :
    (clampedBuckling2D 1 1 + (1 / 6 : ℝ) * Real.pi ^ 2 * ((s + s⁻¹) / 2 - 1)) *
      (s⁻¹ * (∫ x, (partialDeriv 0 u x) ^ 2) + s * (∫ x, (partialDeriv 1 u x) ^ 2)) ≤
      (s ^ 2)⁻¹ * (∫ x, (secondPartial 0 0 u x) ^ 2) +
        s ^ 2 * (∫ x, (secondPartial 1 1 u x) ^ 2) +
        2 * (∫ x, (secondPartial 0 1 u x) ^ 2) := by
  have hs_pos : 0 < s := by linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hpi2 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  have hL₀ : clampedBuckling2D 1 1 ≤ (16 / 3 : ℝ) * Real.pi ^ 2 := clampedBuckling2D_unit_le
  have h00 := buckling_1d hu 0
  have h11 := buckling_1d hu 1
  have h10 := poincare_mixed_sq hu (1 : Fin 2) (0 : Fin 2)
  have hcomm : (fun x => (secondPartial 1 0 u x) ^ 2) = fun x => (secondPartial 0 1 u x) ^ 2 :=
    funext fun x => by rw [secondPartial_comm hu.contDiff 1 0 x]
  rw [hcomm] at h10
  have hd0 : 0 ≤ ∫ x, (partialDeriv 0 u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hd1 : 0 ≤ ∫ x, (partialDeriv 1 u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hc0 : (16 / 3 : ℝ) + (1 / 6 : ℝ) * ((s + s⁻¹) / 2 - 1) ≤ 4 * s⁻¹ + 2 * s := by
    have hmul : 0 ≤ 23 * s ^ 2 - 62 * s + 47 := by
      have hid : 23 * (23 * s ^ 2 - 62 * s + 47) = (23 * s - 31) ^ 2 + 120 := by ring
      nlinarith [sq_nonneg (23 * s - 31)]
    have hdiv : 0 ≤ (23 * s ^ 2 - 62 * s + 47) / (12 * s) := div_nonneg hmul (by positivity)
    have heq : (4 * s⁻¹ + 2 * s) - ((16 / 3 : ℝ) + (1 / 6 : ℝ) * ((s + s⁻¹) / 2 - 1)) =
        (23 * s ^ 2 - 62 * s + 47) / (12 * s) := by field_simp [hs_ne]; ring
    linarith
  have hc1 : (16 / 3 : ℝ) + (1 / 6 : ℝ) * ((s + s⁻¹) / 2 - 1) ≤ 4 * s := by
    have hmul : 0 ≤ 47 * s ^ 2 - 62 * s - 1 := by
      have ht : 0 ≤ s - 7 / 5 := by linarith
      have hid : 47 * s ^ 2 - 62 * s - 1 =
          47 * (s - 7 / 5) ^ 2 + (348 / 5 : ℝ) * (s - 7 / 5) + 108 / 25 := by ring
      nlinarith [sq_nonneg (s - 7 / 5)]
    have hdiv : 0 ≤ (47 * s ^ 2 - 62 * s - 1) / (12 * s) := div_nonneg hmul (by positivity)
    have heq : 4 * s - ((16 / 3 : ℝ) + (1 / 6 : ℝ) * ((s + s⁻¹) / 2 - 1)) =
        (47 * s ^ 2 - 62 * s - 1) / (12 * s) := by field_simp [hs_ne]; ring
    linarith
  have hcoeff0 : clampedBuckling2D 1 1 + (1 / 6 : ℝ) * Real.pi ^ 2 * ((s + s⁻¹) / 2 - 1) ≤
      (4 * s⁻¹ + 2 * s) * Real.pi ^ 2 := by nlinarith
  have hcoeff1 : clampedBuckling2D 1 1 + (1 / 6 : ℝ) * Real.pi ^ 2 * ((s + s⁻¹) / 2 - 1) ≤
      (4 * s) * Real.pi ^ 2 := by nlinarith
  have hlhs_le : (clampedBuckling2D 1 1 + (1 / 6 : ℝ) * Real.pi ^ 2 * ((s + s⁻¹) / 2 - 1)) *
      (s⁻¹ * (∫ x, (partialDeriv 0 u x) ^ 2) + s * (∫ x, (partialDeriv 1 u x) ^ 2)) ≤
      (4 * s⁻¹ + 2 * s) * Real.pi ^ 2 * (s⁻¹ * (∫ x, (partialDeriv 0 u x) ^ 2)) +
      (4 * s) * Real.pi ^ 2 * (s * (∫ x, (partialDeriv 1 u x) ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_right hcoeff0 (mul_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) hd0)
    have h2 := mul_le_mul_of_nonneg_right hcoeff1 (mul_nonneg (le_of_lt hs_pos) hd1)
    linarith
  have hid0 : (4 * s⁻¹ + 2 * s) * Real.pi ^ 2 * (s⁻¹ * (∫ x, (partialDeriv 0 u x) ^ 2)) =
      (s ^ 2)⁻¹ * (4 * Real.pi ^ 2 * ∫ x, (partialDeriv 0 u x) ^ 2) +
      2 * (Real.pi ^ 2 * ∫ x, (partialDeriv 0 u x) ^ 2) := by
    field_simp [hs_ne]
  have hid1 : (4 * s) * Real.pi ^ 2 * (s * (∫ x, (partialDeriv 1 u x) ^ 2)) =
      s ^ 2 * (4 * Real.pi ^ 2 * ∫ x, (partialDeriv 1 u x) ^ 2) := by ring
  have hr0 := mul_le_mul_of_nonneg_left h00 (inv_nonneg.mpr (sq_nonneg s))
  have hr1 := mul_le_mul_of_nonneg_left h11 (sq_nonneg s)
  linarith

lemma buckling2d_target_le_eleven_halves {s : ℝ} (hs1 : 1 ≤ s) (hs_le : s ≤ 7 / 5) :
    clampedBuckling2D 1 1 + (1 / 6 : ℝ) * Real.pi ^ 2 * ((s + s⁻¹) / 2 - 1) ≤
      (11 / 2 : ℝ) * Real.pi ^ 2 := by
  have hL₀ : clampedBuckling2D 1 1 ≤ (16 / 3 : ℝ) * Real.pi ^ 2 := clampedBuckling2D_unit_le
  have hs_pos : 0 < s := by linarith
  have hinv_le : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hpi2 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  nlinarith

lemma buckling2d_sector_odd0 {s : ℝ} (hs1 : 1 ≤ s) (hs_le : s ≤ 7 / 5)
    {u : (Fin 2 → ℝ) → ℝ} (hu : IsTestFun (unitCube 2) u)
    (hodd0 : ∀ x, reflectFun 0 u x = -(u x)) :
    (clampedBuckling2D 1 1 + (1 / 6 : ℝ) * Real.pi ^ 2 * ((s + s⁻¹) / 2 - 1)) *
      (s⁻¹ * (∫ x, (partialDeriv 0 u x) ^ 2) + s * (∫ x, (partialDeriv 1 u x) ^ 2)) ≤
      (s ^ 2)⁻¹ * (∫ x, (secondPartial 0 0 u x) ^ 2) +
        s ^ 2 * (∫ x, (secondPartial 1 1 u x) ^ 2) +
        2 * (∫ x, (secondPartial 0 1 u x) ^ 2) := by
  have hs_pos : 0 < s := by linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hpi2 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  have htarg := buckling2d_target_le_eleven_halves hs1 hs_le
  have h00 := odd_buckling_1d hu 0 hodd0
  have h11 := buckling_1d hu 1
  have h01_a := odd_mixed_grad hu (0 : Fin 2) (1 : Fin 2) hodd0
  have h01_b := poincare_mixed_sq hu (1 : Fin 2) (0 : Fin 2)
  have hcomm : (fun x => (secondPartial 1 0 u x) ^ 2) = fun x => (secondPartial 0 1 u x) ^ 2 :=
    funext fun x => by rw [secondPartial_comm hu.contDiff 1 0 x]
  rw [hcomm] at h01_b
  have hd0 : 0 ≤ ∫ x, (partialDeriv 0 u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hd1 : 0 ≤ ∫ x, (partialDeriv 1 u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hc0 : (11 / 2 : ℝ) ≤ 8 * s⁻¹ + s := by
    have hmul : (11 / 2 : ℝ) * s ≤ 8 + s ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hs_pos)
    have heq : (8 + s ^ 2) / s = 8 * s⁻¹ + s := by field_simp [hs_ne]
    have heq2 : (11 / 2 : ℝ) * s / s = 11 / 2 := by field_simp [hs_ne]
    linarith
  have hc1 : (11 / 2 : ℝ) ≤ 4 * s + 4 * s⁻¹ := by
    have hmul : (11 / 2 : ℝ) * s ≤ 4 * s ^ 2 + 4 := by nlinarith [sq_nonneg (s - 1)]
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hs_pos)
    have heq : (4 * s ^ 2 + 4) / s = 4 * s + 4 * s⁻¹ := by field_simp [hs_ne]
    have heq2 : (11 / 2 : ℝ) * s / s = 11 / 2 := by field_simp [hs_ne]
    linarith
  have hcoeff0 : clampedBuckling2D 1 1 + (1 / 6 : ℝ) * Real.pi ^ 2 * ((s + s⁻¹) / 2 - 1) ≤
      (8 * s⁻¹ + s) * Real.pi ^ 2 := by nlinarith
  have hcoeff1 : clampedBuckling2D 1 1 + (1 / 6 : ℝ) * Real.pi ^ 2 * ((s + s⁻¹) / 2 - 1) ≤
      (4 * s + 4 * s⁻¹) * Real.pi ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hcoeff0
    (mul_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) hd0)
  have h2 := mul_le_mul_of_nonneg_right hcoeff1
    (mul_nonneg (le_of_lt hs_pos) hd1)
  have hid0 : (8 * s⁻¹ + s) * Real.pi ^ 2 * (s⁻¹ * (∫ x, (partialDeriv 0 u x) ^ 2)) =
      (s ^ 2)⁻¹ * (8 * Real.pi ^ 2 * ∫ x, (partialDeriv 0 u x) ^ 2) +
      Real.pi ^ 2 * ∫ x, (partialDeriv 0 u x) ^ 2 := by field_simp [hs_ne]
  have hid1 : (4 * s + 4 * s⁻¹) * Real.pi ^ 2 * (s * (∫ x, (partialDeriv 1 u x) ^ 2)) =
      s ^ 2 * (4 * Real.pi ^ 2 * ∫ x, (partialDeriv 1 u x) ^ 2) +
      4 * Real.pi ^ 2 * ∫ x, (partialDeriv 1 u x) ^ 2 := by field_simp [hs_ne]
  have hr0 := mul_le_mul_of_nonneg_left h00 (inv_nonneg.mpr (sq_nonneg s))
  have hr1 := mul_le_mul_of_nonneg_left h11 (sq_nonneg s)
  linarith

lemma buckling2d_sector_odd1 {s : ℝ} (hs1 : 1 ≤ s) (hs_le : s ≤ 7 / 5)
    {u : (Fin 2 → ℝ) → ℝ} (hu : IsTestFun (unitCube 2) u)
    (hodd1 : ∀ x, reflectFun 1 u x = -(u x)) :
    (clampedBuckling2D 1 1 + (1 / 6 : ℝ) * Real.pi ^ 2 * ((s + s⁻¹) / 2 - 1)) *
      (s⁻¹ * (∫ x, (partialDeriv 0 u x) ^ 2) + s * (∫ x, (partialDeriv 1 u x) ^ 2)) ≤
      (s ^ 2)⁻¹ * (∫ x, (secondPartial 0 0 u x) ^ 2) +
        s ^ 2 * (∫ x, (secondPartial 1 1 u x) ^ 2) +
        2 * (∫ x, (secondPartial 0 1 u x) ^ 2) := by
  have hs_pos : 0 < s := by linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hpi2 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  have htarg := buckling2d_target_le_eleven_halves hs1 hs_le
  have h00 := buckling_1d hu 0
  have h11 := odd_buckling_1d hu 1 hodd1
  have h10_a := odd_mixed_grad hu (1 : Fin 2) (0 : Fin 2) hodd1
  have h01_b := poincare_mixed_sq hu (0 : Fin 2) (1 : Fin 2)
  have hcomm : (fun x => (secondPartial 1 0 u x) ^ 2) = fun x => (secondPartial 0 1 u x) ^ 2 :=
    funext fun x => by rw [secondPartial_comm hu.contDiff 1 0 x]
  rw [hcomm] at h10_a
  have hd0 : 0 ≤ ∫ x, (partialDeriv 0 u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hd1 : 0 ≤ ∫ x, (partialDeriv 1 u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hc0 : (11 / 2 : ℝ) ≤ 4 * s⁻¹ + 4 * s := by
    have hmul : (11 / 2 : ℝ) * s ≤ 4 + 4 * s ^ 2 := by nlinarith [sq_nonneg (s - 1)]
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hs_pos)
    have heq : (4 + 4 * s ^ 2) / s = 4 * s⁻¹ + 4 * s := by field_simp [hs_ne]
    have heq2 : (11 / 2 : ℝ) * s / s = 11 / 2 := by field_simp [hs_ne]
    linarith
  have hc1 : (11 / 2 : ℝ) ≤ 8 * s + s⁻¹ := by
    have hinv_nn : 0 ≤ s⁻¹ := inv_nonneg.mpr (le_of_lt hs_pos)
    linarith
  have hcoeff0 : clampedBuckling2D 1 1 + (1 / 6 : ℝ) * Real.pi ^ 2 * ((s + s⁻¹) / 2 - 1) ≤
      (4 * s⁻¹ + 4 * s) * Real.pi ^ 2 := by nlinarith
  have hcoeff1 : clampedBuckling2D 1 1 + (1 / 6 : ℝ) * Real.pi ^ 2 * ((s + s⁻¹) / 2 - 1) ≤
      (8 * s + s⁻¹) * Real.pi ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hcoeff0
    (mul_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) hd0)
  have h2 := mul_le_mul_of_nonneg_right hcoeff1
    (mul_nonneg (le_of_lt hs_pos) hd1)
  have hid0 : (4 * s⁻¹ + 4 * s) * Real.pi ^ 2 * (s⁻¹ * (∫ x, (partialDeriv 0 u x) ^ 2)) =
      (s ^ 2)⁻¹ * (4 * Real.pi ^ 2 * ∫ x, (partialDeriv 0 u x) ^ 2) +
      4 * Real.pi ^ 2 * ∫ x, (partialDeriv 0 u x) ^ 2 := by field_simp [hs_ne]
  have hid1 : (8 * s + s⁻¹) * Real.pi ^ 2 * (s * (∫ x, (partialDeriv 1 u x) ^ 2)) =
      s ^ 2 * (8 * Real.pi ^ 2 * ∫ x, (partialDeriv 1 u x) ^ 2) +
      Real.pi ^ 2 * ∫ x, (partialDeriv 1 u x) ^ 2 := by field_simp [hs_ne]
  have hr0 := mul_le_mul_of_nonneg_left h00 (inv_nonneg.mpr (sq_nonneg s))
  have hr1 := mul_le_mul_of_nonneg_left h11 (sq_nonneg s)
  linarith

lemma buckling2d_sector_even {s : ℝ} (hs1 : 1 ≤ s) (hs_le : s ≤ 7 / 5)
    {u : (Fin 2 → ℝ) → ℝ} (hu : IsTestFun (unitCube 2) u)
    (heven : ∀ j : Fin 2, ∀ x, reflectFun j u x = u x) :
    (clampedBuckling2D 1 1 + (1 / 6 : ℝ) * Real.pi ^ 2 * ((s + s⁻¹) / 2 - 1)) *
      (s⁻¹ * (∫ x, (partialDeriv 0 u x) ^ 2) + s * (∫ x, (partialDeriv 1 u x) ^ 2)) ≤
      (s ^ 2)⁻¹ * (∫ x, (secondPartial 0 0 u x) ^ 2) +
        s ^ 2 * (∫ x, (secondPartial 1 1 u x) ^ 2) +
        2 * (∫ x, (secondPartial 0 1 u x) ^ 2) := by
  let v := symPart u
  let w := antiPart u
  have hv : IsTestFun (unitCube 2) v := hu.symPart
  have hw : IsTestFun (unitCube 2) w := hu.antiPart
  have hvsym : ∀ σ : Equiv.Perm (Fin 2), ∀ x, permFun σ v x = v x := fun σ x => permFun_symPart σ u x
  have hwanti : ∀ x, ∑ σ : Equiv.Perm (Fin 2), permFun σ w x = 0 := sum_permFun_antiPart u
  have hweven : ∀ j : Fin 2, ∀ x, reflectFun j w x = w x :=
    fun j x => antiPart_preserves_even heven j x
  let d1v := ∫ x, (partialDeriv 0 v x) ^ 2
  let d2v := ∫ x, (partialDeriv 1 v x) ^ 2
  let d1w := ∫ x, (partialDeriv 0 w x) ^ 2
  let d2w := ∫ x, (partialDeriv 1 w x) ^ 2
  let d1vw := ∫ x, partialDeriv 0 v x * partialDeriv 0 w x
  let d2vw := ∫ x, partialDeriv 1 v x * partialDeriv 1 w x
  let r1v := (∫ x, (secondPartial 0 0 v x) ^ 2) - 4 * Real.pi ^ 2 * d1v
  let r2v := (∫ x, (secondPartial 1 1 v x) ^ 2) - 4 * Real.pi ^ 2 * d2v
  let r1w := (∫ x, (secondPartial 0 0 w x) ^ 2) - 4 * Real.pi ^ 2 * d1w
  let r2w := (∫ x, (secondPartial 1 1 w x) ^ 2) - 4 * Real.pi ^ 2 * d2w
  let r1vw := (∫ x, secondPartial 0 0 v x * secondPartial 0 0 w x) - 4 * Real.pi ^ 2 * d1vw
  let r2vw := (∫ x, secondPartial 1 1 v x * secondPartial 1 1 w x) - 4 * Real.pi ^ 2 * d2vw
  let mv := 2 * ∫ x, (secondPartial 0 1 v x) ^ 2
  let mw := 2 * ∫ x, (secondPartial 0 1 w x) ^ 2
  have hd1v : 0 ≤ d1v := integral_nonneg fun _ => sq_nonneg _
  have hd2v : 0 ≤ d2v := integral_nonneg fun _ => sq_nonneg _
  have hd1w : 0 ≤ d1w := integral_nonneg fun _ => sq_nonneg _
  have hd2w : 0 ≤ d2w := integral_nonneg fun _ => sq_nonneg _
  have hdeqv : d1v = d2v := integral_partialDeriv_sq_sym_eq hv hvsym 0 1
  have hdeqw : d1w = d2w := integral_partialDeriv_sq_anti2d hw hwanti
  have hdcs1 : d1vw ^ 2 ≤ d1v * d1w :=
    integral_mul_sq_le (hv.partialDeriv 0).integrable_sq (hw.partialDeriv 0).integrable_sq
      ((hv.partialDeriv 0).integrable_mul (hw.partialDeriv 0))
  have hdorth : d1vw + d2vw = 0 := by
    have := integral_sum_partialDeriv_mul_sym_anti hv hw hvsym hwanti
    simpa [Fin.sum_univ_two, d1vw, d2vw] using this
  have hr1v : 0 ≤ r1v := by simp only [r1v, d1v]; linarith [buckling_1d hv 0]
  have hr2v : 0 ≤ r2v := by simp only [r2v, d2v]; linarith [buckling_1d hv 1]
  have hr1w : 0 ≤ r1w := by simp only [r1w, d1w]; linarith [buckling_1d hw 0]
  have hr2w : 0 ≤ r2w := by simp only [r2w, d2w]; linarith [buckling_1d hw 1]
  have hreqv : r1v = r2v := by
    simp only [r1v, r2v]
    rw [integral_secondPartial_diag_sq_sym_eq hv hvsym 0 1, hdeqv]
  have hrcs_gen : ∀ j : Fin 2,
      ((∫ x, secondPartial j j v x * secondPartial j j w x) -
        4 * Real.pi ^ 2 * (∫ x, partialDeriv j v x * partialDeriv j w x)) ^ 2 ≤
      ((∫ x, (secondPartial j j v x) ^ 2) - 4 * Real.pi ^ 2 * (∫ x, (partialDeriv j v x) ^ 2)) *
      ((∫ x, (secondPartial j j w x) ^ 2) - 4 * Real.pi ^ 2 * (∫ x, (partialDeriv j w x) ^ 2)) := by
    intro j
    refine sq_le_mul_of_quad_nonneg (by linarith [buckling_1d hw j]) fun t => ?_
    let f : (Fin 2 → ℝ) → ℝ := fun x => v x + t * w x
    have hf : IsTestFun (unitCube 2) f := hv.add (hw.smul t)
    have hbk := buckling_1d hf j
    have hf_pd : ∀ x, partialDeriv j f x = partialDeriv j v x + t * partialDeriv j w x := fun x => by
      change partialDeriv j (fun y => v y + t * w y) x = _
      rw [partialDeriv_add j hv.differentiable (hw.smul t).differentiable x,
        partialDeriv_smul j t hw.differentiable x]
    have hf_sp : ∀ x, secondPartial j j f x = secondPartial j j v x + t * secondPartial j j w x := fun x => by
      change secondPartial j j (fun y => v y + t * w y) x = _
      rw [secondPartial_add j j hv.contDiff (hw.smul t).contDiff x,
        secondPartial_smul j j t hw.contDiff x]
    have hf_pd_sq : ∫ x, (partialDeriv j f x) ^ 2 =
        (∫ x, (partialDeriv j v x) ^ 2) +
          2 * t * (∫ x, partialDeriv j v x * partialDeriv j w x) +
          t ^ 2 * (∫ x, (partialDeriv j w x) ^ 2) := by
      simp_rw [hf_pd]
      exact integral_sq_add_mul (hv.partialDeriv j) (hw.partialDeriv j) t
    have hf_sp_sq : ∫ x, (secondPartial j j f x) ^ 2 =
        (∫ x, (secondPartial j j v x) ^ 2) +
          2 * t * (∫ x, secondPartial j j v x * secondPartial j j w x) +
          t ^ 2 * (∫ x, (secondPartial j j w x) ^ 2) := by
      simp_rw [hf_sp]
      exact integral_sq_add_mul (hv.secondPartial j j) (hw.secondPartial j j) t
    rw [hf_pd_sq, hf_sp_sq] at hbk
    linarith
  have hrorth : r1vw + r2vw = 0 := by
    have hdiag := integral_sum_secondPartial_diag_mul_sym_anti hv hw hvsym hwanti
    simp only [Fin.sum_univ_two] at hdiag
    have hd4 : 4 * Real.pi ^ 2 * d1vw + 4 * Real.pi ^ 2 * d2vw = 0 := by
      calc 4 * Real.pi ^ 2 * d1vw + 4 * Real.pi ^ 2 * d2vw
          = 4 * Real.pi ^ 2 * (d1vw + d2vw) := by ring
        _ = 0 := by rw [hdorth, mul_zero]
    simp only [r1vw, r2vw]
    linarith [hdiag, hd4]
  have hmv : Real.pi ^ 2 * (d1v + d2v) ≤ mv := by
    have h1 := poincare_mixed_sq hv (1 : Fin 2) (0 : Fin 2)
    have h2 := poincare_mixed_sq hv (0 : Fin 2) (1 : Fin 2)
    have hcomm : (fun x => (secondPartial 1 0 v x) ^ 2) = fun x => (secondPartial 0 1 v x) ^ 2 :=
      funext fun x => by rw [secondPartial_comm hv.contDiff 1 0 x]
    rw [hcomm] at h1
    simp only [mv, d1v, d2v]; linarith
  have hmw : Real.pi ^ 2 * (d1w + d2w) ≤ mw := by
    have h1 := poincare_mixed_sq hw (1 : Fin 2) (0 : Fin 2)
    have h2 := poincare_mixed_sq hw (0 : Fin 2) (1 : Fin 2)
    have hcomm : (fun x => (secondPartial 1 0 w x) ^ 2) = fun x => (secondPartial 0 1 w x) ^ 2 :=
      funext fun x => by rw [secondPartial_comm hw.contDiff 1 0 x]
    rw [hcomm] at h1
    simp only [mw, d1w, d2w]; linarith
  have hQ₀v : clampedBuckling2D 1 1 * (d1v + d2v) ≤ (r1v + r2v) + 4 * Real.pi ^ 2 * (d1v + d2v) + mv := by
    have hlap : ∫ x, (laplacian v x) ^ 2 = (r1v + r2v) + 4 * Real.pi ^ 2 * (d1v + d2v) + mv := by
      rw [integral_laplacian_sq hv]
      simp only [Fin.sum_univ_two]
      have hcomm : (fun x => (secondPartial 1 0 v x) ^ 2) = fun x => (secondPartial 0 1 v x) ^ 2 :=
        funext fun x => by rw [secondPartial_comm hv.contDiff 1 0 x]
      rw [hcomm]
      simp only [r1v, r2v, mv, d1v, d2v]; ring
    have hgrad : ∫ x, gradSq v x = d1v + d2v := by
      simp only [gradSq, Fin.sum_univ_two, d1v, d2v]
      exact integral_add (f := fun x => (partialDeriv 0 v x) ^ 2)
        (g := fun x => (partialDeriv 1 v x) ^ 2)
        (hv.partialDeriv 0).integrable_sq (hv.partialDeriv 1).integrable_sq
    rw [← hlap, ← hgrad]
    by_cases h0 : ∫ x, gradSq v x = 0
    · rw [h0, mul_zero]; exact integral_nonneg fun _ => sq_nonneg _
    · have hpos : 0 < ∫ x, gradSq v x := by
        have hnn : 0 ≤ ∫ x, gradSq v x := by rw [hgrad]; linarith
        exact lt_of_le_of_ne hnn (Ne.symm h0)
      have hle := clampedBucklingEigenvalue_le_of_unitCube hv hpos
      rw [← clampedBuckling2D_unit_eq] at hle
      exact (le_div_iff₀ hpos).mp hle
  have hgapw : 6 * Real.pi ^ 2 * (d1w + d2w) ≤ r1w + r2w := by
    have hgap := anti2d_buckling_gap hw hweven hwanti
    simp only [r1w, r2w, d1w, d2w]; linarith
  have halg := buckling2d_unit_area_algebra s (clampedBuckling2D 1 1)
    d1v d2v d1w d2w d1vw d2vw r1v r2v r1w r2w r1vw r2vw mv mw
    hs1 hs_le clampedBuckling2D_unit_ge clampedBuckling2D_unit_le
    hd1v hd2v hd1w hd2w hdeqv hdeqw hdcs1 hdorth
    hr1v hr2v hr1w hr2w hreqv (hrcs_gen 0) (hrcs_gen 1) hrorth hmv hmw hQ₀v hgapw
  have hu_eq : u = fun x => v x + w x := funext fun x => (symPart_add_antiPart u x).symm
  have hpd_split : ∀ i : Fin 2, ∫ x, (partialDeriv i u x) ^ 2 =
      (∫ x, (partialDeriv i v x) ^ 2) +
        2 * (∫ x, partialDeriv i v x * partialDeriv i w x) +
        (∫ x, (partialDeriv i w x) ^ 2) := by
    intro i
    have h1 : ∀ x, partialDeriv i u x = partialDeriv i v x + partialDeriv i w x := fun x => by
      rw [hu_eq, partialDeriv_add i hv.differentiable hw.differentiable x]
    simp_rw [h1]
    exact integral_sq_add (hv.partialDeriv i) (hw.partialDeriv i)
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
  have hlhs_eq :
      s⁻¹ * (∫ x, (partialDeriv 0 u x) ^ 2) + s * (∫ x, (partialDeriv 1 u x) ^ 2) =
      s⁻¹ * (d1v + 2 * d1vw + d1w) + s * (d2v + 2 * d2vw + d2w) := by
    rw [hpd_split 0, hpd_split 1]
  have hrhs_eq :
      (s ^ 2)⁻¹ * (∫ x, (secondPartial 0 0 u x) ^ 2) +
        s ^ 2 * (∫ x, (secondPartial 1 1 u x) ^ 2) +
        2 * (∫ x, (secondPartial 0 1 u x) ^ 2) =
      (s ^ 2)⁻¹ * (r1v + 2 * r1vw + r1w) + s ^ 2 * (r2v + 2 * r2vw + r2w) +
        4 * Real.pi ^ 2 * ((s ^ 2)⁻¹ * (d1v + 2 * d1vw + d1w) + s ^ 2 * (d2v + 2 * d2vw + d2w)) +
        (mv + mw) := by
    rw [hsp_split 0 0, hsp_split 1 1, hsp_split 0 1, hcross01]
    simp only [r1v, r2v, r1w, r2w, r1vw, r2vw, mv, mw, d1v, d2v, d1w, d2w, d1vw, d2vw]
    ring
  rw [hlhs_eq, hrhs_eq]
  exact halg

lemma buckling2d_unit_area_stability_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = 1) (hba : b ≤ a) :
    clampedBuckling2D 1 1 + (1 / 12 : ℝ) * Real.pi ^ 2 * ((a ^ 2)⁻¹ + (b ^ 2)⁻¹ - 2) ≤
      clampedBuckling2D a b := by
  let s : ℝ := a ^ 2
  have hs1 : 1 ≤ s := by
    have ha1 : 1 ≤ a := by nlinarith
    simp only [s]; nlinarith
  have hs_pos : 0 < s := by linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hb2_inv : (b ^ 2)⁻¹ = s := by
    have h2 : a ^ 2 * b ^ 2 = 1 := by rw [← mul_pow, hab, one_pow]
    simp only [s]; field_simp [ne_of_gt ha, ne_of_gt hb]; linarith
  have ha2_inv : (a ^ 2)⁻¹ = s⁻¹ := rfl
  have hab_vec : ∀ i : Fin 2, 0 < (![a, b] : Fin 2 → ℝ) i := by
    intro i; match i with | 0 => exact ha | 1 => exact hb
  change clampedBuckling2D 1 1 + (1 / 12 : ℝ) * Real.pi ^ 2 * ((a ^ 2)⁻¹ + (b ^ 2)⁻¹ - 2) ≤
    clampedBucklingEigenvalue ![a, b]
  refine le_csInf (clampedBucklingEigenvalue_set_nonempty hab_vec) ?_
  rintro r ⟨u, hu, hpos, rfl⟩
  rw [hu.integral_gradSq_on_eq (measurableSet_openBox _)] at hpos
  rw [hu.integral_laplacian_sq_on_eq (measurableSet_openBox _),
    hu.integral_gradSq_on_eq (measurableSet_openBox _)]
  rw [le_div_iff₀ hpos]
  let U := rescaleTestFun ![a, b] u
  have hU : IsTestFun (unitCube 2) U := hu.rescale hab_vec
  have hdet : ∏ i : Fin 2, (![a, b] : Fin 2 → ℝ) i = 1 := by
    rw [Fin.prod_univ_two]; exact hab
  have hden_eq : ∫ x, gradSq u x =
      s⁻¹ * (∫ x, (partialDeriv 0 U x) ^ 2) + s * (∫ x, (partialDeriv 1 U x) ^ 2) := by
    rw [integral_gradSq_unscaled hab_vec hu, hdet, one_mul]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ha2_inv, hb2_inv]
    rfl
  have hnum_eq : ∫ x, (laplacian u x) ^ 2 =
      (s ^ 2)⁻¹ * (∫ x, (secondPartial 0 0 U x) ^ 2) +
        s ^ 2 * (∫ x, (secondPartial 1 1 U x) ^ 2) +
        2 * (∫ x, (secondPartial 0 1 U x) ^ 2) := by
    rw [integral_laplacian_sq_unscaled hab_vec hu, hdet, one_mul]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcomm : (fun x => (secondPartial 1 0 U x) ^ 2) = fun x => (secondPartial 0 1 U x) ^ 2 :=
      funext fun x => by rw [secondPartial_comm hU.contDiff 1 0 x]
    rw [hcomm]
    have h1 : (a ^ 2)⁻¹ * (a ^ 2)⁻¹ = (s ^ 2)⁻¹ := by
      simp only [s]; rw [← mul_inv, show a ^ 2 * a ^ 2 = (a ^ 2) ^ 2 by ring]
    have h2 : (b ^ 2)⁻¹ * (b ^ 2)⁻¹ = s ^ 2 := by rw [hb2_inv]; ring
    have h3 : (a ^ 2)⁻¹ * (b ^ 2)⁻¹ = 1 := by rw [ha2_inv, hb2_inv, inv_mul_cancel₀ hs_ne]
    have h4 : (b ^ 2)⁻¹ * (a ^ 2)⁻¹ = 1 := by rw [mul_comm, h3]
    change (a ^ 2)⁻¹ * (a ^ 2)⁻¹ * (∫ x, (secondPartial 0 0 U x) ^ 2) +
        (a ^ 2)⁻¹ * (b ^ 2)⁻¹ * (∫ x, (secondPartial 0 1 U x) ^ 2) +
        ((b ^ 2)⁻¹ * (a ^ 2)⁻¹ * (∫ x, (secondPartial 0 1 U x) ^ 2) +
        (b ^ 2)⁻¹ * (b ^ 2)⁻¹ * (∫ x, (secondPartial 1 1 U x) ^ 2)) = _
    rw [h1, h2, h3, h4]
    ring
  have hcoeff_eq : clampedBuckling2D 1 1 + (1 / 12 : ℝ) * Real.pi ^ 2 * ((a ^ 2)⁻¹ + (b ^ 2)⁻¹ - 2) =
      clampedBuckling2D 1 1 + (1 / 6 : ℝ) * Real.pi ^ 2 * ((s + s⁻¹) / 2 - 1) := by
    rw [ha2_inv, hb2_inv]; ring
  rw [hden_eq, hnum_eq, hcoeff_eq]
  by_cases hbig : 7 / 5 ≤ s
  · exact buckling2d_sector_large hbig hU
  · have hs_le : s ≤ 7 / 5 := le_of_not_ge hbig
    let Ue := evenPart 0 U
    let Uo := oddPart 0 U
    have hUe : IsTestFun (unitCube 2) Ue := hU.evenPart 0
    have hUo : IsTestFun (unitCube 2) Uo := hU.oddPart 0
    let Uee := evenPart 1 Ue
    let Ueo := oddPart 1 Ue
    have hUee : IsTestFun (unitCube 2) Uee := hUe.evenPart 1
    have hUeo : IsTestFun (unitCube 2) Ueo := hUe.oddPart 1
    have hpd_split : ∀ i : Fin 2, ∫ x, (partialDeriv i U x) ^ 2 =
        (∫ x, (partialDeriv i Uee x) ^ 2) + (∫ x, (partialDeriv i Ueo x) ^ 2) +
          (∫ x, (partialDeriv i Uo x) ^ 2) := fun i => by
      rw [integral_partialDeriv_sq_even_odd_split 0 i hU,
        integral_partialDeriv_sq_even_odd_split 1 i hUe]
    have hsp_split : ∀ i j : Fin 2, ∫ x, (secondPartial i j U x) ^ 2 =
        (∫ x, (secondPartial i j Uee x) ^ 2) + (∫ x, (secondPartial i j Ueo x) ^ 2) +
          (∫ x, (secondPartial i j Uo x) ^ 2) := fun i j => by
      rw [integral_secondPartial_sq_even_odd_split 0 i j hU,
        integral_secondPartial_sq_even_odd_split 1 i j hUe]
    have hbd_ee := buckling2d_sector_even hs1 hs_le hUee (fun j x => by
      match j with
      | 0 => exact reflectFun_evenPart_other (reflectFun_evenPart 0 U) x
      | 1 => exact reflectFun_evenPart 1 Ue x)
    have hbd_eo := buckling2d_sector_odd1 hs1 hs_le hUeo (reflectFun_oddPart 1 Ue)
    have hbd_o := buckling2d_sector_odd0 hs1 hs_le hUo (reflectFun_oddPart 0 U)
    rw [hpd_split 0, hpd_split 1, hsp_split 0 0, hsp_split 1 1, hsp_split 0 1]
    linarith

lemma buckling2d_unit_area_stability {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1) :
    clampedBuckling2D 1 1 + (1 / 12 : ℝ) * Real.pi ^ 2 * ((a ^ 2)⁻¹ + (b ^ 2)⁻¹ - 2) ≤
      clampedBuckling2D a b := by
  rcases le_total b a with hba | hab'
  · exact buckling2d_unit_area_stability_ge ha hb hab hba
  · rw [clampedBuckling2D_comm a b, add_comm ((a ^ 2)⁻¹)]
    exact buckling2d_unit_area_stability_ge hb ha (by linarith) hab'

theorem clampedBuckling2D_isochoric_stability : ClampedBuckling2DIsochoricStability := by
  intro a b ha hb
  let g : ℝ := Real.sqrt (a * b)
  have hg : 0 < g := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hg_sq : g ^ 2 = a * b := Real.sq_sqrt (le_of_lt (mul_pos ha hb))
  let a' : ℝ := a / g
  let b' : ℝ := b / g
  have ha' : 0 < a' := div_pos ha hg
  have hb' : 0 < b' := div_pos hb hg
  have hab' : a' * b' = 1 := by
    simp only [a', b']
    field_simp [ne_of_gt hg]
    linarith [hg_sq]
  have hscale_ab : clampedBuckling2D a b = (g ^ 2)⁻¹ * clampedBuckling2D a' b' := by
    have hvec : (![a, b] : Fin 2 → ℝ) = fun i => g * (![a', b'] : Fin 2 → ℝ) i := by
      ext i; match i with
      | 0 => simp [a', mul_div_cancel₀ a (ne_of_gt hg)]
      | 1 => simp [b', mul_div_cancel₀ b (ne_of_gt hg)]
    unfold clampedBuckling2D
    rw [hvec, clampedBucklingEigenvalue_scale
      (fun i => by match i with | 0 => exact ha' | 1 => exact hb') hg]
  have hscale_gg : clampedBuckling2D g g = (g ^ 2)⁻¹ * clampedBuckling2D 1 1 := by
    have hvec : (![g, g] : Fin 2 → ℝ) = fun i => g * (![1, 1] : Fin 2 → ℝ) i := by
      ext i; match i with | 0 => simp | 1 => simp
    unfold clampedBuckling2D
    rw [hvec, clampedBucklingEigenvalue_scale
      (fun i => by match i with | 0 => exact zero_lt_one | 1 => exact zero_lt_one) hg]
  have hgap_eq : (a ^ 2)⁻¹ + (b ^ 2)⁻¹ - 2 * (a * b)⁻¹ =
      (g ^ 2)⁻¹ * ((a' ^ 2)⁻¹ + (b' ^ 2)⁻¹ - 2) := by
    simp only [a', b', ← hg_sq]
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hg]
  rw [hscale_ab, hscale_gg, hgap_eq]
  have hunit := buckling2d_unit_area_stability ha' hb' hab'
  have hmul := mul_le_mul_of_nonneg_left hunit (inv_nonneg.mpr (sq_nonneg g))
  linarith

theorem clampedBuckling2D_isochoric : ClampedBuckling2DIsochoric := by
  intro a b ha hb
  have hstab := clampedBuckling2D_isochoric_stability a b ha hb
  have hsq_id : (a ^ 2)⁻¹ + (b ^ 2)⁻¹ - 2 * (a * b)⁻¹ = (a⁻¹ - b⁻¹) ^ 2 := by
    field_simp [ne_of_gt ha, ne_of_gt hb]; ring
  have hgap_nn : 0 ≤ (1 / 12 : ℝ) * Real.pi ^ 2 * ((a ^ 2)⁻¹ + (b ^ 2)⁻¹ - 2 * (a * b)⁻¹) := by
    rw [hsq_id]; positivity
  refine ⟨by linarith, ⟨fun heq => ?_, fun hab => ?_⟩⟩
  · have hzero : (a⁻¹ - b⁻¹) ^ 2 = 0 := by
      have hle : (1 / 12 : ℝ) * Real.pi ^ 2 * (a⁻¹ - b⁻¹) ^ 2 ≤ 0 := by
        rw [← hsq_id]; linarith
      have hpos : 0 < (1 / 12 : ℝ) * Real.pi ^ 2 := by positivity
      have hle0 : (a⁻¹ - b⁻¹) ^ 2 ≤ 0 := by nlinarith
      exact le_antisymm hle0 (sq_nonneg _)
    exact inv_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · subst hab
    rw [Real.sqrt_mul_self (le_of_lt ha)]

theorem clampedBuckling2D_isoperimetric : ClampedBuckling2DIsoperimetric := by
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
  have hscale_m : clampedBuckling2D m m = (m ^ 2)⁻¹ * clampedBuckling2D 1 1 := by
    have hvec : (![m, m] : Fin 2 → ℝ) = fun i => m * (![1, 1] : Fin 2 → ℝ) i := by
      ext i; match i with | 0 => simp | 1 => simp
    unfold clampedBuckling2D
    rw [hvec, clampedBucklingEigenvalue_scale
      (fun i => by match i with | 0 => exact zero_lt_one | 1 => exact zero_lt_one) hm]
  have hscale_g : clampedBuckling2D g g = (g ^ 2)⁻¹ * clampedBuckling2D 1 1 := by
    have hvec : (![g, g] : Fin 2 → ℝ) = fun i => g * (![1, 1] : Fin 2 → ℝ) i := by
      ext i; match i with | 0 => simp | 1 => simp
    unfold clampedBuckling2D
    rw [hvec, clampedBucklingEigenvalue_scale
      (fun i => by match i with | 0 => exact zero_lt_one | 1 => exact zero_lt_one) hg]
  have hL_pos : 0 < clampedBuckling2D 1 1 :=
    lt_of_lt_of_le (by positivity : 0 < 5 * Real.pi ^ 2) clampedBuckling2D_unit_ge
  have hmg_le : clampedBuckling2D m m ≤ clampedBuckling2D g g := by
    rw [hscale_m, hscale_g]
    have hpow : g ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (le_of_lt hg) hgm 2
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hg) hpow) (le_of_lt hL_pos)
  have hiso := clampedBuckling2D_isochoric a b ha hb
  refine ⟨le_trans hmg_le hiso.1, ⟨fun heq => ?_, fun hab => ?_⟩⟩
  · have hge : clampedBuckling2D a b = clampedBuckling2D g g := le_antisymm (by linarith) hiso.1
    exact hiso.2.mp hge
  · subst hab
    have hm_eq : (a + a) / 2 = a := by ring
    rw [hm_eq]

end ClampedPlate
