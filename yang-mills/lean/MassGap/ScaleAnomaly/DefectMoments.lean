module

public import MassGap.ScaleAnomaly.RoughClusters
public import MassGap.ScaleAnomaly.BareWilsonUV

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open Filter MeasureTheory Topology
open YMMassGap YMMassGap.Strings YMMassGap.PlaquetteDecay
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift

namespace YMMassGap.ScaleAnomaly

section OnePlaquette

lemma integrable_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma continuous_integral_right {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {F : X → Y → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun x => ∫ y, F x y ∂ν := by
  have h : Continuous fun x => ∫ y in Set.univ, F x y ∂ν :=
    continuous_parametric_integral_of_continuous (f := F) hF isCompact_univ
  rwa [Measure.restrict_univ] at h

lemma c0_shifted (r : ℝ) (hr : 0 < r) :
    c0 r * (r * √r) = Real.exp r * ((2 / Real.pi) *
      ∫ u in (0 : ℝ)..2 * r, √(u * (2 - u / r)) * Real.exp (-u)) := by
  have hsr : √r * √r = r := Real.mul_self_sqrt hr.le
  have hs0 : 0 < √r := Real.sqrt_pos.mpr hr
  have h1 : c0 r = (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * Real.exp (r * x) :=
    integral_su2Haar_normTrace_eq (f := fun x => Real.exp (r * x)) (by fun_prop)
  have h2 := intervalIntegral.integral_comp_sub_div (a := 0) (b := 2 * r)
    (fun x => √(1 - x ^ 2) * Real.exp (r * x)) hr.ne' 1
  rw [show (1 : ℝ) - 2 * r / r = -1 by field_simp; ring, zero_div, sub_zero, smul_eq_mul] at h2
  have h3 : ∫ u in (0 : ℝ)..2 * r, √(1 - (1 - u / r) ^ 2) * Real.exp (r * (1 - u / r)) =
      Real.exp r / √r * ∫ u in (0 : ℝ)..2 * r, √(u * (2 - u / r)) * Real.exp (-u) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext u
    rw [show 1 - (1 - u / r) ^ 2 = u * (2 - u / r) / r by field_simp; ring, Real.sqrt_div' _ hr.le,
      show r * (1 - u / r) = r + -u by field_simp; ring, Real.exp_add]
    ring
  rw [h3] at h2
  have h4 : (∫ x in (-1 : ℝ)..1, √(1 - x ^ 2) * Real.exp (r * x)) =
      Real.exp r / (r * √r) * ∫ u in (0 : ℝ)..2 * r, √(u * (2 - u / r)) * Real.exp (-u) := by
    rw [eq_comm, ← mul_right_inj' hr.ne', ← h2]
    field_simp
  rw [h1, h4]
  field_simp

theorem c0_scaling {α M : ℝ} (hα : 0 < α) (hM : α ≤ M) :
    c0 α * (α * √α) * Real.exp M ≤ c0 M * (M * √M) * Real.exp α := by
  have hM0 : 0 < M := lt_of_lt_of_le hα hM
  rw [c0_shifted α hα, c0_shifted M hM0]
  have hcont : ∀ r : ℝ, Continuous fun u : ℝ => √(u * (2 - u / r)) * Real.exp (-u) := fun r => by fun_prop
  have h1 : ∫ u in (0 : ℝ)..2 * α, √(u * (2 - u / α)) * Real.exp (-u) ≤
      ∫ u in (0 : ℝ)..2 * M, √(u * (2 - u / M)) * Real.exp (-u) := by
    refine (intervalIntegral.integral_mono_on (by linarith) ((hcont α).intervalIntegrable _ _)
      ((hcont M).intervalIntegrable _ _) fun u hu => ?_).trans ?_
    · refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_left hu.1 hα hM) _) hu.1
    · exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
        (ae_of_all _ fun u => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) ((hcont M).intervalIntegrable _ _)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.exp α * Real.exp M * (2 / Real.pi))
  nlinarith [h2]

lemma c0_exp_antitone {R M : ℝ} (h : R ≤ M) : c0 M * Real.exp R ≤ c0 R * Real.exp M := by
  unfold c0
  rw [← integral_mul_const, ← integral_mul_const]
  refine integral_mono (integrable_of_continuous ?_) (integrable_of_continuous ?_) fun g => ?_
  · exact (Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace)).mul continuous_const
  · exact (Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace)).mul continuous_const
  · change Real.exp _ * Real.exp _ ≤ Real.exp _ * Real.exp _
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [(abs_le.mp (SU2.abs_normTrace_le_one g)).2]

def pull (α β s : ℝ) : ℝ := √(α ^ 2 + β ^ 2 + 2 * α * β * s)

lemma integral_two_pulls (α β : ℝ) (W : SU2) :
    ∫ k : SU2, Real.exp (α * SU2.normTrace k + β * SU2.normTrace (k * W)) ∂su2Haar =
      c0 (pull α β (SU2.normTrace W)) := by
  set s := SU2.normTrace W
  let v : Fin 4 → ℝ := fun c => α * (1 : SU2).1 c + β * (W⁻¹).1 c
  have hone : (1 : SU2).1 0 = 1 ∧ (1 : SU2).1 1 = 0 ∧ (1 : SU2).1 2 = 0 ∧ (1 : SU2).1 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hW0 : (W⁻¹).1 0 = s := SU2.normTrace_inv W
  have hunit : (W⁻¹).1 0 ^ 2 + (W⁻¹).1 1 ^ 2 + (W⁻¹).1 2 ^ 2 + (W⁻¹).1 3 ^ 2 = 1 := (W⁻¹).2
  have hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = α ^ 2 + β ^ 2 + 2 * α * β * s := by
    simp only [v, hone.1, hone.2.1, hone.2.2.1, hone.2.2.2, hW0]
    rw [hW0] at hunit
    linear_combination β ^ 2 * hunit
  have hnn : 0 ≤ α ^ 2 + β ^ 2 + 2 * α * β * s := hv ▸ by positivity
  have hdot : ∀ k : SU2, α * SU2.normTrace k + β * SU2.normTrace (k * W) =
      k.1 0 * v 0 + k.1 1 * v 1 + k.1 2 * v 2 + k.1 3 * v 3 := fun k => by
    have h1 : SU2.normTrace (k * W) = SU2.inner k W⁻¹ := by rw [← SU2.normTrace_mul_inv, inv_inv]
    rw [h1]
    simp only [SU2.inner, v, hone.1, hone.2.1, hone.2.2.1, hone.2.2.2, SU2.normTrace]
    ring
  simp_rw [hdot]
  rcases (Real.sqrt_nonneg (α ^ 2 + β ^ 2 + 2 * α * β * s)).eq_or_lt with h0 | hpos
  · have h1 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0 := by
      rw [hv]; exact (Real.sqrt_eq_zero hnn).mp h0.symm
    have h2 : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    unfold c0 pull
    rw [← h0]
    simp [h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]
  · set R := √(α ^ 2 + β ^ 2 + 2 * α * β * s)
    have hR2 : R ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by rw [hv]; exact Real.sq_sqrt hnn
    let h : SU2 := ⟨fun c => v c / R, by field_simp; linarith⟩
    have hk : ∀ k : SU2, k.1 0 * v 0 + k.1 1 * v 1 + k.1 2 * v 2 + k.1 3 * v 3 =
        R * SU2.normTrace (k * h⁻¹) := fun k => by
      rw [SU2.normTrace_mul_inv]
      simp only [SU2.inner, h]
      field_simp
    simp_rw [hk]
    exact integral_su2Haar_mul_right h⁻¹ fun u => Real.exp (R * SU2.normTrace u)

lemma integral_pull_class (α β : ℝ) (W : SU2) :
    ∫ k : SU2, Real.exp (α * SU2.normTrace k) *
        classFn β (Real.arccos (SU2.normTrace k)) (SU2.normTrace W) ∂su2Haar =
      c0 (pull α β (SU2.normTrace W)) := by
  simp_rw [← class_integral_conj β _ W, ← integral_const_mul, ← Real.exp_add]
  have hc : Continuous (Function.uncurry fun k h : SU2 =>
      Real.exp (α * SU2.normTrace k + β * SU2.normTrace (h * k * h⁻¹ * W))) :=
    Real.continuous_exp.comp ((continuous_const.mul (SU2.continuous_normTrace.comp continuous_fst)).add
      (continuous_const.mul (SU2.continuous_normTrace.comp
        (((continuous_snd.mul continuous_fst).mul continuous_snd.inv).mul continuous_const))))
  rw [integral_integral_swap_of_hasCompactSupport hc (HasCompactSupport.of_compactSpace _)]
  have hin : ∀ h : SU2, ∫ k : SU2, Real.exp (α * SU2.normTrace k +
      β * SU2.normTrace (h * k * h⁻¹ * W)) ∂su2Haar = c0 (pull α β (SU2.normTrace W)) := fun h => by
    have h1 := integral_two_pulls α β (h⁻¹ * W * h)
    rw [show SU2.normTrace (h⁻¹ * W * h) = SU2.normTrace W by
      rw [SU2.normTrace_mul_comm]; congr 1; group] at h1
    rw [← h1]
    congr 1; funext k
    congr 3
    rw [show h * k * h⁻¹ * W = h * (k * h⁻¹ * W) by group, SU2.normTrace_mul_comm h]
    congr 1; group
  simp_rw [hin]
  simp

def tiltCost (α β : ℝ) : ℝ := (α + β) * √(α + β) / (α * √α)

lemma tiltCost_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) : 0 < tiltCost α β := by
  unfold tiltCost
  have : 0 < α + β := by linarith
  positivity

lemma exp_defect_le {α β s : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (h0 : -1 ≤ s) (h1 : s ≤ 1) :
    Real.exp ((β - α) * (1 - s)) ≤
      tiltCost α β * (Real.exp (-(β * s)) * (c0 (pull α β s) / c0 α)) := by
  have hM : 0 < α + β := by linarith
  have hR : β + α * s ≤ pull α β s := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [mul_nonneg (sq_nonneg α) (by nlinarith : 0 ≤ 1 - s ^ 2)]
  have hRM : pull α β s ≤ α + β := by
    refine Real.sqrt_le_iff.mpr ⟨hM.le, ?_⟩
    nlinarith [mul_nonneg (mul_nonneg hα.le hβ) (by linarith : 0 ≤ 1 - s)]
  set R := pull α β s
  have hs1 : 0 < α * √α := by positivity
  have h2 := c0_scaling hα (by linarith : α ≤ α + β)
  have h3 := c0_exp_antitone hRM
  have h4 : c0 α * (α * √α) * Real.exp R ≤ (α + β) * √(α + β) * Real.exp α * c0 R := by
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (α + β))
    calc c0 α * (α * √α) * Real.exp R * Real.exp (α + β)
        = c0 α * (α * √α) * Real.exp (α + β) * Real.exp R := by ring
      _ ≤ c0 (α + β) * ((α + β) * √(α + β)) * Real.exp α * Real.exp R :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (α + β) * √(α + β) * Real.exp α * (c0 (α + β) * Real.exp R) := by ring
      _ ≤ (α + β) * √(α + β) * Real.exp α * (c0 R * Real.exp (α + β)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have h5 : Real.exp ((β - α) * (1 - s)) ≤ Real.exp (-(β * s)) * Real.exp (R - α) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  refine h5.trans ?_
  rw [show tiltCost α β * (Real.exp (-(β * s)) * (c0 R / c0 α)) =
    Real.exp (-(β * s)) * (tiltCost α β * (c0 R / c0 α)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Real.exp_sub]
  unfold tiltCost
  rw [div_mul_div_comm, div_le_div_iff₀ (Real.exp_pos _) (mul_pos hs1 (c0_pos _))]
  linarith

end OnePlaquette

section WilsonMoments

lemma integral_piHaar_prod {J : Type*} [Fintype J] (f : J → SU2 → ℝ) :
    ∫ V : J → SU2, ∏ j, f j (V j) ∂piHaar J = ∏ j, ∫ v, f j v ∂su2Haar :=
  integral_linkFactor id Function.injective_id f

variable (K : ℕ) (hK : 2 ≤ K) [NeZero (2 * K)] {β : ℝ} (hβ : 0 ≤ β)

lemma exists_plaqTrace_eq {L T : ℕ} [NeZero L] [NeZero T] (a : Plaq4 L T) (U : Config4 L T) :
    ∃ W : SU2, plaqTrace a U = SU2.normTrace W := by
  obtain ⟨x, e⟩ := a
  induction e using planeIdx_cases with
  | _ μ ν h => exact ⟨_, plaqTrace_plane x h U⟩

lemma continuous_classAngle {X : Type*} [TopologicalSpace X] {s : X → ℝ} {k : X → SU2} (β : ℝ)
    (hs : Continuous s) (hk : Continuous k) :
    Continuous fun x => classFn β (Real.arccos (SU2.normTrace (k x))) (s x) := by
  have hφ : Continuous fun x => Real.arccos (SU2.normTrace (k x)) :=
    Real.continuous_arccos.comp (SU2.continuous_normTrace.comp hk)
  exact (Real.continuous_exp.comp ((continuous_const.mul (Real.continuous_cos.comp hφ)).mul hs)).mul
    (continuous_shc.comp ((continuous_const.mul (Real.continuous_sin.comp hφ)).mul
      (continuous_const.sub (hs.pow 2)).sqrt))

include hK hβ in
theorem wilson4D_pull_moment (α : ℝ) (A : Finset (Plaq4 (2 * K) (2 * K))) :
    ∫ U, ∏ a ∈ A, (Real.exp (-(β * plaqTrace a U)) * (c0 (pull α β (plaqTrace a U)) / c0 α))
      ∂wilsonMeasure4 (2 * K) (2 * K) β ≤ 1 := by
  classical
  let P := wilsonMeasure4 (2 * K) (2 * K) β
  let w : SU2 → ℝ := fun k => Real.exp (α * SU2.normTrace k) / c0 α
  have hw0 : ∀ k, 0 ≤ w k := fun k => (div_pos (Real.exp_pos _) (c0_pos α)).le
  have hwc : Continuous w :=
    (Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace)).div_const _
  have hw1 : ∫ k, w k ∂su2Haar = 1 := by
    simp only [w]
    rw [integral_div]
    exact div_self (c0_pos α).ne'
  let F : Config4 (2 * K) (2 * K) → (A → SU2) → ℝ := fun U k =>
    ∏ a : A, (w (k a) * classFactor β (Real.arccos (SU2.normTrace (k a))) (plaqTrace a.1 U))
  have hF : Continuous (Function.uncurry F) := by
    refine continuous_finsetProd _ fun a _ => ?_
    have hk : Continuous fun p : Config4 (2 * K) (2 * K) × (A → SU2) => p.2 a :=
      (continuous_apply a).comp continuous_snd
    have hs : Continuous fun p : Config4 (2 * K) (2 * K) × (A → SU2) => plaqTrace a.1 p.1 :=
      (continuous_plaqTrace a.1).comp continuous_fst
    exact (hwc.comp hk).mul ((Real.continuous_exp.comp (continuous_const.mul hs).neg).mul
      (continuous_classAngle β hs hk))
  have hin : ∀ U, ∫ k, F U k ∂piHaar A =
      ∏ a ∈ A, (Real.exp (-(β * plaqTrace a U)) * (c0 (pull α β (plaqTrace a U)) / c0 α)) := fun U => by
    simp only [F]
    rw [integral_piHaar_prod
      (fun (a : A) k => w k * classFactor β (Real.arccos (SU2.normTrace k)) (plaqTrace a.1 U)), ← Finset.prod_coe_sort A]
    refine Finset.prod_congr rfl fun a _ => ?_
    obtain ⟨W, hW⟩ := exists_plaqTrace_eq a.1 U
    rw [hW, ← integral_pull_class, ← integral_div, ← integral_const_mul]
    congr 1; funext k
    simp only [w, classFactor]
    ring
  have hout : ∀ k, ∫ U, F U k ∂P ≤ ∏ a : A, w (k a) := fun k => by
    have h := wilson4D_class_moment K hK hβ A
      (fun a => if h : a ∈ A then Real.arccos (SU2.normTrace (k ⟨a, h⟩)) else 0)
    rw [← integral_wilsonMeasure4] at h
    simp only [F, Finset.prod_mul_distrib]
    rw [integral_const_mul]
    refine mul_le_of_le_one_right (Finset.prod_nonneg fun a _ => hw0 _) (le_of_eq_of_le ?_ h)
    congr 1; funext U
    rw [← Finset.prod_coe_sort A]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [dite_eq_left a.2]
  simp_rw [← hin]
  rw [integral_integral_swap_of_hasCompactSupport hF (HasCompactSupport.of_compactSpace _)]
  have hc : Continuous fun k => ∫ U, F U k ∂P :=
    continuous_integral_right (F := fun k U => F U k) (hF.comp (continuous_snd.prodMk continuous_fst))
  refine (integral_mono (integrable_of_continuous hc) (integrable_of_continuous
    (continuous_finsetProd _ fun a _ => hwc.comp (continuous_apply a))) hout).trans_eq ?_
  refine (integral_piHaar_prod fun _ : A => w).trans ?_
  simp [hw1]

include hK hβ in
theorem wilson4D_defect_moment {α : ℝ} (hα : 0 < α) (A : Finset (Plaq4 (2 * K) (2 * K))) :
    ∫ U, Real.exp ((β - α) * ∑ a ∈ A, (1 - plaqTrace a U)) ∂wilsonMeasure4 (2 * K) (2 * K) β ≤
      tiltCost α β ^ A.card := by
  have hG := tiltCost_pos hα hβ
  have hc : ∀ a, Continuous fun U : Config4 (2 * K) (2 * K) => plaqTrace a U := fun a => continuous_plaqTrace a
  have hpt : ∀ U : Config4 (2 * K) (2 * K), Real.exp ((β - α) * ∑ a ∈ A, (1 - plaqTrace a U)) ≤
      tiltCost α β ^ A.card *
        ∏ a ∈ A, (Real.exp (-(β * plaqTrace a U)) * (c0 (pull α β (plaqTrace a U)) / c0 α)) := fun U => by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum]
    refine prod_le_prod_real A _ _ (fun a _ => (Real.exp_pos _).le) fun a _ => ?_
    have h := abs_le.mp (abs_plaqTrace_le_one a U)
    exact exp_defect_le hα hβ h.1 h.2
  have hc0 : Continuous c0 :=
    continuous_integral_right (F := fun (y : ℝ) (h : SU2) => Real.exp (y * SU2.normTrace h))
      (Real.continuous_exp.comp (continuous_fst.mul (SU2.continuous_normTrace.comp continuous_snd)))
  have hi1 : Continuous fun U : Config4 (2 * K) (2 * K) => Real.exp ((β - α) * ∑ a ∈ A, (1 - plaqTrace a U)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_const.sub (hc a)))
  have hi2 : Continuous fun U : Config4 (2 * K) (2 * K) =>
      ∏ a ∈ A, (Real.exp (-(β * plaqTrace a U)) * (c0 (pull α β (plaqTrace a U)) / c0 α)) :=
    continuous_finsetProd _ fun a _ => (Real.continuous_exp.comp (continuous_const.mul (hc a)).neg).mul
      ((hc0.comp (continuous_const.add (continuous_const.mul (hc a))).sqrt).div_const _)
  refine (integral_mono (integrable_of_continuous hi1) ((integrable_of_continuous hi2).const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (pow_nonneg hG.le _) (wilson4D_pull_moment K hK hβ α A)

end WilsonMoments

end YMMassGap.ScaleAnomaly
