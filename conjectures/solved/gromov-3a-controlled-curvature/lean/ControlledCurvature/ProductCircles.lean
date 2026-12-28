module

public import ControlledCurvature.CircleMetrics
public import ControlledCurvature.TorusBound
public import ControlledCurvature.ReciprocalRadii

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

open Finset Gromov.LocalDecomp Gromov.LocalDecomp.Torus Gromov.LocalDecomp.Decomp75
open scoped CoordinateModels

variable {m : ℕ}

def repeats (m k : ℕ) : Fin m → Fin m → ℤ := fun i j => if i = j then k else 0
def circleWeights (m k : ℕ) : Fin m → ℝ := fun _ => ((k:ℝ)^2)⁻¹
def circleProduct (m k : ℕ) := circles (repeats m k) (circleWeights m k)

lemma weights_nonneg (m k : ℕ) (i : Fin m) : 0 ≤ circleWeights m k i :=
  inv_nonneg.mpr (sq_nonneg _)

lemma repeats_frequency (k : ℕ) (v : R m) (i : Fin m) :
    frequency (repeats m k) v i = v i * k := by
  simp [frequency,repeats]

lemma product_metric (m : ℕ) {k : ℕ} (hk : 0 < k) :
    waveMetric (repeats m k) (circleWeights m k) = angular m := by
  funext c x
  ext i j
  have hn : (k : ℝ) ≠ 0 := by positivity
  change waveGram (repeats m k) (circleWeights m k) i j = flatMetric m i j
  by_cases he : i = j
  · subst j
    simp [waveGram,flatMetric,repeats,circleWeights]
    field_simp
  simp [waveGram,flatMetric,repeats,circleWeights,he]

theorem product_isometry (m : ℕ) {k : ℕ} (hk : 0 < k) :
    IsometricImmersion (angular m) (standard (2*m)) (circleProduct m k) :=
  product_metric m hk ▸ circles_iso _ _ (weights_nonneg m k)

theorem product_radius (m : ℕ) {k : ℕ} (hk : 0 < k) (p : Torus m) :
    ‖circleProduct m k p‖ = Real.sqrt m / k := by
  have hs := circles_norm (repeats m k) _ (weights_nonneg m k) p
  have he : (Real.sqrt m / k)^2 = (m:ℝ) * ((k:ℝ)^2)⁻¹ := by
    rw [div_pow,Real.sq_sqrt (by positivity),div_eq_mul_inv]
  simp only [circleWeights,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have he' : ‖circleProduct m k p‖^2 = (Real.sqrt m / k)^2 := hs.trans he.symm
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp he'

theorem product_curvature (m : ℕ) {k : ℕ} (hk : 0 < k) :
    CurvatureLE (angular m) (standard (2*m)) (circleProduct m k) k := by
  rw [← product_metric m hk,circleProduct,circles_curvature _ _ (weights_nonneg m k)]
  refine ⟨by positivity,fun v => ?_⟩
  have hn : (k : ℝ) ≠ 0 := by positivity
  have h₂ (i : Fin m) : circleWeights m k i * frequency (repeats m k) v i ^ 2 = v i ^ 2 := by
    rw [circleWeights,repeats_frequency]
    field_simp
  have h₄ (i : Fin m) :
      circleWeights m k i * frequency (repeats m k) v i ^ 4 = (k:ℝ)^2 * (v i ^ 2)^2 := by
    rw [circleWeights,repeats_frequency]
    field_simp
  simp only [h₂,h₄,← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg fun i _ => sq_nonneg (v i))
    (sq_nonneg _)

theorem flat_product_family (hm : 0 < m) :
    Family (angular m) (standard (2*m)) (fun _ => 0) (Real.sqrt m) (fun _ => True) := by
  let k := fun i : ℕ => ⌈Real.sqrt m * i⌉₊
  have hp (i : ℕ) (hi : 0 < i) : 0 < k i := Nat.ceil_pos.mpr (by positivity)
  apply family_iff_reciprocal.mpr
  refine ⟨fun i => circleProduct m (k i),?_,?_⟩
  · intro i hi
    refine ⟨product_isometry m (hp i hi),?_,trivial⟩
    intro p
    rw [edist_dist,dist_zero_right,product_radius m (hp i hi)]
    apply ENNReal.ofReal_le_ofReal
    have hi' : (0:ℝ) < i := by positivity
    have hk : (0:ℝ) < k i := by exact_mod_cast hp i hi
    rw [div_le_iff₀ hk,← div_eq_inv_mul,le_div_iff₀ hi']
    exact Nat.le_ceil _
  intro ε he
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ε⁻¹)] with i hi hu
  apply (product_curvature m (hp i hi)).mono
  have hi' : 1 < (i:ℝ) * ε := (inv_lt_iff_one_lt_mul₀ he).mp hu
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt m * (i:ℝ))).le.trans (by linarith)

theorem flat_torus_iff {C : ℝ} :
    Approximation (angular 2) (standard 4) (fun _ => 0) C ↔ Real.sqrt 2 ≤ C := by
  refine ⟨family_lower,fun hc => ?_⟩
  have hc' : Real.sqrt (2:ℕ) ≤ C := by simpa using hc
  obtain ⟨f,hm,hk⟩ := (flat_product_family (m := 2) (by decide)).mono hc'
  exact ⟨f,fun δ hd => ⟨(hm δ hd).1,(hm δ hd).2.1,fun h => False.elim
    ((by decide : ¬ (Gromov.slots 2 + 2 ≤ 4)) h)⟩,hk⟩

end Gromov.Controlled
end
