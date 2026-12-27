module

public import MassGap.VolumeGap.TransferOperator
public import MassGap.QuantumRigidity.BlockGram
public import MassGap.QuantumRigidity.RealGram
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open MeasureTheory Matrix Finset Real
open scoped BigOperators Classical RealInnerProductSpace
open YMMassGap.VolumeGap
open Gromov.Quantum.ThermalScale

namespace YMMassGap.WilsonGramFrame

variable (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]

abbrev FeatureIdx (M : ℕ) := Σ k : Fin M, Fin k.val → CoordIdx a b c

def feature (β : ℝ) (M : ℕ) (i : FeatureIdx a b c M) : LatticeL2 a b c :=
  toLpCont (gaugeAvgMonom a b c β i.1.val i.2)
    (continuous_gaugeAvgMonom a b c β i.1.val i.2)

def frame (β : ℝ) (M : ℕ) : Submodule ℝ (LatticeL2 a b c) :=
  Submodule.span ℝ (Set.range (feature a b c β M))

instance (β : ℝ) (M : ℕ) : FiniteDimensional ℝ (frame a b c β M) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range (feature a b c β M))

theorem feature_gauge_invariant (β : ℝ) (M : ℕ) (i : FeatureIdx a b c M) :
    feature a b c β M i ∈ physSpace a b c := by
  intro h
  rw [feature, gaugeUnitary, compMeasurePreserving_toLpCont
    (continuous_gaugeAct_fixed a b c h) (measurePreserving_gaugeAct a b c h)]
  refine toLpCont_congr _ _ fun x => ?_
  unfold gaugeAvgMonom
  have hmp : MeasurePreserving (piMulEquiv (fun _ => (1 : SU2)) h)
      (gaugeHaar a b c) (gaugeHaar a b c) := measurePreserving_piHaar_mul _ _
  rw [← hmp.integral_comp' (fun g =>
    monomFn a b c β i.1.val i.2 (gaugeAct g x))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  dsimp only
  have heq : gaugeAct (piMulEquiv (fun _ => (1 : SU2)) h g) x =
      gaugeAct g (gaugeAct h x) := by
    rw [← gaugeAct_mul]
    congr 1; funext v; simp [piMulEquiv]
  rw [heq]

theorem frame_le_physSpace (β : ℝ) (M : ℕ) :
    frame a b c β M ≤ physSpace a b c := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact feature_gauge_invariant a b c β M i

theorem approx_mem_frame (β : ℝ) (M : ℕ) (f : LatticeL2 a b c) :
    wilsonApproxCLM a b c β M f ∈ frame a b c β M := by
  rw [wilsonApproxCLM_eq_sum_rankOne, clm_sum_apply]
  apply Submodule.sum_mem
  intro k hk
  rw [clm_sum_apply]
  apply Submodule.sum_mem
  intro s _
  simp only [rankOneCLM, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨⟨k, Finset.mem_range.mp hk⟩, s⟩, rfl⟩

theorem transfer_projection_error (β : ℝ) (M : ℕ) (f : LatticeL2 a b c) :
    ‖wilsonTransferCLM a b c β f -
      (frame a b c β M).starProjection (wilsonTransferCLM a b c β f)‖ ≤
      wilsonTaylorTail a b c β M * ‖f‖ := by
  let V := frame a b c β M
  let T := wilsonTransferCLM a b c β
  let A := wilsonApproxCLM a b c β M
  have ha : A f ∈ V := approx_mem_frame a b c β M f
  have hz : Vᗮ.starProjection (A f) = 0 := by
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr ha, sub_self]
  have he : T f - V.starProjection (T f) = Vᗮ.starProjection ((T - A) f) := by
    rw [← Submodule.starProjection_orthogonal_val]
    change Vᗮ.starProjection (T f) = Vᗮ.starProjection (T f - A f)
    rw [map_sub, hz, sub_zero]
  change ‖T f - V.starProjection (T f)‖ ≤ _
  rw [he]
  exact (Vᗮ.norm_starProjection_apply_le _).trans
    ((ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (wilsonApproxCLM_error a b c β M) (norm_nonneg _)))

theorem spectral_gram_retention (β : ℝ)
    (V : Submodule ℝ (LatticeL2 a b c)) [V.HasOrthogonalProjection]
    (ε : ℝ) (hε : 0 ≤ ε)
    (hproj : ∀ f : LatticeL2 a b c,
      ‖wilsonTransferCLM a b c β f - V.starProjection (wilsonTransferCLM a b c β f)‖ ≤ ε*‖f‖)
    (τ : ℝ) (hτ : 0 < τ)
    (s : Finset (EigIdx a b c β)) (hband : ∀ i ∈ s, τ ≤ eigVal a b c β i)
    (d : EigIdx a b c β → ℝ) :
    let f := ∑ i ∈ s, d i • eigVec a b c β i
    (1-(ε/τ)^2)*‖f‖^2 ≤ ‖V.starProjection f‖^2 := by
  let f := ∑ i ∈ s, d i • eigVec a b c β i
  let g := ∑ i ∈ s, (d i / eigVal a b c β i) • eigVec a b c β i
  have hTg : wilsonTransferCLM a b c β g = f := by
    dsimp [g, f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, wilsonTransferCLM_eigVec, smul_smul]
    rw [div_mul_cancel₀ _ (hτ.trans_le (hband i hi)).ne']
  have normsq (q : EigIdx a b c β → ℝ) :
      ‖∑ i ∈ s, q i • eigVec a b c β i‖ ^ 2 = ∑ i ∈ s, (q i)^2 := by
    rw [← real_inner_self_eq_norm_sq, (eigVec_orthonormal a b c β).inner_sum q q s]
    simp [pow_two]
  have hg : ‖g‖ * τ ≤ ‖f‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg f)
    rw [mul_pow, show ‖g‖ ^ 2 = ∑ i ∈ s, (d i / eigVal a b c β i)^2 from normsq _,
      show ‖f‖ ^ 2 = ∑ i ∈ s, (d i)^2 from normsq _, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have he := hτ.trans_le (hband i hi)
    have hratio : τ / eigVal a b c β i ≤ 1 := (div_le_one he).2 (hband i hi)
    have hratio0 : 0 ≤ τ / eigVal a b c β i := by positivity
    calc
      (d i / eigVal a b c β i)^2 * τ^2 =
          d i ^ 2 * (τ / eigVal a b c β i)^2 := by ring
      _ ≤ d i ^ 2 * 1 := mul_le_mul_of_nonneg_left
          (by simpa using pow_le_pow_left₀ hratio0 hratio 2) (sq_nonneg _)
      _ = _ := mul_one _
  have he := hproj g
  rw [hTg] at he
  have hl : ‖f - V.starProjection f‖ ≤ (ε / τ) * ‖f‖ := by
    refine he.trans ?_
    have hgn := (le_div_iff₀ hτ).2 hg
    calc
      _ ≤ ε * (‖f‖ / τ) :=
        mul_le_mul_of_nonneg_left hgn hε
      _ = _ := by ring
  have hpy := V.norm_sq_eq_add_norm_sq_starProjection f
  rw [Submodule.starProjection_orthogonal_val] at hpy
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
  rw [mul_pow] at hsq
  change _ ≤ ‖V.starProjection f‖ ^ 2
  nlinarith only [hpy, hsq]

theorem eigenframe_gram_retention (β : ℝ) (M : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (s : Finset (EigIdx a b c β)) (hband : ∀ i ∈ s, τ ≤ eigVal a b c β i)
    (d : EigIdx a b c β → ℝ) :
    let f := ∑ i ∈ s, d i • eigVec a b c β i
    (1 - (wilsonTaylorTail a b c β M / τ) ^ 2) * ‖f‖ ^ 2 ≤
      ‖(frame a b c β M).starProjection f‖ ^ 2 :=
  spectral_gram_retention a b c β (frame a b c β M) (wilsonTaylorTail a b c β M)
    ((abs_nonneg _).trans (wilsonKernelApprox_error a b c β M 1 1))
    (transfer_projection_error a b c β M) τ hτ s hband d


def gram (β : ℝ) (M : ℕ) : Matrix (FeatureIdx a b c M) (FeatureIdx a b c M) ℝ :=
  RealGram.G (feature a b c β M)

def response (β : ℝ) (M : ℕ) (f : LatticeL2 a b c) (i : FeatureIdx a b c M) : ℝ :=
  RealGram.response (feature a b c β M) f i

def synth (β : ℝ) (M : ℕ) (u : FeatureIdx a b c M → ℝ) :=
  RealGram.synth (feature a b c β M) u

theorem gram_inverse_exists (β : ℝ) (M : ℕ) :
    ∃ H, gram a b c β M * H * gram a b c β M = gram a b c β M :=
  RealGram.inverse_exists _

theorem response_synth (β : ℝ) (M : ℕ) (u : FeatureIdx a b c M → ℝ) :
    response a b c β M (synth a b c β M u) = (gram a b c β M) *ᵥ u :=
  RealGram.response_synth _ _

theorem gram_projection (β : ℝ) (M : ℕ) (f : LatticeL2 a b c)
    (H : Matrix (FeatureIdx a b c M) (FeatureIdx a b c M) ℝ)
    (hH : gram a b c β M * H * gram a b c β M = gram a b c β M) :
    (frame a b c β M).starProjection f =
      synth a b c β M (H *ᵥ response a b c β M f) :=
  RealGram.projection _ _ _ hH

theorem gram_projection_value (β : ℝ) (M : ℕ) (f : LatticeL2 a b c)
    (H : Matrix (FeatureIdx a b c M) (FeatureIdx a b c M) ℝ)
    (hH : gram a b c β M * H * gram a b c β M = gram a b c β M) :
    (∑ i, response a b c β M f i * (H *ᵥ response a b c β M f) i) =
      ‖(frame a b c β M).starProjection f‖ ^ 2 :=
  RealGram.projection_value _ _ _ hH

def crossGram {ι : Type*} (W Z : ι → LatticeL2 a b c) : Matrix ι ι ℝ :=
  Matrix.of fun i j => inner ℝ (W i) (Z j)

theorem exact_wilson_gram_innovation {ι : Type*} (β : ℝ) (M : ℕ)
    (W : ι → LatticeL2 a b c) :
    let T := wilsonTransferCLM a b c β
    let V := frame a b c β M
    let Z := fun i => T (T (W i))
    let P := fun i => V.starProjection (Z i)
    let R := fun i => Z i - P i
    crossGram a b c Z Z = crossGram a b c P P + crossGram a b c R R := by
  dsimp only
  let T := wilsonTransferCLM a b c β
  let V := frame a b c β M
  let Z := fun i => T (T (W i))
  let P := fun i => V.starProjection (Z i)
  let R := fun i => Z i - P i
  have hPR (i j : ι) : inner ℝ (P i) (R j) = 0 := by
    rw [real_inner_comm]
    exact V.starProjection_inner_eq_zero (Z j) (P i) (V.starProjection_apply_mem (Z i))
  have hsplit (i : ι) : Z i = P i + R i := by
    dsimp [R]; abel
  change crossGram a b c Z Z = crossGram a b c P P + crossGram a b c R R
  ext i j
  change inner ℝ (Z i) (Z j) = inner ℝ (P i) (P j) + inner ℝ (R i) (R j)
  rw [hsplit i, hsplit j, inner_add_left, inner_add_right, inner_add_right,
    hPR i j, real_inner_comm (P j) (R i), hPR j i, add_zero, zero_add]

theorem wilson_two_step_cross {ι : Type*} (β : ℝ) (W : ι → LatticeL2 a b c) :
    let T := wilsonTransferCLM a b c β
    crossGram a b c W (fun i => T (T (W i))) =
      crossGram a b c (fun i => T (W i)) (fun i => T (W i)) := by
  dsimp only
  ext i j
  exact (wilsonTransferCLM_symm a b c β (W i) (wilsonTransferCLM a b c β (W j))).symm

end YMMassGap.WilsonGramFrame
