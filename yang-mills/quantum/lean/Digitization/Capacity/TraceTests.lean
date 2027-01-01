module

public import Digitization.Capacity.RegisterProtocol
public import Digitization.Capacity.CoherentCapacity
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped InnerProductSpace
open Module Finset InnerProductSpace
namespace Digitization.Capacity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {I J R ι : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype ι]

def density (v : I → H) : H →ₗ[ℂ] H :=
  ∑ j, (rankOne ℂ (v j) (v j)).toLinearMap

def HalfTraceBound [FiniteDimensional ℂ H] (v : I → H) (w : J → H) (ε : ℝ) : Prop :=
  ∃ (b : OrthonormalBasis (Fin (finrank ℂ H)) ℂ H) (e : Fin (finrank ℂ H) → ℝ),
    (∀ i, (density v - density w) (b i) = (e i : ℂ) • b i) ∧ (∑ i, |e i|) / 2 ≤ ε

def TraceAccurate [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H)
    (K : ι → H →ₗ[ℂ] H) (E ε : ℝ) : Prop :=
  ∀ (R I : Type) [Fintype R] [Fintype I] (v : I → Joint H R),
    ∑ j, ‖v j‖ ^ 2 = 1 → ∑ j, meanEnergy A (v j) ≤ E →
    HalfTraceBound v (fun t : ι × I => act (K t.1) (v t.2)) ε

def TraceTests : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {I J : Type} [Fintype I] [Fintype J] (v : I → H) (w : J → H) (ε : ℝ),
    ∑ i, ‖v i‖ ^ 2 = ∑ j, ‖w j‖ ^ 2 →
    ((∀ F : H →ₗ[ℂ] H, IsEffect F →
      |(∑ i, expect F (v i)) - ∑ j, expect F (w j)| ≤ ε) ↔ HalfTraceBound v w ε)

def TraceCriterion : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {ι : Type} [Fintype ι] (A : H →ₗ[ℂ] H) (K : ι → H →ₗ[ℂ] H) (m : ℕ) (E ε : ℝ),
    Register K m → (Accurate A K E ε ↔ TraceAccurate A K E ε)

private lemma density_symm (v : I → H) : (density v).IsSymmetric := by
  intro x y
  rw [density, LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  exact sum_congr rfl fun j _ => (isSymmetric_rankOne_self (v j) (𝕜 := ℂ)) x y

variable [FiniteDimensional ℂ H]

private lemma density_eval (v : I → H) (F : H →ₗ[ℂ] H) :
    (LinearMap.trace ℂ H (F.comp (density v))).re = ∑ j, expect F (v j) := by
  have hc : F.comp (density v) = ∑ j, (rankOne ℂ (F (v j)) (v j)).toLinearMap := by
    ext x
    simp [density, LinearMap.sum_apply, map_sum, rankOne_apply]
  rw [hc, map_sum, Complex.re_sum]
  exact sum_congr rfl fun j _ => congrArg Complex.re (trace_rankOne (𝕜 := ℂ) (F (v j)) (v j))

private lemma gap_eval (v : I → H) (w : J → H)
    (b : OrthonormalBasis ι ℂ H) (e : ι → ℝ)
    (he : ∀ i, (density v - density w) (b i) = (e i : ℂ) • b i)
    (F : H →ₗ[ℂ] H) :
    (∑ i, expect F (v i)) - ∑ j, expect F (w j) = ∑ i, e i * expect F (b i) := by
  rw [← density_eval, ← density_eval, ← Complex.sub_re, ← map_sub, ← LinearMap.comp_sub,
    LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, he, map_smul, inner_smul_right]
  simp [Complex.mul_re, expect]

private lemma gap_sum (v : I → H) (w : J → H)
    (b : OrthonormalBasis ι ℂ H) (e : ι → ℝ)
    (he : ∀ i, (density v - density w) (b i) = (e i : ℂ) • b i)
    (hn : ∑ i, ‖v i‖ ^ 2 = ∑ j, ‖w j‖ ^ 2) : ∑ i, e i = 0 := by
  have hid (x : H) : expect LinearMap.id x = ‖x‖ ^ 2 := by
    exact inner_self_eq_norm_sq (𝕜 := ℂ) x
  have h := gap_eval v w b e he LinearMap.id
  simp only [hid, b.orthonormal.1, one_pow, mul_one, hn, sub_self] at h
  exact h.symm

omit [FiniteDimensional ℂ H] in
private lemma positive_test (b : OrthonormalBasis ι ℂ H) (e : ι → ℝ) :
    ∃ F : H →ₗ[ℂ] H, IsEffect F ∧
      ∀ i, e i * expect F (b i) = (|e i| + e i) / 2 := by
  classical
  let s := univ.filter fun i => 0 ≤ e i
  let F := ∑ i ∈ s, (rankOne ℂ (b i) (b i)).toLinearMap
  have hf (x : H) : expect F x = ∑ i ∈ s, ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    unfold F expect
    rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
    exact sum_congr rfl fun i _ => pure_test _ _
  refine ⟨F, fun x => ?_, fun i => ?_⟩
  · rw [hf]
    exact ⟨sum_nonneg fun _ _ => sq_nonneg _, b.orthonormal.sum_inner_products_le x⟩
  · have off (j) (hj : j ≠ i) : ‖⟪b j, b i⟫_ℂ‖ ^ 2 = 0 := by
      simp [b.orthonormal.inner_eq_zero hj]
    rw [hf]
    by_cases hi : 0 ≤ e i
    · rw [sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _, hi⟩) (fun j _ hj => off j hj)]
      simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1, abs_of_nonneg hi]
    · have hnot : i ∉ s := fun h => hi (mem_filter.mp h).2
      rw [sum_eq_zero (fun j hj => off j (by rintro rfl; contradiction))]
      simp [abs_of_neg (not_le.mp hi)]

theorem trace_tests : TraceTests := by
  intro H _ _ _ I J _ _ v w ε hn
  constructor
  · intro h
    have hs := (density_symm v).sub (density_symm w)
    let b := hs.eigenvectorBasis rfl
    let e := hs.eigenvalues rfl
    have he (i) : (density v - density w) (b i) = (e i : ℂ) • b i :=
      hs.apply_eigenvectorBasis rfl i
    have ht := gap_sum v w b e he hn
    obtain ⟨F, hF, hf⟩ := positive_test b e
    refine ⟨b, e, he, ?_⟩
    have hbound := h F hF
    rw [gap_eval v w b e he F] at hbound
    simp_rw [hf] at hbound
    rw [← sum_div, sum_add_distrib, ht, add_zero] at hbound
    exact (le_abs_self _).trans hbound
  · rintro ⟨b, e, he, h⟩ F hF
    rw [gap_eval v w b e he F]
    have ht := gap_sum v w b e he hn
    have hpoint (i) : |e i * expect F (b i) - e i / 2| ≤ |e i| / 2 := by
      have ⟨hl, hu⟩ := hF (b i)
      rw [b.orthonormal.1, one_pow] at hu
      rw [← mul_one_div (e i) 2, ← mul_sub, abs_mul, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
    have h' := (Finset.abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => hpoint i)
    rw [sum_sub_distrib, ← sum_div, ht, zero_div, sub_zero, ← sum_div] at h'
    exact h'.trans h

theorem trace_criterion : TraceCriterion := by
  intro H _ _ _ ι _ A K m E ε hr
  rw [ensemble_tests]
  have hmass {R I : Type} [Fintype R] [Fintype I] (v : I → Joint H R) :
      ∑ j, ‖v j‖ ^ 2 = ∑ t : ι × I, ‖act (K t.1) (v t.2)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun j _ => (register_joint hr (v j)).symm
  constructor
  · intro h R I _ _ v hv he
    apply (trace_tests v (fun t : ι × I => act (K t.1) (v t.2)) ε (hmass v)).mp
    intro F hF
    rw [Fintype.sum_prod_type]
    exact h R I v hv he F hF
  · intro h R I _ _ v hv he F hF
    have h' := (trace_tests v (fun t : ι × I => act (K t.1) (v t.2)) ε
      (hmass v)).mpr (h R I v hv he) F hF
    rw [Fintype.sum_prod_type] at h'
    exact h'

end Digitization.Capacity
