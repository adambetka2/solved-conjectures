module

public import MassGap.QuantumRigidity.PackingGram

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix Finset
open scoped BigOperators Classical RealInnerProductSpace

namespace YMMassGap.RealGram

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def G (W : ι → H) : Matrix ι ι ℝ := Matrix.of fun i j => inner ℝ (W i) (W j)

def response (W : ι → H) (f : H) (i : ι) : ℝ := inner ℝ (W i) f

def synth (W : ι → H) (u : ι → ℝ) : H := ∑ i, u i • W i

abbrev patch (W : ι → H) : Submodule ℝ H := Submodule.span ℝ (Set.range W)

instance (W : ι → H) : FiniteDimensional ℝ (patch W) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range W)

theorem inverse_exists (W : ι → H) : ∃ B, G W * B * G W = G W :=
  PackingGram.exists_inverse_field _

theorem response_synth (W : ι → H) (u : ι → ℝ) :
    response W (synth W u) = G W *ᵥ u := by
  funext i
  simp [response, synth, G, inner_sum, real_inner_smul_right, mulVec, dotProduct, mul_comm]

theorem projection (W : ι → H) (f : H) (B : Matrix ι ι ℝ)
    (hB : G W * B * G W = G W) :
    (patch W).starProjection f = synth W (B *ᵥ response W f) := by
  let V := patch W
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (V.starProjection_apply_mem f)
  have he : G W *ᵥ u = response W f := by
    rw [← response_synth]
    change response W (∑ i, u i • W i) = _
    rw [hu]
    funext i
    unfold response
    have e := V.inner_starProjection_left_eq_right (W i) f
    rw [Submodule.starProjection_eq_self_iff.mpr
      (show W i ∈ V from Submodule.subset_span (Set.mem_range_self i))] at e
    exact e.symm
  have ht : response W (synth W (B *ᵥ response W f)) = response W f := by
    rw [response_synth, ← he, mulVec_mulVec, mulVec_mulVec, hB]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨_, rfl⟩
  · intro w hw
    obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    rw [inner_eq_zero_symm, sum_inner]
    exact Finset.sum_eq_zero fun i _ => by
      rw [real_inner_smul_left, inner_sub_right,
        show inner ℝ (W i) (synth W (B *ᵥ response W f)) =
          inner ℝ (W i) f from congrFun ht i, sub_self, mul_zero]

theorem projection_value (W : ι → H) (f : H) (B : Matrix ι ι ℝ)
    (hB : G W * B * G W = G W) :
    (∑ i, response W f i * (B *ᵥ response W f) i) =
      ‖(patch W).starProjection f‖ ^ 2 := by
  let V := patch W
  have hp := V.inner_starProjection_left_eq_right f (V.starProjection f)
  rw [Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem f),
    real_inner_self_eq_norm_sq] at hp
  rw [hp, projection W f B hB, synth, inner_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [response, real_inner_smul_right, real_inner_comm (W i) f, mul_comm]

end YMMassGap.RealGram
