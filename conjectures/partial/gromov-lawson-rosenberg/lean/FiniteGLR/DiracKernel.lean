module

public import FiniteGLR.Statement

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Physics Gromov.Targets Module Filter Topology CliffordAlgebra

namespace FiniteGLR

variable {n : ℕ}

theorem generator_square (a : Fin n) : generator a * generator a = -1 := by
  rw [generator, cliff, ι_sq_scalar]
  have h : negativeSquares n (eVec a) = -1 := by
    simp [negativeSquares, QuadraticMap.weightedSumSquares_apply, eVec, Pi.single_apply]
  rw [h, map_neg, map_one]

theorem generator_skew {a b : Fin n} (h : a ≠ b) :
    generator a * generator b = -(generator b * generator a) := by
  apply eq_neg_of_add_eq_zero_left
  rw [generator, generator, cliff, ι_mul_ι_add_swap]
  suffices QuadraticMap.polar (negativeSquares n) (eVec a) (eVec b) = 0 by rw [this, map_zero]
  simp only [QuadraticMap.polar, negativeSquares, QuadraticMap.weightedSumSquares_apply,
    Pi.add_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = a
  · subst i
    simp [eVec, h]
  · simp [eVec, Pi.single_apply, hi]

theorem involute_generator (a : Fin n) : involute (generator a) = -generator a :=
  involute_ι _

namespace SpinAtlas

variable {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ,R n) ∞ M] {g : Metric n M} {S : SpinAtlas g}
    {i : S.Patch} {x : R n} {u v : R n → Cl n}

theorem involute_spinTerm (a : Fin n) :
    involute (S.spinTerm i x a) = S.spinTerm i x a := by
  simp [spinTerm, map_sum, involute_generator]

theorem DiracZeroAt.zero : S.DiracZeroAt i (fun _ => 0) x := by
  constructor
  · intro L
    simp only [Function.comp_def, map_zero]
    exact contDiffAt_const
  · intro L
    simp

theorem DiracZeroAt.differentiable (hu : S.DiracZeroAt i u x) (L : Cl n →ₗ[ℝ] ℝ)
    (a : Fin n) : DifferentiableAt ℝ (fun y => L (generator a * u y)) x :=
  (hu.1 (L.comp (LinearMap.mulLeft ℝ (generator a)))).differentiableAt (by simp)

theorem DiracZeroAt.add (hu : S.DiracZeroAt i u x) (hv : S.DiracZeroAt i v x) :
    S.DiracZeroAt i (fun y => u y + v y) x := by
  constructor
  · intro L
    simp only [Function.comp_def, map_add]
    exact (hu.1 L).add (hv.1 L)
  · intro L
    simp only [mul_add, map_add, fderiv_fun_add (hu.differentiable L _) (hv.differentiable L _),
      show ∀ (f g : R n →L[ℝ] ℝ) v, (f + g) v = f v + g v from fun _ _ _ => rfl]
    simp_rw [add_add_add_comm (fderiv ℝ _ _ _) (fderiv ℝ _ _ _) (L _) (L _)]
    rw [Finset.sum_add_distrib, hu.2 L, hv.2 L, add_zero]

theorem DiracZeroAt.smul (hu : S.DiracZeroAt i u x) (r : ℝ) :
    S.DiracZeroAt i (fun y => r • u y) x := by
  constructor
  · intro L
    simp only [Function.comp_def, map_smul]
    exact (hu.1 L).const_smul r
  · intro L
    simp only [mul_smul_comm, map_smul, fderiv_fun_const_smul (hu.differentiable L _) r,
      show ∀ (f : R n →L[ℝ] ℝ) v, (r • f) v = r • f v from fun _ _ => rfl,
      ← smul_add, ← Finset.smul_sum, hu.2 L, smul_zero]

theorem DiracZeroAt.mul (hu : S.DiracZeroAt i u x) (q : Cl n) :
    S.DiracZeroAt i (fun y => u y * q) x := by
  constructor
  · intro L
    exact hu.1 (L.comp (LinearMap.mulRight ℝ q))
  · intro L
    have h := hu.2 (L.comp (LinearMap.mulRight ℝ q))
    simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc] using h

theorem DiracZeroAt.grade (hu : S.DiracZeroAt i u x) :
    S.DiracZeroAt i (fun y => involute (u y)) x := by
  constructor
  · intro L
    exact hu.1 (L.comp involute.toLinearMap)
  · intro L
    have h := hu.2 (-(L.comp involute.toLinearMap))
    simpa only [LinearMap.neg_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      map_mul, involute_generator, involute_spinTerm, neg_mul, map_neg, neg_neg] using h

section HarmonicSections

variable {X : Type} [TopologicalSpace X] {proj : X → M}
    {s t : S.Patch → X → Cl n}

theorem Harmonic.zero : S.Harmonic proj 0 := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => (mul_zero _).symm, ?_⟩
  intro i z h x σ _ _ _
  exact DiracZeroAt.zero

theorem Harmonic.add (hs : S.Harmonic proj s) (ht : S.Harmonic proj t) :
    S.Harmonic proj (s + t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j z hj
    simp only [Pi.add_apply, hs.1 j z hj, ht.1 j z hj, add_zero]
  · intro j k z hj hk
    simp only [Pi.add_apply, hs.2.1 j k z hj hk, ht.2.1 j k z hj hk, mul_add]
  · intro j z hj p σ hσ hσ' hσ''
    exact (hs.2.2 j z hj σ hσ hσ' hσ'').add (ht.2.2 j z hj σ hσ hσ' hσ'')

theorem Harmonic.smul (hs : S.Harmonic proj s) (r : ℝ) : S.Harmonic proj (r • s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j z hj
    simp only [Pi.smul_apply, hs.1 j z hj, smul_zero]
  · intro j k z hj hk
    simp only [Pi.smul_apply, hs.2.1 j k z hj hk, mul_smul_comm]
  · intro j z hj p σ hσ hσ' hσ''
    exact (hs.2.2 j z hj σ hσ hσ' hσ'').smul r

theorem Harmonic.mul (hs : S.Harmonic proj s) (q : Cl n) :
    S.Harmonic proj (fun j z => s j z * q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j z hj
    simp only [hs.1 j z hj, zero_mul]
  · intro j k z hj hk
    simp only [hs.2.1 j k z hj hk, mul_assoc]
  · intro j z hj p σ hσ hσ' hσ''
    exact (hs.2.2 j z hj σ hσ hσ' hσ'').mul q

theorem Harmonic.grade (hs : S.Harmonic proj s) :
    S.Harmonic proj (fun j z => involute (s j z)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j z hj
    simp only [hs.1 j z hj, map_zero]
  · intro j k z hj hk
    simp only [hs.2.1 j k z hj hk, map_mul, spinGroup.involute_eq (S.lift j k (proj z)).property]
  · intro j z hj p σ hσ hσ' hσ''
    exact (hs.2.2 j z hj σ hσ hσ' hσ'').grade

theorem Harmonic.pull (hs : S.Harmonic proj s) (f : deck proj) :
    S.Harmonic proj (fun j z => s j (f • z)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j z hj
    exact hs.1 j (f • z) (by rwa [deck.proj_smul f])
  · intro j k z hj hk
    simpa only [deck.proj_smul f] using hs.2.1 j k (f • z)
      (by rwa [deck.proj_smul f]) (by rwa [deck.proj_smul f])
  · intro j z hj p σ hσ hσ' hσ''
    have hp := hs.2.2 j (f • z) (by rwa [deck.proj_smul f])
    simp only [deck.proj_smul f] at hp
    apply hp (fun y => f • σ y)
    · exact congrArg (f • ·) hσ
    · exact (continuous_const_smul f).continuousAt.comp hσ'
    · simpa only [deck.proj_smul f] using hσ''

def diracKernel (S : SpinAtlas g) (proj : X → M) : Submodule ℝ (S.Patch → X → Cl n) where
  carrier := {u | S.Harmonic proj u}
  zero_mem' := Harmonic.zero
  add_mem' := Harmonic.add
  smul_mem' r _ hs := Harmonic.smul hs r

end HarmonicSections

end SpinAtlas

end FiniteGLR
end
