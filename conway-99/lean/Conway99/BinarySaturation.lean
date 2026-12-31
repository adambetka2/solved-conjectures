module

public import Conway99.PrimeReduction
public import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module

local notation "𝔽" => ZMod 2


theorem binary_correction {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] [IsNoetherian ℤ N] (L : M →ₗ[ℤ] N) :
    ∃ b : ℕ, ∀ k ≥ b, ∀ z : M, ∀ v : N, L z = (2 * 2^k : ℤ) • v →
      ∃ y : M, L (z - (2 : ℤ) • y) = 0 := by
  let S : ℕ →o Submodule ℤ N :=
    { toFun := fun k => (LinearMap.range L).comap (LinearMap.lsmul ℤ N ((2 : ℤ)^k))
      monotone' := by
        intro j k e v p
        change ((2 : ℤ)^j) • v ∈ LinearMap.range L at p
        change ((2 : ℤ)^k) • v ∈ LinearMap.range L
        obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le e
        rw [add_comm,pow_add,mul_smul]
        exact Submodule.smul_mem _ _ p }
  obtain ⟨b,t⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian ℤ N) S
  refine ⟨b,fun k e z v q => ?_⟩
  have a : v ∈ S k := by
    rw [← t k e,t (k+1) (by omega)]
    exact ⟨z,by rw [q,pow_succ']; rfl⟩
  obtain ⟨y,d⟩ := (show ((2 : ℤ)^k) • v ∈ LinearMap.range L from a)
  exact ⟨y,by rw [map_sub,map_smul,d,q,mul_smul,sub_self]⟩

theorem binary_lift_bound {ι : Type*} [Fintype ι] (U : Submodule ℚ (ι → ℚ))
    (W : Submodule 𝔽 (ι → 𝔽))
    (p : ∀ w ∈ W, ∃ z : ι → ℤ, (fun i => (z i : ℚ)) ∈ U ∧ (fun i => (z i : 𝔽)) = w) :
    finrank 𝔽 W ≤ finrank ℚ U := by
  classical
  let D := dotProductEquiv ℚ ι
  let E := dotProductEquiv 𝔽 ι
  have a : finrank ℚ (U.dualAnnihilator.map D.symm.toLinearMap) ≤
      finrank 𝔽 (W.dualAnnihilator.map E.symm.toLinearMap) := by
    refine reduction_dimension 2 _ _ ?_
    rintro z ⟨f,m,g⟩
    refine ⟨E (fun i => (z i : 𝔽)),(Submodule.mem_dualAnnihilator _).mpr ?_,
      E.symm_apply_apply _⟩
    intro w q
    obtain ⟨v,u,rfl⟩ := p w q
    have r := (Submodule.mem_dualAnnihilator _).mp m _ u
    have e : D (fun i => (z i : ℚ)) = f := by rw [← g]; exact D.apply_symm_apply _
    rw [← e] at r
    change ∑ i, (z i : ℚ) * (v i : ℚ) = 0 at r
    have t : ∑ i, z i * v i = 0 := by exact_mod_cast r
    change ∑ i, (z i : 𝔽) * (v i : 𝔽) = 0
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_zero] using congrArg (Int.cast : ℤ → 𝔽) t
  rw [D.symm.finrank_map_eq,E.symm.finrank_map_eq] at a
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have c := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [finrank_pi] at b c
  omega

end Conway99.Correspondence
