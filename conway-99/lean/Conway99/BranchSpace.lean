module

public import Conway99.OuterLoss

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

variable {V W : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

def branchTangent (Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)) (x : W) : Submodule ℚ W where
  carrier := {y | ∀ B ∈ Q, B x y = 0}
  zero_mem' := fun B _ => map_zero _
  add_mem' := fun a b B h => by rw [map_add,a B h,b B h,add_zero]
  smul_mem' := fun c _ a B h => by rw [map_smul,a B h,smul_zero]

structure BranchSpace (v : V → W) (Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)) : Prop where
  dim : finrank ℚ W = 5
  size : finrank ℚ Q = 3
  symm : ∀ B ∈ Q, ∀ x y, B x y = B y x
  rad : ∀ B ∈ Q, B ≠ 0 → finrank ℚ (LinearMap.ker B) ≤ 1
  zero : ∀ B ∈ Q, ∀ i, B (v i) (v i) = 0
  tangent : ∀ i, v i ≠ 0 → finrank ℚ (branchTangent Q (v i)) ≤ 3
  plane : ∀ T : Submodule ℚ W, finrank ℚ T = 3 → (∃ i, v i ≠ 0 ∧ v i ∈ T) →
    (∀ B ∈ Q, ∀ x ∈ T, B x x = 0) → False

structure LineSpace (v : V → W) (Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)) : Prop where
  wide : 5 ≤ finrank ℚ W
  symm : ∀ B ∈ Q, ∀ x y, B x y = B y x
  zero : ∀ B ∈ Q, ∀ i, B (v i) (v i) = 0
  tangent : ∀ i, v i ≠ 0 → finrank ℚ (branchTangent Q (v i)) ≤ 3
  plane : ∀ T : Submodule ℚ W, finrank ℚ T = 3 → (∃ i, v i ≠ 0 ∧ v i ∈ T) →
    (∀ B ∈ Q, ∀ x ∈ T, B x x = 0) → False

omit [Module.Finite ℚ W] in
theorem BranchSpace.toLineSpace {v : V → W} {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
    (s : BranchSpace v Q) : LineSpace v Q := ⟨s.dim.ge,s.symm,s.zero,s.tangent,s.plane⟩

structure BranchLines {α : Type*} (v : V → W) (Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ))
    (L : α → Submodule ℚ W) (G : _root_.SimpleGraph α) : Prop where
  inj : Function.Injective L
  dim : ∀ a, finrank ℚ (L a) = 2
  null : ∀ B ∈ Q, ∀ a, ∀ x ∈ L a, B x x = 0
  adj : ∀ a b, G.Adj a b ↔ a ≠ b ∧ ∃ i, v i ≠ 0 ∧ v i ∈ L a ∧ v i ∈ L b

end Conway99.Correspondence
