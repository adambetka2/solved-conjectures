module

public import Conway99.AdjacencyRigidity
public import Conway99.RationalProjector

@[expose] public section
set_option autoImplicit false

namespace Conway99.Packing

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev projector (G : SimpleGraph V) [DecidableRel G.Adj] := TriangleForest.projF G

omit [Fintype V] in
lemma self_adjoint (G : SimpleGraph V) [DecidableRel G.Adj] :
    (projector G)ᵀ = projector G := TriangleForest.projF_transpose

lemma idempotent (h : G.IsSRGWith 99 14 1 2) :
    projector G * projector G = projector G := TriangleForest.projF_mul_self h

theorem dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (LinearMap.range (projector G).mulVecLin) = 44 := by
  rw [projector, TriangleForest.range_projF_eq_eigenspaceF h, TriangleForest.finrank_eigenspaceF h]

omit [DecidableEq V] in
lemma positive (u : V → ℚ) : 0 ≤ u ⬝ᵥ u :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma contraction (h : G.IsSRGWith 99 14 1 2) (u : V → ℚ) :
    u ⬝ᵥ (projector G *ᵥ u) ≤ u ⬝ᵥ u := by
  have a : u ᵥ* projector G = projector G *ᵥ u := by
    rw [← Matrix.vecMul_transpose, self_adjoint]
  have e : (projector G *ᵥ u) ⬝ᵥ (projector G *ᵥ u) = u ⬝ᵥ (projector G *ᵥ u) := by
    calc
      _ = (u ᵥ* projector G) ⬝ᵥ (projector G *ᵥ u) := by rw [a]
      _ = _ := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, idempotent h]
  have p := positive (u - projector G *ᵥ u)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, e,
    dotProduct_comm (projector G *ᵥ u) u] at p
  linarith

lemma separate (h : G.IsSRGWith 99 14 1 2) {u v : V → ℚ}
    (hu : 4 * (u ⬝ᵥ u) ≤ 7 * (u ⬝ᵥ (projector G *ᵥ u)))
    (hv : 4 * (v ⬝ᵥ v) ≤ 7 * (v ⬝ᵥ (projector G *ᵥ v)))
    (ho : u ⬝ᵥ v = 0) (e : projector G *ᵥ (u + v) = 0) : u = 0 ∧ v = 0 := by
  have b := contraction h (u - v)
  have s := congrArg (fun z => (u + v) ⬝ᵥ z) e
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, sub_dotProduct, add_dotProduct, dotProduct_add,
    dotProduct_sub, dotProduct_zero, ho, show v ⬝ᵥ u = 0 by rw [dotProduct_comm, ho]] at b s
  constructor
  · apply dotProduct_self_eq_zero.mp
    linarith [positive u, positive v]
  · apply dotProduct_self_eq_zero.mp
    linarith [positive u, positive v]

theorem projection_bound (h : G.IsSRGWith 99 14 1 2)
    {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℚ E] [Module ℚ F]
    [Module.Finite ℚ E] [Module.Finite ℚ F]
    (a : E →ₗ[ℚ] V → ℚ) (b : F →ₗ[ℚ] V → ℚ)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (ha : ∀ x, 4 * (a x ⬝ᵥ a x) ≤ 7 * (a x ⬝ᵥ (projector G *ᵥ a x)))
    (hb : ∀ y, 4 * (b y ⬝ᵥ b y) ≤ 7 * (b y ⬝ᵥ (projector G *ᵥ b y)))
    (ho : ∀ x y, a x ⬝ᵥ b y = 0) :
    Module.finrank ℚ E + Module.finrank ℚ F ≤ 44 := by
  let f := (projector G).mulVecLin.rangeRestrict.comp (a.coprod b)
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ he
    have t : projector G *ᵥ (a x + b y) = 0 := congrArg Subtype.val he
    obtain ⟨hx, hy⟩ := separate h (ha x) (hb y) (ho x y) t
    exact Prod.ext (ia (hx.trans (map_zero a).symm)) (ib (hy.trans (map_zero b).symm))
  have bnd := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_prod, dimension h] at bnd

end Conway99.Packing
