module

public import Conway99.AdjacencyRigidity
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Packing

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def projector (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (3 / 7 : ℚ) • 1 - (1 / 7 : ℚ) • G.adjMatrix ℚ + (1 / 63 : ℚ) • Matrix.of (fun _ _ => 1)

omit [Fintype V] in
lemma self_adjoint (G : SimpleGraph V) [DecidableRel G.Adj] :
    (projector G)ᵀ = projector G := by
  have a : (G.adjMatrix ℚ)ᵀ = G.adjMatrix ℚ := by
    ext x y
    simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  rw [projector, transpose_add, transpose_sub, transpose_smul, transpose_one, transpose_smul,
    a, transpose_smul]
  rfl

lemma idempotent (h : G.IsSRGWith 99 14 1 2) :
    projector G * projector G = projector G := by
  let J : Matrix V V ℚ := Matrix.of fun _ _ => 1
  let A := G.adjMatrix ℚ
  have s (x y : V) : A x y = (Rigidity.edge G x y : ℚ) := by
    simp [A, SimpleGraph.adjMatrix_apply, Rigidity.edge]
  have aa : A * A = (12 : ℚ) • 1 + (2 : ℚ) • J - A := by
    ext x y
    have e := congrArg (Int.cast : ℤ → ℚ) (Rigidity.pair h x y)
    push_cast at e
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, s, J, Matrix.of_apply]
    simp_rw [Rigidity.symm (G := G) x]
    rw [Rigidity.symm (G := G) y x]
    simpa [mul_ite] using e
  have aj : A * J = (14 : ℚ) • J := by
    ext x y
    have e := congrArg (Int.cast : ℤ → ℚ) (Rigidity.degree h x)
    push_cast at e
    simpa [Matrix.mul_apply, s, J] using e
  have ja : J * A = (14 : ℚ) • J := by
    have e := congrArg Matrix.transpose aj
    have a : Aᵀ = A := by ext x y; simp [A, SimpleGraph.adjMatrix_apply, G.adj_comm]
    rwa [transpose_mul, a, show Jᵀ = J from rfl, transpose_smul, show Jᵀ = J from rfl] at e
  have jj : J * J = (99 : ℚ) • J := by
    ext x y
    simp [Matrix.mul_apply, J, h.card]
  unfold projector
  simp only [← show J = Matrix.of (fun _ _ => (1 : ℚ)) from rfl, ← show A = G.adjMatrix ℚ from rfl,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, aa, aj, ja, jj]
  module

theorem dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (LinearMap.range (projector G).mulVecLin) = 44 := by
  have p : IsIdempotentElem (projector G).mulVecLin := by
    change (projector G).mulVecLin * (projector G).mulVecLin = _
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, idempotent h]
  have e := (LinearMap.IsIdempotentElem.isProj_range _ p).trace
  have t : (projector G).trace = 44 := by
    simp [Matrix.trace, projector, SimpleGraph.adjMatrix_apply, h.card]
    norm_num
  rw [Matrix.trace_mulVecLin_eq, t] at e
  exact_mod_cast e.symm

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
