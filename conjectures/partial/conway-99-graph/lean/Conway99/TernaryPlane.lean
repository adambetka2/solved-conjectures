module

public import Conway99.RankReduction

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def plane (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix V V (ZMod 3) :=
  Matrix.of (fun _ _ => 1) - G.adjMatrix (ZMod 3)

omit [Fintype V] [DecidableEq V] in
lemma plane_symm : (plane G)ᵀ = plane G := by
  ext i j
  simp [plane, _root_.SimpleGraph.adjMatrix_apply, G.adj_comm]

lemma plane_square (h : G.IsSRGWith 99 14 1 2) : plane G * plane G = plane G := by
  ext x y
  have b : ∑ z, (1 - Rigidity.edge G z x) * (1 - Rigidity.edge G z y) =
      (if x = y then 12 else 0) + 73 - Rigidity.edge G x y := by
    simp only [sub_mul, one_mul, mul_sub, mul_one, sum_sub_distrib, sum_const, card_univ, h.card,
      nsmul_eq_mul, Rigidity.pair h]
    have d (y : V) : ∑ z, Rigidity.edge G z y = 14 := by
      simpa only [Rigidity.symm (G := G) y] using Rigidity.degree h y
    rw [d,d]
    ring
  have t := congrArg (Int.castRingHom (ZMod 3)) b
  simp only [map_sum, map_mul, map_sub, map_add, map_one, apply_ite (Int.castRingHom _),
    map_zero] at t
  have q (u v : V) : (Int.castRingHom (ZMod 3)) (Rigidity.edge G u v) =
      G.adjMatrix (ZMod 3) u v := by simp [Rigidity.edge, _root_.SimpleGraph.adjMatrix_apply]
  simp only [q, show (Int.castRingHom (ZMod 3)) 12 = 0 from by decide,
    show (Int.castRingHom (ZMod 3)) 73 = 1 from by decide, ite_self, zero_add] at t
  simp only [plane, Matrix.mul_apply, Matrix.sub_apply, Matrix.of_apply]
  simpa only [_root_.SimpleGraph.adjMatrix_apply, G.adj_comm] using t

theorem plane_rank (h : G.IsSRGWith 99 14 1 2) : (plane G).rank = 45 := by
  let J : Matrix V V ℚ := Matrix.of fun _ _ => 1
  let Q : Matrix V V ℚ := Packing.projector G + (1/99 : ℚ) • J
  have a : Packing.projector G * J = 0 := by
    ext x y
    have d : ∑ z, G.adjMatrix ℚ x z = 14 := by
      have e := congrArg (Int.cast : ℤ → ℚ) (Rigidity.degree h x)
      simpa [Rigidity.edge, _root_.SimpleGraph.adjMatrix_apply] using e
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [Packing.projector, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      J, Matrix.of_apply, smul_eq_mul, mul_one, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, d, Matrix.one_apply, sum_ite_eq, mem_univ, ↓reduceIte, sum_const,
      card_univ, h.card, nsmul_eq_mul]
    norm_num
  have b : J * Packing.projector G = 0 := by
    have q := congrArg Matrix.transpose a
    rwa [transpose_mul, Packing.self_adjoint, transpose_zero, show Jᵀ = J from rfl] at q
  have jj : J * J = (99 : ℚ) • J := by
    ext x y
    simp [J, Matrix.mul_apply, h.card]
  have sq : Q * Q = Q := by
    unfold Q
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, a,b,jj,
      Packing.idempotent h, smul_zero, zero_add, add_zero]
    module
  have r : Q.rank = 45 := by
    have p : IsIdempotentElem Q.mulVecLin := by
      change Q.mulVecLin * Q.mulVecLin = _
      rw [Module.End.mul_eq_comp, ← mulVecLin_mul, sq]
    have e := (LinearMap.IsIdempotentElem.isProj_range _ p).trace
    have t : Q.trace = 45 := by
      simp [Matrix.trace, Q, J, Packing.projector, _root_.SimpleGraph.adjMatrix_apply, h.card]
      norm_num
    rw [trace_mulVecLin_eq, t, finrank_range_mulVecLin] at e
    exact_mod_cast e.symm
  let D : Matrix V V ℤ := Matrix.of fun i j =>
    (if i = j then 33 else 0) - 11 * Rigidity.edge G i j + 2
  rw [← r]
  apply project_rank D 77 Q _ sq (plane_square h) (by decide)
  · ext i j
    simp [D, Rigidity.edge, Q, Packing.projector, J, Matrix.one_apply,
      _root_.SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  · ext i j
    simp [D, Rigidity.edge, plane, _root_.SimpleGraph.adjMatrix_apply]
    split_ifs <;> decide

end Conway99.Ternary
