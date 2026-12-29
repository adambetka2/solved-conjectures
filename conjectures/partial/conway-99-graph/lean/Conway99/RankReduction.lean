module

public import Conway99.TernaryRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

lemma reduce_rank {p : ℕ} [Fact p.Prime] (D : Matrix V V ℤ) :
    (D.map (Int.castRingHom (ZMod p))).rank ≤ (D.map (Int.castRingHom ℚ)).rank := by
  let f := Int.castRingHom (ZMod p)
  let g := Int.castRingHom ℚ
  let U := D.map f
  obtain ⟨L,R,e,_,_,h⟩ := U.exists_rank_normal_form
  let t (i : Fin U.rank) := e.symm (Sum.inl i)
  let lift (X : Matrix V V (ZMod p)) := X.map (fun x => (x.val : ℤ))
  have red (X : Matrix V V (ZMod p)) : (lift X).map f = X := by
    ext i j
    simp [lift, f]
  let T := (lift L * D * lift R).submatrix t t
  have I : T.map f = 1 := by
    change ((lift L * D * lift R).map f).submatrix t t = 1
    rw [Matrix.map_mul, Matrix.map_mul, red, red, ← show U = D.map f from rfl, h]
    ext i j
    simp [t, Matrix.one_apply]
  have z : T.det ≠ 0 := by
    have a := f.map_det T
    change f T.det = (T.map f).det at a
    rw [I, det_one] at a
    intro w
    rw [w, map_zero] at a
    exact zero_ne_one a
  have b : (T.map g).det ≠ 0 := by
    have a := g.map_det T
    change g T.det = (T.map g).det at a
    rw [← a]
    change (T.det : ℚ) ≠ 0
    exact_mod_cast z
  have r := rank_of_det_ne_zero b
  rw [Fintype.card_fin] at r
  change (((lift L * D * lift R).map g).submatrix t t).rank = U.rank at r
  rw [Matrix.map_mul, Matrix.map_mul] at r
  refine r.symm.le.trans ?_
  exact (rank_submatrix_le _ _ _).trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

lemma complement_rank {K : Type*} [Field K] {P : Matrix V V K} (h : P * P = P) :
    P.rank + (1 - P).rank = Fintype.card V := by
  have a : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
        h, sub_self, zero_mulVec]
    · intro q
      exact ⟨v, by rw [mulVecLin_apply, sub_mulVec, one_mulVec, ← mulVecLin_apply, q, sub_zero]⟩
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, a,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]

lemma project_rank {p : ℕ} [Fact p.Prime] (D : Matrix V V ℤ) (n : ℤ)
    (Q : Matrix V V ℚ) (P : Matrix V V (ZMod p))
    (q : Q * Q = Q) (h : P * P = P) (u : (n : ZMod p) ≠ 0)
    (c : D.map (Int.castRingHom ℚ) = (n : ℚ) • Q)
    (d : D.map (Int.castRingHom (ZMod p)) = (n : ZMod p) • P) :
    P.rank = Q.rank := by
  have v : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 from fun e => u (by rw [e]; norm_num))
  have b {X : Matrix V V ℚ} {Y : Matrix V V (ZMod p)} (T : Matrix V V ℤ)
      (g : T.map (Int.castRingHom ℚ) = (n : ℚ) • X)
      (f : T.map (Int.castRingHom (ZMod p)) = (n : ZMod p) • Y) : Y.rank ≤ X.rank := by
    have t := reduce_rank (p := p) T
    rwa [g,f,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero v),
      rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero u)] at t
  have a : (1 - P).rank ≤ (1 - Q).rank := by
    apply b (Matrix.of (fun i j => if i = j then n else 0) - D)
    · rw [Matrix.map_sub, c, smul_sub]
      congr 1
      ext i j
      simp [Matrix.one_apply]
      · exact fun _ _ => map_sub _ _ _
    · rw [Matrix.map_sub, d, smul_sub]
      congr 1
      ext i j
      simp [Matrix.one_apply]
      · exact fun _ _ => map_sub _ _ _
  have := b D c d
  have := complement_rank q
  have := complement_rank h
  omega

end Conway99.Ternary
