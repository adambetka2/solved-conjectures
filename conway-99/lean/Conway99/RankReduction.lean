module

public import Conway99.TernaryRank
public import Conway99.ModularRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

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
    have t := Transport.rank_zmod_le_rank_rat (p := p) T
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
