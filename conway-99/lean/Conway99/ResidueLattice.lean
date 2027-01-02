module

public import Conway99.ResidueCofactors
public import Conway99.PrismRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "Γ" => SimpleGraph.ofMathlib G

def residuePoint (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  canonicalVector (SimpleGraph.ofMathlib G) (fun v => if v = x then 3 else 0) 1

lemma residue_point_mem (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    residuePoint G x ∈ canonLat (SimpleGraph.ofMathlib G) :=
  ⟨_,_,by simp,rfl⟩

lemma residue_point_eigen (h : G.IsSRGWith 99 14 1 2) (x : V) :
    IsEigenvector Γ (residuePoint G x) :=
  canonicalVector_eigen (isConway99_ofMathlib G h) (by simp)

lemma residue_point_value (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    residuePoint G x y = 27 * (if y = x then 1 else 0) - 9 * G.adjMatrix ℤ y x + 1 := by
  simp only [residuePoint,canonicalVector,neighborSum,adjMatrix_ofMathlib,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true]
  split <;> ring

lemma residue_point_reduce (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (residuePoint G x y : 𝔽) = -PrismRank.seidel G y x := by
  rw [residue_point_value]
  simp only [PrismRank.seidel,Matrix.of_apply,Rigidity.edge,_root_.SimpleGraph.adjMatrix_apply]
  split_ifs <;> decide

lemma residue_point_gram (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    ∑ v, residuePoint G x v * residuePoint G y v = 63 * residuePoint G y x := by
  have t := sum_canonicalVector_mul (isConway99_ofMathlib G h)
    (fun v => if v = x then 3 else 0) 1 (residue_point_eigen h y)
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at t
  exact t.trans (by ring)

theorem residue_point_factor (h : G.IsSRGWith 99 14 1 2) :
    ∃ (Q R : Matrix (Fin 44) (Fin 44) ℤ) (A : Matrix V (Fin 44) ℤ),
      SevenData Q R ∧ ∀ x y, (A * Q * Aᵀ) x y = residuePoint G y x := by
  have m := isConway99_ofMathlib G h
  obtain ⟨r,b,hb,hli,hspan⟩ := exists_canonLat_basis Γ
  have hr := Conway99.rank_eq m b hb hli hspan
  subst r
  obtain ⟨R,hR⟩ := exists_dual m b hb hli hspan
  choose a ha using fun x => hspan _ (residue_point_mem G x)
  let A : Matrix V (Fin 44) ℤ := Matrix.of a
  let B : Matrix (Fin 44) V ℤ := Matrix.of b
  let M : Matrix V V ℤ := Matrix.of (residuePoint G)
  have f : M = A * B := by
    ext x y
    have d := congrFun (ha x) y
    rw [Finset.sum_apply] at d
    exact d
  have g : B * Bᵀ = (63 : ℤ) • latGram b := by
    ext i j
    rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,latGram_mul m b hb]
    rfl
  have d : M * Mᵀ = (63 : ℤ) • Mᵀ := by
    ext x y
    exact residue_point_gram h x y
  have e : (63 : ℤ) • (A * latGram b * Aᵀ) = (63 : ℤ) • Mᵀ := by
    rw [← d]
    conv => rhs; rw [f,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc B,g,
      Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc]
  refine ⟨latGram b,R,A,hR,fun x y => ?_⟩
  have t := congrArg (fun N => N x y) e
  simp only [Matrix.smul_apply,smul_eq_mul] at t
  exact mul_left_cancel₀ (by norm_num : (63 : ℤ) ≠ 0) t

theorem residue_seidel_bound (h : G.IsSRGWith 99 14 1 2) :
    (PrismRank.seidel G).rank ≤ 42 := by
  obtain ⟨Q,R,A,t,e⟩ := residue_point_factor h
  let f := Int.castRingHom 𝔽
  have g : PrismRank.seidel G = -(A.map f) * Q.map f * (Aᵀ.map f) := by
    rw [Matrix.neg_mul,Matrix.neg_mul,← Matrix.map_mul,← Matrix.map_mul]
    ext x y
    rw [Matrix.neg_apply,Matrix.map_apply,e]
    exact (neg_eq_iff_eq_neg.mp (residue_point_reduce G y x).symm)
  rw [g]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (residue_lattice_rank t))

end Conway99.Correspondence
