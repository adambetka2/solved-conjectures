module

public import Conway99.BalancedLift

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "L" => shift G
local notation "P" => signProjection G
local notation "K" => commutator G

local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G

local notation "R" => exchangeDiagonals G

lemma exchange_symm (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm) :
    (R X).IsSymm := by
  have p : Opposed G (P X) := (sign_proj h).map_mem _
  exact s.sub (p.symm.smul (2 : ℚ))

lemma exchange_trace (h : G.IsSRGWith 99 14 1 2) (p : X ∈ farMode G 3)
    (q : Y ∈ tracelessNegative G) (s : P X = P Y) :
    2 * (X * R X).trace = ((Y + R X) * (Y + R X)).trace +
      ((X * X).trace - (Y * Y).trace) := by
  have u : Opposed G (P X) := (sign_proj h).map_mem X
  have a : (X * P X).trace = (P X * P X).trace := (sign_test h u _).symm
  have b : (Y * P X).trace = (P X * P X).trace := by rw [← sign_test h u,← s]
  have z : (Y * X).trace = 0 := by rw [trace_mul_comm,block_orthogonal p q.1]
  change 2 * (X * (X - (2 : ℚ) • P X)).trace =
    ((Y + (X - (2 : ℚ) • P X)) * (Y + (X - (2 : ℚ) • P X))).trace + _
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,trace_add,trace_sub,trace_smul,smul_eq_mul,trace_mul_comm (P X) Y,
    trace_mul_comm (P X) X,a,b,z,block_orthogonal p q.1]
  ring

theorem paired_lift (h : G.IsSRGWith 99 14 1 2) : pairedModes G ≤ liftedMatches G := by
  intro X p
  have q : R X ∈ farMode G (-4) := Submodule.mem_comap.mp p.2
  obtain ⟨s,d,_,n⟩ := far_mode_iff.mp ((farMode G (-4)).neg_mem q)
  have f : -R X ∈ tracelessNegative G :=
    ⟨negative_iff_block.mpr ⟨s,n⟩,show (-R X).trace = 0 by simp [Matrix.trace,d]⟩
  refine lifted_iff.mpr ⟨p.1,_,f,?_,?_⟩
  · change P X = P (-(X - (2 : ℚ) • P X))
    rw [map_neg,map_sub,map_smul,(sign_proj h).map_id _ ((sign_proj h).map_mem X)]
    module
  have z : L (P X) ∈ extendedTests G :=
    Submodule.mem_sup_right ⟨_,(paired_projection h p).1,rfl⟩
  have t : X - -R X = (2/7 : ℚ) • L (P X) := by
    rw [(paired_formula p).1]
    change X - -(X - (2 : ℚ) • P X) = _
    module
  rw [t]
  exact Submodule.smul_mem _ _ z

theorem lifted_exchange (h : G.IsSRGWith 99 14 1 2) (a : X ∈ liftedMatches G) :
    0 ≤ (X * R X).trace ∧ ((X * R X).trace = 0 ↔ X ∈ pairedModes G) := by
  obtain ⟨p,Y,q,s,t⟩ := lifted_iff.mp a
  have g : (Y + R X).IsSymm :=
    (negative_iff_block.mp q.1).1.add (exchange_symm h (far_mode_iff.mp p).1)
  have b := lifted_norm h p q s t
  have e := exchange_trace h p q s
  have v := symmetric_trace g
  refine ⟨by linarith,?_,?_⟩
  · intro d
    have z : Y + R X = 0 := by
      apply eq_zero_of_trace_squares
      rw [g.eq]
      linarith
    have r := eq_neg_of_add_eq_zero_right z
    refine ⟨p,Submodule.mem_comap.mpr ?_⟩
    obtain ⟨f,w,m,_⟩ := far_mode_iff.mp p
    have u : Opposed G (P X) := (sign_proj h).map_mem X
    refine far_mode_iff.mpr ⟨exchange_symm h f,?_,?_,?_⟩
    · intro i
      change (X - (2 : ℚ) • P X) i i = 0
      rw [Matrix.sub_apply,Matrix.smul_apply,w,u.diag,smul_zero,sub_zero]
    · intro i j k
      change (X - (2 : ℚ) • P X) i j = 0
      rw [Matrix.sub_apply,Matrix.smul_apply,m k,u.edge k,smul_zero,sub_zero]
    rw [r,Matrix.neg_mul,(negative_iff_block.mp q.1).2,smul_neg]
  intro m
  have f : R X ∈ farMode G (-4) := Submodule.mem_comap.mp m.2
  obtain ⟨v,_,_,n⟩ := far_mode_iff.mp f
  exact block_orthogonal p (negative_iff_block.mpr ⟨v,n⟩)

theorem exchange_bound : ExchangeBound := by
  intro V _ _ G _ h
  exact ⟨match_forms_split h,match_forms_disjoint h,lifted_rank h,fun _ => lifted_exchange h⟩

end Conway99.Correspondence
