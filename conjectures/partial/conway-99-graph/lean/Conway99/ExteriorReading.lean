module

public import Conway99.CommutingPairs
public import Conway99.ResidueSquares
public import Conway99.PrimeReduction

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Diagonal Module

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X : Matrix V V ℚ} {x : V}

local notation "A" => G.adjMatrix ℚ
local notation "𝔽" => ZMod 2

def ChannelReading : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ X : Matrix V V ℚ, squareChannel G X = X →
    (∀ i u j v, circuit G i u j v → X i j = 0 ∨ X u v = 0) → X = 0

lemma channel_reflection (h : G.IsSRGWith 99 14 1 2) (p : squareChannel G X = X) :
    (49 : ℚ) • channelSwap G X =
      X + (2 : ℚ) • (A * X + X * A) + (4 : ℚ) • (A * X * A) := by
  obtain ⟨_,_,_,l,r⟩ := fixed_data h p
  have t : channelRoot G * X * onesMatrix V = 0 := by
    rw [Matrix.mul_assoc,r,Matrix.mul_zero]
  rw [(channel_fixed h p).2.1,channel_turn_apply,channel_root_right t,channel_root_left l,
    Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul]
  module

lemma channel_parity (h : G.IsSRGWith 99 14 1 2) (p : squareChannel G X = X)
    (z : V × V → ℤ) (w : ∀ i j, X i j = (z (i,j) : ℚ))
    {i u j v : V} (q : circuit G i u j v) : (z (i,j) : 𝔽) = z (u,v) := by
  have t := congrFun (congrFun (channel_reflection h p) i) j
  rw [Matrix.smul_apply,channel_swap_circuit h _ q,(fixed_data h p).1.apply u v] at t
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    _root_.SimpleGraph.mul_adjMatrix_apply,_root_.SimpleGraph.adjMatrix_mul_apply,w] at t
  have a : 49 * z (u,v) = z (i,j) +
      2 * ((∑ k ∈ G.neighborFinset i, z (k,j)) + ∑ k ∈ G.neighborFinset j, z (i,k)) +
      4 * (∑ k ∈ G.neighborFinset j, ∑ l ∈ G.neighborFinset i, z (l,k)) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith
  have b := congrArg (Int.cast : ℤ → 𝔽) a
  push_cast at b
  rw [show (49 : 𝔽) = 1 by decide,show (2 : 𝔽) = 0 by decide,show (4 : 𝔽) = 0 by decide,
    one_mul,zero_mul,zero_mul,add_zero,add_zero] at b
  exact b.symm

theorem channel_reading : ChannelReading := by
  intro V _ _ G _ h X p a
  let U := Submodule.span ℚ ({X} : Set (Matrix V V ℚ))
  have b : finrank ℚ U ≤ finrank 𝔽 (⊥ : Submodule 𝔽 (V × V → 𝔽)) := by
    rw [← LinearEquiv.finrank_map_eq (residueFlat V) U]
    refine reduction_dimension 2 _ _ ?_
    rintro z ⟨Y,m,r⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp m
    have w (i j : V) : (c • X) i j = (z (i,j) : ℚ) := congrFun r (i,j)
    have f : squareChannel G (c • X) = c • X := by rw [map_smul,p]
    have zero (i j : V) (t : X i j = 0) : (z (i,j) : 𝔽) = 0 := by
      have u := w i j
      rw [Matrix.smul_apply,t,smul_zero] at u
      have k : z (i,j) = 0 := by exact_mod_cast u.symm
      rw [k,Int.cast_zero]
    apply (Submodule.mem_bot _).mpr
    funext ⟨i,j⟩
    by_cases n : j ∈ across G i
    · obtain ⟨u,v,q⟩ := circuit_of_across h n
      rcases a i u j v q with t|t
      · exact zero i j t
      exact (channel_parity h f z w q).trans (zero u v t)
    obtain ⟨_,d,e,_⟩ := fixed_data h p
    by_cases t : i = j
    · subst j; exact zero i i (d i)
    exact zero i j (e (by_contra fun y => n (mem_across.mpr ⟨t,y⟩)))
  rw [finrank_bot] at b
  by_contra n
  have d : finrank ℚ U = 1 := finrank_span_singleton n
  omega

theorem exterior_reading : ExteriorReading := by
  intro V _ _ G _ h x X p a
  apply channel_reading h X p.1
  intro i u j v q
  have t (i j : V) (m : X i j ≠ 0) : i ∈ across G x ∧ j ∈ across G x := by
    refine ⟨by_contra fun n => m ?_,by_contra fun n => m (p.2 j n i)⟩
    rw [(fixed_data h p.1).1.apply j i,p.2 i n]
  by_cases b : X i j = 0
  · exact Or.inl b
  by_cases c : X u v = 0
  · exact Or.inr c
  exact a i u j v q (t i j b).1 (t u v c).1 (t i j b).2 (t u v c).2

def PairReflection : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ (x : V) (X : Matrix V V ℚ),
    X ∈ commutingPairs G x ↔ X.IsSymm ∧ (∀ i, X i i = 0) ∧
      (∀ ⦃i j⦄, G.Adj i j → X i j = 0) ∧ X * onesMatrix V = 0 ∧
      (∀ j, j ∉ across G x → ∀ i, X i j = 0) ∧
      (1 + (2 : ℚ) • G.adjMatrix ℚ) * X * (1 + (2 : ℚ) • G.adjMatrix ℚ) =
        (49 : ℚ) • channelSwap G X

def PairRecovery : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ (x : V) (W : Matrix V V ℚ),
    W ∈ commutingPairs G x ↔ ∃! q : Matrix V V ℚ × Matrix V V ℚ,
      q.1 ∈ squareSpace G ∧ q.2 ∈ centeredDual G ∧ W = q.2 - q.1 ∧
      (∀ i, q.1 i x = 0 ∧ q.2 i x = 0) ∧
      ∀ j ∈ G.neighborFinset x, ∀ i, q.1 i j = q.2 i j

theorem pair_reflection : PairReflection := by
  intro V _ _ G _ h x X
  have t (s : X.IsSymm) (c : X * onesMatrix V = 0) :
      (1 + (2 : ℚ) • G.adjMatrix ℚ) * X * (1 + (2 : ℚ) • G.adjMatrix ℚ) =
        (49 : ℚ) • channelTurn G X := by
    have z : channelRoot G * X * onesMatrix V = 0 := by
      rw [Matrix.mul_assoc,c,Matrix.mul_zero]
    rw [channel_turn_apply,channel_root_right z,channel_root_left (channel_symmetric_center s c)]
    simp only [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,
      Matrix.smul_mul]
    module
  constructor
  · intro p
    obtain ⟨s,d,e,_,c⟩ := fixed_data h p.1
    exact ⟨s,d,e,c,p.2,by rw [t s c,(channel_fixed h p.1).2.1]⟩
  rintro ⟨s,d,e,c,z,r⟩
  rw [t s c] at r
  have a := smul_right_injective _ (by norm_num : (49 : ℚ) ≠ 0) r
  refine ⟨?_,z⟩
  change channelSwap G (channelTurn G X) = X
  rw [a,channel_swap_sq h,channel_far_fix s d e]

theorem pair_recovery : PairRecovery := by
  intro V _ _ G _ h x W
  constructor
  · intro p
    have m : W ∈ squareSpace G ⊔ centeredDual G := by
      rw [← channel_splitting h]
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr p.1)
    obtain ⟨X,a,B,b,rfl⟩ := Submodule.mem_sup.mp m
    have z (i : V) : X i x = 0 ∧ B i x = 0 := by
      have u := p.2 x (by simp) i
      rw [Matrix.add_apply] at u
      have v : channelSwap G (X+B) i x = 0 := by
        by_cases n : x ∈ across G i
        · obtain ⟨j,k,q⟩ := circuit_of_across h n
          rw [channel_swap_circuit h _ q,p.2 k (by simp [q.2.2.2.2.1]),
            p.2 j (by simp [q.2.2.2.1.symm])]
          norm_num
        exact channel_swap_close _ n
      rw [map_add,channel_square_swap h a,channel_dual_swap h b,Matrix.add_apply,Matrix.neg_apply] at v
      constructor <;> linarith
    refine ⟨(-X,B),⟨(squareSpace G).neg_mem a,b,by simp [add_comm],?_,?_⟩,?_⟩
    · intro i
      exact ⟨by change (-X) i x = 0; rw [Matrix.neg_apply,(z i).1,neg_zero],(z i).2⟩
    · intro j hj i
      have t := p.2 j (fun n => (mem_across.mp n).2 ((G.mem_neighborFinset _ _).mp hj)) i
      rw [Matrix.add_apply] at t
      change (-X) i j = B i j
      rw [Matrix.neg_apply,eq_neg_of_add_eq_zero_left t,neg_neg]
    rintro ⟨Y,C⟩ ⟨y,c,w,_,_⟩
    change X+B = C-Y at w
    have v := congrArg (channelSwap G) w
    rw [map_add,map_sub,channel_square_swap h a,channel_square_swap h y,
      channel_dual_swap h b,channel_dual_swap h c] at v
    apply Prod.ext <;> ext i j <;>
      have l := congrFun (congrFun w i) j <;>
      have r := congrFun (congrFun v i) j <;>
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply] at l r ⊢ <;> linarith
  rintro ⟨⟨X,B⟩,⟨a,b,rfl,z,d⟩,_⟩
  refine ⟨by rw [map_sub,channel_dual_fixed h b,channel_square_fixed h a],?_⟩
  intro j n i
  rw [Matrix.sub_apply,sub_eq_zero]
  by_cases t : x = j
  · subst j; exact (z i).2.trans (z i).1.symm
  exact (d j ((G.mem_neighborFinset _ _).mpr (by_contra fun e => n (mem_across.mpr ⟨t,e⟩))) i).symm

end Conway99.Correspondence
