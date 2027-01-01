module

public import Conway99.DistantConflicts

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G
local notation "U" => reduced G
local notation "B" => potential G
local notation "H" => halfLaplacian G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)
open Diagonal
local notation "Λ" => linkMatrix G
local notation "S" => linkSites G
local notation "N" => G.neighborFinset
local notation "X₁" => advances G y x
local notation "X₂" => advances G x y

def throughSum (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y a b : V) : ℚ :=
  throughCorner G x a b + throughCorner G y b a

def tipPairCost (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y a b : V) : ℚ :=
  (if a ∈ tips G x y then 1 else 0) * (if b ∈ tips G y x then 1 else 0)

def distantScore (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y u v a b : V) : ℚ :=
  1 - G.adjMatrix ℚ a b - tipPairCost G x y a b -
    (if crossConflict G x u v a b then 1 else 0) - awayStep G x y a b -
    3/4 * throughSum G x y a b

def distantWeight (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y u v a b : V) : ℚ :=
  if a ∈ advances G y x then
    if b ∈ advances G x y then max 0 (distantScore G x y u v a b) else 0
  else 0

local notation "ω" => distantWeight G

lemma weight_nonneg (x y u v a b : V) : 0 ≤ ω x y u v a b := by
  unfold distantWeight
  split_ifs
  · exact le_max_left _ _
  all_goals exact le_rfl

lemma two_tip_mass (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    (∑ a ∈ X₁, ∑ b ∈ X₂, tipPairCost G x y a b) = 4 := by
  unfold tipPairCost
  rw [← sum_mul_sum,sum_boole,sum_boole,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr (advance_tips h m),inter_eq_right.mpr (advance_tips h (Diagonal.reverse m)),
    tips_card h m,tips_card h (Diagonal.reverse m)]
  norm_num

lemma through_total (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    (∑ a ∈ X₁, ∑ b ∈ X₂, throughSum G x y a b) ≤ 44 := by
  simp only [throughSum,sum_add_distrib]
  rw [sum_comm (s := X₁) (t := X₂) (f := fun a b => throughCorner G y b a)]
  linarith only [through_bound h m,through_bound h (Diagonal.reverse m)]

lemma distant_score_floor (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    53 ≤ ∑ a ∈ X₁, ∑ b ∈ X₂, distantScore G x y u v a b := by
  have m := mem_across.mpr ⟨q.1,q.missing h⟩
  have e : (∑ a ∈ X₁, ∑ b ∈ X₂, A a b) = 22 :=
    (sum_congr rfl fun _ w => advance_degree h w).trans (advance_edges h q)
  have f : (∑ a ∈ X₁, ∑ b ∈ X₂, awayStep G x y a b) ≤ 22 :=
    (sum_le_sum fun a _ => away_row h m a).trans_eq (advance_edges h q)
  have g : (∑ _a ∈ X₁, ∑ _b ∈ X₂, (1 : ℚ)) = 144 := by
    simp only [sum_const,advance_size h m,advance_size h (Diagonal.reverse m)]
    norm_num
  simp only [distantScore,sum_sub_distrib,← mul_sum,e,g,two_tip_mass h m]
  linarith only [f,conflict_mass h q,through_total h m]

theorem distant_weight (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    53 ≤ ∑ a, ∑ b, ω x y u v a b := by
  simp only [distantWeight,← ite_sum_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  exact (distant_score_floor h q).trans
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_max_right _ _)

lemma through_sum_nonneg (x y a b : V) : 0 ≤ throughSum G x y a b :=
  add_nonneg (through_nonneg _ _ _) (through_nonneg _ _ _)

lemma score_control (x y u v a b : V) :
    distantScore G x y u v a b ≤ 1 - 3/4 * throughSum G x y a b := by
  have e : 0 ≤ tipPairCost G x y a b := by unfold tipPairCost; split_ifs <;> norm_num
  rw [distantScore]
  split <;> linarith only [away_nonneg (G := G) x y a b,e,(adj_zero_one G a b).1]

lemma weight_sites (p : 0 < ω x y u v a b) :
    a ∈ X₁ ∧ b ∈ X₂ ∧ ω x y u v a b = distantScore G x y u v a b := by
  unfold distantWeight at p ⊢
  split_ifs at p ⊢ <;> simp_all only [lt_self_iff_false,true_and,max_eq_right,
    lt_max_iff,false_or,le_of_lt]

lemma weight_away (p : 0 < ω x y u v a b) :
    b ∈ across G a ∧ ¬(a ∈ tips G x y ∧ b ∈ tips G y x) ∧
    ¬crossConflict G x u v a b ∧ awayStep G x y a b < 1 ∧ throughSum G x y a b < 4/3 := by
  obtain ⟨l,r,f⟩ := weight_sites p
  have n : a ≠ b := fun k =>
    (mem_across.mp (mem_advances.mp r).2).2 (k ▸ (mem_advances.mp l).1)
  have w := score_control (G := G) x y u v a b
  rw [f] at p
  have t : throughSum G x y a b < 4/3 := by linarith
  have z : 0 ≤ throughSum G x y a b := through_sum_nonneg _ _ _ _
  have g : 0 ≤ awayStep G x y a b := away_nonneg _ _ _ _
  have e : 0 ≤ tipPairCost G x y a b := by unfold tipPairCost; split_ifs <;> norm_num
  have c : 0 ≤ (if crossConflict G x u v a b then (1 : ℚ) else 0) := by split <;> norm_num
  rw [distantScore] at p
  refine ⟨mem_across.mpr ⟨n,fun j => ?_⟩,fun i => ?_,fun o => ?_,?_,t⟩
  · rw [show A a b = 1 by simp [j]] at p
    linarith only [p,c,e,g,z]
  · have u₀ : tipPairCost G x y a b = 1 := by simp [tipPairCost,i.1,i.2]
    linarith only [p,c,g,z,u₀,(adj_zero_one G a b).1]
  · rw [ite_eq_left o] at p
    linarith only [p,e,g,z,(adj_zero_one G a b).1]
  linarith only [p,c,e,z,(adj_zero_one G a b).1]

end Conway99.Correspondence
