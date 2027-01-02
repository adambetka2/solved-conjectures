module

public import Conway99.DistantCorner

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
local notation "d" => impulse x y u v
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)
open Diagonal
local notation "Λ" => linkMatrix G
local notation "S" => linkSites G
local notation "N" => G.neighborFinset
local notation "X₁" => advances G y x
local notation "X₂" => advances G x y
local notation "ω" => distantWeight G
local notation "R" => contactDefect G

def jointWeight (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x y u v : V) : Matrix V V ℚ :=
  Matrix.of fun a b => distantWeight G x y u v a b + distantWeight G u v x y a b

local notation "Ω" => jointWeight G

lemma joint_apply (x y u v a b : V) : Ω x y u v a b = ω x y u v a b + ω u v x y a b := rfl

lemma joint_nonneg (x y u v a b : V) : 0 ≤ Ω x y u v a b :=
  add_nonneg (weight_nonneg _ _ _ _ _ _) (weight_nonneg _ _ _ _ _ _)

lemma joint_swap (x y u v : V) : Ω u v x y = Ω x y u v := by
  ext i j; rw [joint_apply,joint_apply,add_comm]

lemma joint_out (m : b ∉ across G a) (x y u v : V) : Ω x y u v a b = 0 := by
  have e {x y u v : V} : ω x y u v a b = 0 := by
    apply le_antisymm _ (weight_nonneg _ _ _ _ _ _)
    by_contra! p
    exact m (weight_away p).1
  rw [joint_apply,e,e,add_zero]

lemma weight_unshared (q : circuit G x u y v) (p : 0 < ω x y u v a b) :
    Ω x y u v a b = ω x y u v a b ∧ Ω x y u v b a = 0 := by
  obtain ⟨l,r,_⟩ := weight_sites p
  have s := mem_advances.mp l
  have t := mem_advances.mp r
  have f : u ∈ common G x y := mem_common.mpr ⟨q.2.2.1,q.2.2.2.1.symm⟩
  have g : v ∈ common G x y := mem_common.mpr ⟨q.2.2.2.2.2.symm,q.2.2.2.2.1⟩
  have z {i j : V} (e : i ∈ common G x y) (k : j ∈ common G x y)
      (w : G.Adj i a) (m : G.Adj j b) : False :=
    (weight_away p).2.1 ⟨mem_tips.mpr ⟨s.1,_,e,w.symm⟩,
      mem_tips.mpr ⟨t.1,_,common_symm G x y ▸ k,m.symm⟩⟩
  have e : ω x y u v b a = 0 := by
    apply le_antisymm _ (weight_nonneg _ _ _ _ _ _)
    by_contra! a₀
    exact (mem_across.mp t.2).2 (mem_advances.mp (weight_sites a₀).1).1
  have w : ω u v x y a b = 0 := by
    apply le_antisymm _ (weight_nonneg _ _ _ _ _ _)
    by_contra! a₀
    obtain ⟨l',r',_⟩ := weight_sites a₀
    exact z f g (mem_advances.mp l').1 (mem_advances.mp r').1
  have o : ω u v x y b a = 0 := by
    apply le_antisymm _ (weight_nonneg _ _ _ _ _ _)
    by_contra! a₀
    obtain ⟨l',r',_⟩ := weight_sites a₀
    exact z g f (mem_advances.mp r').1 (mem_advances.mp l').1
  rw [joint_apply,joint_apply,e,w,o,add_zero,add_zero]
  exact ⟨rfl,rfl⟩

lemma weight_other (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (t : circuit G a i b j) (p : 0 < ω x y u v a b) : Ω x y u v i j = 0 := by
  have e : ω x y u v i j = 0 := by
    apply le_antisymm _ (weight_nonneg _ _ _ _ _ _)
    by_contra! n
    obtain ⟨l,r,_⟩ := weight_sites n
    have f := (weight_away p).2.2.2.2
    rw [weight_through h t,show A x i = 1 by simp [(mem_advances.mp l).1],
      show A y j = 1 by simp [(mem_advances.mp r).1]] at f
    linarith only [f,(adj_zero_one G x j).1,(adj_zero_one G y i).1]
  have w : ω u v x y i j = 0 := by
    apply le_antisymm _ (weight_nonneg _ _ _ _ _ _)
    by_contra! n
    obtain ⟨l,r,_⟩ := weight_sites n
    exact (weight_away p).2.2.1 ⟨i,j,(weight_common q p t.2.2.1 t.2.2.2.1.symm).1,
      (weight_common q p t.2.2.2.2.2.symm t.2.2.2.2.1).1,(mem_advances.mp l).1,
      (mem_advances.mp r).1,t⟩
  rw [joint_apply,e,w,add_zero]

lemma joint_local (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (t : circuit G a i b j) (p : 0 < Ω x y u v a b) :
    Ω x y u v a b + Ω x y u v b a + Ω x y u v i j + Ω x y u v j i ≤
      (R d a b + R d i j)^2 := by
  by_cases b₀ : 0 < ω x y u v a b
  · rw [(weight_unshared q b₀).1,(weight_unshared q b₀).2,weight_other h q t b₀,
      weight_other h q t.rev b₀,add_zero,add_zero,add_zero]
    exact distant_local h q t b₀
  have w : 0 < ω u v x y a b := by rw [joint_apply] at p; linarith only [p,le_of_not_gt b₀]
  have s := q.rot.rev
  rw [← joint_swap,(weight_unshared s w).1,(weight_unshared s w).2,weight_other h s t w,
    weight_other h s t.rev w,add_zero,add_zero,add_zero]
  have e := distant_local h s t w
  have f : impulse u v x y = -d := by unfold impulse; abel
  have m : R (-d) = -R d := by
    simp only [contactDefect,map_neg,Matrix.neg_mul,Matrix.mul_neg]
    abel
  rw [f,m,Matrix.neg_apply,Matrix.neg_apply,← neg_add,neg_sq] at e
  exact e

theorem joint_exclusive (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (t : circuit G a i b j) :
    Ω x y u v a b + Ω x y u v b a + Ω x y u v i j + Ω x y u v j i ≤
      (R d a b + R d i j)^2 := by
  have s := defect_symm h (impulse_symm x y u v)
  by_cases f : 0 < Ω x y u v a b
  · exact joint_local h q t f
  by_cases g : 0 < Ω x y u v b a
  · have e := joint_local h q t.rot.rot.rev g
    rw [s.apply a b] at e
    linarith only [e]
  by_cases k : 0 < Ω x y u v i j
  · have e := joint_local h q t.rot.rev k
    rw [add_comm (R d i j)] at e
    linarith only [e]
  by_cases l : 0 < Ω x y u v j i
  · have e := joint_local h q t.rev.rot.rev l
    rw [s.apply i j,add_comm (R d i j)] at e
    linarith only [e]
  exact le_trans (b := 0) (by linarith only [f,g,k,l]) (sq_nonneg _)

def equalWeight (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (X : Matrix V V ℚ) (a b : V) : ℚ := (X a b + X b a)/2 - signProjection G X a b

lemma equal_out (h : G.IsSRGWith 99 14 1 2) (m : b ∉ across G a) (x y u v : V) :
    equalWeight G (Ω x y u v) a b = 0 := by
  have t : a ∉ across G b := fun k => m (Diagonal.reverse k)
  rw [equalWeight,joint_out m,joint_out t,(show Opposed G (P (Ω x y u v)) from
    (sign_proj h).map_mem _).out m]
  norm_num

lemma equal_bound (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (m : b ∈ across G a) :
    equalWeight G (Ω x y u v) a b ≤ ((R d - P (R d)) a b)^2 := by
  obtain ⟨i,j,t⟩ := circuit_of_across h m
  have e := defect_symm h (impulse_symm x y u v)
  rw [equalWeight,Matrix.sub_apply,sign_circuit h _ t,sign_circuit h _ t,e.apply a b,e.apply i j]
  linarith only [joint_exclusive h q t]

lemma equal_total (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    (∑ a, ∑ b, equalWeight G X a b) = ∑ a, ∑ b, X a b := by
  have e := (show Opposed G (P X) from (sign_proj h).map_mem _).total h
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,onesMatrix,Matrix.of_apply,mul_one] at e
  simp only [equalWeight,sum_sub_distrib,← sum_div,sum_add_distrib,e]
  rw [sum_comm (f := fun a b => X b a)]
  ring

theorem distant_mass (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    106 ≤ ∑ a, ∑ b, equalWeight G (Ω x y u v) a b := by
  rw [equal_total h]
  simp only [joint_apply,sum_add_distrib]
  linarith only [distant_weight h q,distant_weight h q.rot.rev]

end Conway99.Correspondence
