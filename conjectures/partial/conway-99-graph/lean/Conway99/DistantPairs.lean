module

public import Conway99.DimensionTargets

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

def throughCorner (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x a b : V) : ℚ :=
  ∑ i ∈ common G x a, G.adjMatrix ℚ i b

lemma through_nonneg (x a b : V) : 0 ≤ throughCorner G x a b :=
  sum_nonneg fun _ _ => (adj_zero_one G _ _).1

lemma through_count (h : G.IsSRGWith 99 14 1 2) (q : circuit G a i b j) (x : V) :
    throughCorner G x a b = A x i + A x j := by
  have t : throughCorner G x a b = (#(N x ∩ common G a b) : ℚ) := by
    rw [throughCorner]
    simp only [adj_cross (G := G) (y := b),_root_.SimpleGraph.adjMatrix_apply,sum_boole]
    congr 2
    ext z
    simp [and_assoc]
  rw [t]
  have e : (∑ z ∈ common G a b, A x z) = (#(N x ∩ common G a b) : ℚ) := by
    simp only [_root_.SimpleGraph.adjMatrix_apply,sum_boole]
    congr 2
    ext z
    simp [and_comm,and_assoc]
  rw [← e,q.parents h,sum_pair q.2.1]

lemma through_row (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) (t : a ∈ X₁) :
    (∑ b ∈ X₂, throughCorner G x a b) ≤ 2 := by
  have w := (mem_advances.mp t).1
  obtain ⟨i,f⟩ := card_eq_one.mp (Diagonal.one h w)
  have e : G.Adj x i := (mem_common.mp (f.symm ▸ mem_singleton_self _ : i ∈ common G x a)).1
  simp only [throughCorner,f,sum_singleton]
  simp only [_root_.SimpleGraph.adjMatrix_apply,sum_boole]
  have u : ((advances G x y).filter (G.Adj i)) ⊆ common G y i := by
    intro b z
    exact mem_common.mpr ⟨(mem_advances.mp (mem_filter.mp z).1).1,(mem_filter.mp z).2⟩
  have n : y ≠ i := fun k => (mem_across.mp m).2 (k.symm ▸ e)
  exact_mod_cast (card_le_card u).trans (common_two h n)

lemma through_mass (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    (∑ a ∈ X₁, ∑ b ∈ X₂, throughCorner G x a b) ≤ 24 := by
  apply (sum_le_sum fun _ t => through_row h m t).trans
  rw [sum_const,advance_size h (Diagonal.reverse m)]
  norm_num

lemma link_cross_return (h : G.IsSRGWith 99 14 1 2)
    (m₀ : y ∈ across G x) (a₁ : a ∈ X₁) (m : b ∈ across G a)
    (n : 0 < (Λ y x * A) b a) : 1 ≤ (Λ x y * A) a b := by
  rw [link_adj] at n ⊢
  obtain ⟨i,s,p⟩ := exists_ne_zero_of_sum_ne_zero n.ne'
  have e : G.Adj i a := by
    by_contra v
    simp [v] at p
  obtain ⟨z,q,f⟩ := (mem_linkSites h).mp s
  have l : z ≠ a := fun k => (mem_across.mp m).2 (k ▸ q.2.2.2.1.symm)
  have k : circuit G x a i z := ⟨fun g => (mem_across.mp m₀).2 (g.symm ▸ q.2.2.2.2.2),
    l.symm,(mem_advances.mp a₁).1,e.symm,
      q.2.2.2.2.1.symm,f.symm⟩
  have t : z ∈ S x y a := (mem_linkSites h).mpr ⟨i,k,q.2.2.2.2.2.symm⟩
  have z₁ : A z b = 1 := by simp [q.2.2.2.1.symm]
  rw [← z₁]
  exact single_le_sum (f := fun z => A z b) (fun _ _ => (adj_zero_one G _ _).1) t

lemma advance_degree (h : G.IsSRGWith 99 14 1 2) (t : a ∈ X₁) :
    (∑ b ∈ X₂, A a b) = ((S x y a).card : ℚ) := by
  rw [link_card h (mem_advances.mp t).1]
  simp only [_root_.SimpleGraph.adjMatrix_apply,sum_boole]
  congr 2
  ext b
  simp

lemma advance_edges (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (∑ a ∈ X₁, ((S x y a).card : ℚ)) = 22 := by
  have m := mem_across.mpr ⟨q.1,q.missing h⟩
  have s : X₁ = N x \ common G x y := by
    ext z
    simp only [mem_advances,mem_sdiff,mem_common,mem_across,_root_.SimpleGraph.mem_neighborFinset]
    have w : G.Adj x z → y ≠ z := fun a k => q.missing h (k.symm ▸ a)
    tauto
  have t := sum_sdiff (f := fun a => (S x y a).card) (show common G x y ⊆ N x from inter_subset_left)
  rw [link_mass h m,← s,q.parents h,sum_pair q.2.1,link_parent_degree h m q.2.2.1 q.2.2.2.1.symm,
    link_parent_degree h m q.2.2.2.2.2.symm q.2.2.2.2.1] at t
  rw [← Nat.cast_sum]
  exact_mod_cast (show ∑ a ∈ X₁, (S x y a).card = 22 by omega)

def awayStep (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y a b : V) : ℚ :=
  if b ∈ across G a then (linkMatrix G x y * G.adjMatrix ℚ) a b else 0

lemma away_nonneg (x y a b : V) : 0 ≤ awayStep G x y a b := by
  rw [awayStep]; split
  · exact link_adj_pos _ _ _ _
  exact le_rfl

lemma away_single (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) (t : i ∈ S x y a) :
    (∑ b ∈ X₂, if b ∈ across G a then A i b else 0) ≤ 1 := by
  obtain ⟨z,q,f⟩ := (mem_linkSites h).mp t
  have n : y ≠ i := fun e => (mem_across.mp m).2 (e.symm ▸ link_last t)
  have s := common_two h n
  have e : ((X₂ ∩ across G a).filter (G.Adj i)) ⊆ (common G y i).erase z := by
    intro b w
    obtain ⟨c,l⟩ := mem_filter.mp w
    obtain ⟨u,v⟩ := mem_inter.mp c
    have neq : b ≠ z := fun k => (mem_across.mp v).2 (k.symm ▸ q.2.2.2.1)
    exact mem_erase.mpr ⟨neq,mem_common.mpr ⟨(mem_advances.mp u).1,l⟩⟩
  rw [← sum_filter,filter_mem_eq_inter]
  simp only [_root_.SimpleGraph.adjMatrix_apply,sum_boole]
  have v := card_le_card e
  rw [card_erase_of_mem (mem_common.mpr ⟨f,q.2.2.2.2.1.symm⟩)] at v
  exact_mod_cast (show #((X₂ ∩ across G a).filter (G.Adj i)) ≤ 1 by omega)

lemma away_row (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) (a : V) :
    (∑ b ∈ X₂, awayStep G x y a b) ≤ ((S x y a).card : ℚ) := by
  simp only [awayStep,link_adj,ite_sum_zero]
  rw [sum_comm]
  apply (sum_le_sum (fun _ t => away_single h m t)).trans
  rw [sum_const,nsmul_eq_mul,mul_one]

end Conway99.Correspondence
