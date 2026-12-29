module

public import Conway99.DistantPairs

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

def crossConflict (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x u v a b : V) : Prop :=
  ∃ i j, i ≠ x ∧ j ≠ x ∧ G.Adj u i ∧ G.Adj v j ∧ circuit G a i b j

instance crossDec (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x u v a b : V) :
    Decidable (crossConflict G x u v a b) := by unfold crossConflict; infer_instance

lemma conflict_unique (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (w : a ∈ X₁) (s : crossConflict G x u v a b) (t : crossConflict G x u v a z) :
    b = z := by
  obtain ⟨i,j,n,k,p,r,c⟩ := s
  obtain ⟨i',j',n',k',p',r',c'⟩ := t
  have f {a u i j : V} (e : a ≠ u) (l : G.Adj a x) (g : G.Adj u x)
      (w : i ≠ x) (d : j ≠ x) (t : G.Adj a i) (s : G.Adj u i)
      (t' : G.Adj a j) (s' : G.Adj u j) : i = j := by
    have a₀ : circuit G a x u i := ⟨e,w.symm,l,g.symm,s,t.symm⟩
    have t₀ := mem_common.mpr ⟨t',s'⟩
    rw [a₀.parents h,mem_insert,mem_singleton] at t₀
    exact (t₀.resolve_left d).symm
  have e := (mem_advances.mp w).1
  have z₁ := (mem_across.mp (mem_advances.mp w).2).2
  have a₀ := f (fun g : a = u => z₁ (g.symm ▸ q.2.2.2.1.symm)) e.symm
    q.2.2.1.symm n n' c.2.2.1 p c'.2.2.1 p'
  have b₀ := f (fun g : a = v => z₁ (g.symm ▸ q.2.2.2.2.1)) e.symm
    q.2.2.2.2.2 k k' c.2.2.2.2.2.symm r c'.2.2.2.2.2.symm r'
  subst i'
  subst j'
  rcases common_pair h c.rot c'.rot with o|o
  · exact o.1
  exact (c'.1 o.1).elim

lemma conflict_tip (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v)
    (n : a ∈ tips G x y) : ¬crossConflict G x u v a b := by
  rintro ⟨i,j,l,r,e,f,t⟩
  obtain ⟨s,w,m,d⟩ := mem_tips.mp n
  rw [q.parents h,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact l (Diagonal.unique h d t.2.2.1 e s.symm q.2.2.1.symm)
  exact r (Diagonal.unique h d t.2.2.2.2.2.symm f s.symm q.2.2.2.2.2)

lemma advance_tips (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    tips G x y ⊆ X₁ := by
  intro a t
  have w := (mem_tips.mp t).1
  exact mem_advances.mpr ⟨w,mem_across.mpr ⟨fun e => (mem_across.mp m).2 (e.symm ▸ w),
    tip_private h m t⟩⟩

lemma conflict_row (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) (w : a ∈ X₁) :
    (∑ b ∈ X₂, if crossConflict G x u v a b then (1 : ℚ) else 0) +
      (if a ∈ tips G x y then 1 else 0) ≤ 1 := by
  by_cases n : a ∈ tips G x y
  · simp [conflict_tip h q n,n]
  rw [ite_eq_right n,add_zero,sum_boole]
  have z : ((advances G x y).filter (crossConflict G x u v a)).card ≤ 1 :=
    card_le_one.mpr fun _ l _ r => conflict_unique h q w (mem_filter.mp l).2 (mem_filter.mp r).2
  exact_mod_cast z

lemma conflict_mass (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (∑ a ∈ X₁, ∑ b ∈ X₂, if crossConflict G x u v a b then (1 : ℚ) else 0) ≤ 10 := by
  have m := mem_across.mpr ⟨q.1,q.missing h⟩
  have t := sum_le_sum (s := X₁) fun _ w => conflict_row h q w
  rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (advance_tips h m),
    sum_const,advance_size h (Diagonal.reverse m),tips_card h m] at t
  norm_num only [Nat.cast_ofNat,nsmul_eq_mul,mul_one] at t
  linarith only [t]

lemma through_tip (h : G.IsSRGWith 99 14 1 2)
    (n : a ∈ tips G x y) :
    (∑ b ∈ X₂, throughCorner G x a b) ≤ 1 := by
  obtain ⟨e,i,t,k⟩ := mem_tips.mp n
  have l := mem_common.mp t
  have o : common G x a = {i} := by
    obtain ⟨b,w⟩ := card_eq_one.mp (Diagonal.one h e)
    have f : i ∈ common G x a := mem_common.mpr ⟨l.1,k⟩
    rw [w,mem_singleton] at f
    rw [f,w]
  simp only [throughCorner,o,sum_singleton]
  exact (sum_le_sum_of_subset_of_nonneg (show X₂ ⊆ N y from inter_subset_left)
    (fun _ _ _ => (adj_zero_one G _ _).1)).trans_eq (common_sum h l.2)

lemma through_bound (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    (∑ a ∈ X₁, ∑ b ∈ X₂, throughCorner G x a b) ≤ 22 := by
  have f (a : V) (w : a ∈ X₁) :
      ∑ b ∈ X₂, throughCorner G x a b ≤ 2 - if a ∈ tips G x y then 1 else 0 := by
    split
    next t => norm_num; exact through_tip h t
    rw [sub_zero]
    exact through_row h m w
  apply (sum_le_sum f).trans
  rw [sum_sub_distrib,sum_const,advance_size h (Diagonal.reverse m),sum_boole,
    filter_mem_eq_inter,inter_eq_right.mpr (advance_tips h m),tips_card h m]
  norm_num

end Conway99.Correspondence
