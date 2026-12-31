module

public import Conway99.CubeLabels
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {f : V → ℂ} {x y z u v : V} {α β : ℂ}

lemma cube_values (a : α^3 = 1) (b : β^3 = 1) (n : β ≠ α) {w : ℂ} (c : w^3 = 1) :
    w = α ∨ w = β ∨ w = -α - β := by
  have q : α^2 + α * β + β^2 = 0 := by
    have k : (β - α) * (α^2 + α * β + β^2) = 0 := by linear_combination b - a
    exact (mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr n)
  have k : (w - α) * ((w - β) * (w - (-α - β))) = 0 := by linear_combination c - a - (w - α) * q
  rcases mul_eq_zero.mp k with k|k
  · exact .inl (sub_eq_zero.mp k)
  rcases mul_eq_zero.mp k with k|k
  · exact .inr (.inl (sub_eq_zero.mp k))
  exact .inr (.inr (sub_eq_zero.mp k))

noncomputable def colored (f : V → ℂ) (α : ℂ) : Finset V := by
  classical exact univ.filter fun x => f x = α

lemma mem_colored : x ∈ colored f α ↔ f x = α := by
  classical
  unfold colored
  simp

lemma six_neighbors (h : G.IsSRGWith 99 14 1 2) (p : CubeLabel G f) (n : ∃ x y, f x ≠ f y)
    (b : β^3 = 1) (d : β ≠ f x) : (G.neighborFinset x ∩ colored f β).card = 6 := by
  classical
  let γ := -f x - β
  have g : γ^3 = 1 := by
    have q : (f x)^2 + f x * β + β^2 = 0 := by
      have k : (β - f x) * ((f x)^2 + f x * β + β^2) = 0 := by linear_combination b - p.cube x
      exact (mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr d)
    linear_combination -3 * β * q - p.cube x + 2 * b
  have dg : γ ≠ f x := by
    intro e
    have k : β = -2 * f x := by linear_combination -e
    rw [k,mul_pow,p.cube x] at b
    norm_num at b
  have bg : β ≠ γ := by
    intro e
    have k : f x = -2 * β := by linear_combination e
    have c := p.cube x
    rw [k,mul_pow,b] at c
    norm_num at c
  have move {β γ : ℂ} (e : f x + β + γ = 0) (d : β ≠ f x) :
      ∀ y ∈ G.neighborFinset x ∩ colored f β, mate h x y ∈ G.neighborFinset x ∩ colored f γ := by
    intro y m
    obtain ⟨a,c⟩ := mem_inter.mp m
    have a : G.Adj x y := by simpa using a
    have c := mem_colored.mp c
    have o := mate_adj h a
    refine mem_inter.mpr ⟨by simpa using o.1,mem_colored.mpr ?_⟩
    rcases cube_triangle h p a o.1 o.2 with ⟨i,_⟩|k
    · exact (d (c.symm.trans i)).elim
    rw [c] at k
    linear_combination k - e
  have back (β : ℂ) : ∀ y ∈ G.neighborFinset x ∩ colored f β, mate h x (mate h x y) = y := by
    intro y m
    have a : G.Adj x y := by simpa using (mem_inter.mp m).1
    exact mate_eq h (mate_adj h a).1 a (mate_adj h a).2.symm
  have s1 : f x + β + γ = 0 := by simp only [γ]; ring
  have s2 : f x + γ + β = 0 := by simp only [γ]; ring
  have eq : (G.neighborFinset x ∩ colored f β).card = (G.neighborFinset x ∩ colored f γ).card :=
    card_nbij' (fun y => mate h x y) (fun y => mate h x y) (move s1 d) (move s2 dg) (back β) (back γ)
  have parts : G.neighborFinset x = alike G f x ∪
      ((G.neighborFinset x ∩ colored f β) ∪ (G.neighborFinset x ∩ colored f γ)) := by
    ext y
    simp only [mem_union,mem_inter,mem_alike,mem_colored,_root_.SimpleGraph.mem_neighborFinset]
    constructor
    · intro a
      rcases cube_values (p.cube x) b d (p.cube y) with i|i|i
      · exact .inl ⟨a,i⟩
      · exact .inr (.inl ⟨a,i⟩)
      exact .inr (.inr ⟨a,i⟩)
    rintro (i|i|i) <;> exact i.1
  have count := congrArg card parts
  rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,card_union_of_disjoint,
    card_union_of_disjoint,alike_two h p n,← eq] at count
  · omega
  · refine disjoint_left.mpr fun y i j => bg ?_
    exact (mem_colored.mp (mem_inter.mp i).2).symm.trans (mem_colored.mp (mem_inter.mp j).2)
  refine disjoint_left.mpr fun y i j => ?_
  have i := (mem_alike.mp i).2
  rcases mem_union.mp j with j|j
  · exact d ((mem_colored.mp (mem_inter.mp j).2).symm.trans i)
  exact dg ((mem_colored.mp (mem_inter.mp j).2).symm.trans i)

lemma colored_equal (h : G.IsSRGWith 99 14 1 2) (p : CubeLabel G f) (n : ∃ x y, f x ≠ f y)
    (a : α^3 = 1) (b : β^3 = 1) (d : β ≠ α) : (colored f α).card = (colored f β).card := by
  classical
  have s := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := colored f α)
    (t := colored f β) G.Adj
  have i : ∑ x ∈ colored f α, (bipartiteAbove G.Adj (colored f β) x).card =
      ∑ x ∈ colored f α, 6 := by
    refine sum_congr rfl fun x m => ?_
    have e := mem_colored.mp m
    rw [← six_neighbors h p n b (x := x) (by rw [e]; exact d)]
    congr 1
    ext y
    simp [bipartiteAbove,and_comm]
  have j : ∑ y ∈ colored f β, (bipartiteBelow G.Adj (colored f α) y).card =
      ∑ y ∈ colored f β, 6 := by
    refine sum_congr rfl fun y m => ?_
    have e := mem_colored.mp m
    rw [← six_neighbors h p n a (x := y) (by rw [e]; exact d.symm)]
    congr 1
    ext x
    simp [bipartiteBelow,and_comm,_root_.SimpleGraph.adj_comm]
  rw [i,j,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at s
  omega

lemma colored_card (h : G.IsSRGWith 99 14 1 2) (p : CubeLabel G f) (n : ∃ x y, f x ≠ f y)
    (x : V) : (colored f (f x)).card = 33 := by
  classical
  obtain ⟨y,d⟩ : ∃ y, f y ≠ f x := by
    by_contra! t
    obtain ⟨a,b,n⟩ := n
    exact n ((t a).trans (t b).symm)
  let γ := -f x - f y
  have q : (f x)^2 + f x * f y + (f y)^2 = 0 := by
    have k : (f y - f x) * ((f x)^2 + f x * f y + (f y)^2) = 0 := by
      linear_combination p.cube y - p.cube x
    exact (mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr d)
  have g : γ^3 = 1 := by linear_combination -3 * f y * q - p.cube x + 2 * p.cube y
  have gx : γ ≠ f x := by
    intro e
    have k : f y = -2 * f x := by linear_combination -e
    have c := p.cube y
    rw [k,mul_pow,p.cube x] at c
    norm_num at c
  have gy : γ ≠ f y := by
    intro e
    have k : f x = -2 * f y := by linear_combination -e
    have c := p.cube x
    rw [k,mul_pow,p.cube y] at c
    norm_num at c
  have a := colored_equal h p n (p.cube x) (p.cube y) d
  have b := colored_equal h p n (p.cube x) g gx
  have parts : (univ : Finset V) = colored f (f x) ∪ (colored f (f y) ∪ colored f γ) := by
    ext w
    simp only [mem_univ,mem_union,mem_colored,true_iff]
    exact cube_values (p.cube x) (p.cube y) d (p.cube w)
  have count := congrArg card parts
  rw [card_univ,h.card,card_union_of_disjoint,card_union_of_disjoint,← a,← b] at count
  · omega
  · exact disjoint_left.mpr fun w i j => gy ((mem_colored.mp j).symm.trans (mem_colored.mp i))
  refine disjoint_left.mpr fun w i j => ?_
  rcases mem_union.mp j with j|j
  · exact d ((mem_colored.mp j).symm.trans (mem_colored.mp i))
  exact gx ((mem_colored.mp j).symm.trans (mem_colored.mp i))

lemma common_color (h : G.IsSRGWith 99 14 1 2) (p : CubeLabel G f) (n : ∃ x y, f x ≠ f y)
    (b : β^3 = 1) (d : β ≠ f x) (e : f y = f x) :
    ((Diagonal.common G x y) ∩ colored f β).card =
      if x = y then 6 else if G.Adj x y then 0 else 1 := by
  classical
  split_ifs with i a
  · subst i
    rw [← six_neighbors h p n b d]
    congr 2
    ext u
    simp [Diagonal.mem_common]
  · rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro w m
    obtain ⟨m,c⟩ := mem_inter.mp m
    obtain ⟨g,k⟩ := Diagonal.mem_common.mp m
    rcases cube_triangle h p a g k with t|t
    · exact d ((mem_colored.mp c).symm.trans t.2)
    exact cube_distinct p t e.symm
  obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨i,a⟩)
  have s := p.square q
  rw [e] at s
  have nu : f u ≠ f x := by
    intro t
    have r : f v = f x := by
      rw [t] at s
      exact (mul_left_cancel₀ (p.ne_zero x) s).symm
    rcases alike_mate h p n q.2.2.1 t q.2.2.2.2.2.symm r with o|o
    · exact q.2.1 o.symm
    have k := (mate_adj h q.2.2.1).2
    rw [← o] at k
    exact q.rot.missing h k
  have key {u v : V} (s : f x * f x = f u * f v) (nu : f u ≠ f x) (c : f u = β) : f v ≠ β := by
    intro o
    rw [c,o] at s
    have k : (β - f x) * (β + f x) = 0 := by linear_combination -s
    rcases mul_eq_zero.mp k with k|k
    · exact d (sub_eq_zero.mp k)
    have r : β = -f x := eq_neg_of_add_eq_zero_left k
    rw [r,Odd.neg_pow (by decide),p.cube x] at b
    norm_num at b
  have third : f u = β ∨ f v = β := by
    rcases cube_values (p.cube x) b d (p.cube u) with t|t|t
    · exact (nu t).elim
    · exact .inl t
    right
    have w : (f x)^2 + f x * β + β^2 = 0 := by
      have k : (β - f x) * ((f x)^2 + f x * β + β^2) = 0 := by linear_combination b - p.cube x
      exact (mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr d)
    apply mul_left_cancel₀ (p.ne_zero u)
    rw [← s,t]
    linear_combination w
  rw [q.parents h]
  rcases third with t|t
  · have o := key s nu t
    rw [insert_inter_of_mem (mem_colored.mpr t),
      singleton_inter_of_notMem fun k => o (mem_colored.mp k)]
    rfl
  have o : f u ≠ β := fun k => key s nu k t
  rw [insert_inter_of_notMem fun k => o (mem_colored.mp k),
    singleton_inter_of_mem (mem_colored.mpr t)]
  rfl

end Conway99.Correspondence
