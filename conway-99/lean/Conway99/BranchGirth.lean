module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem branch_girth_false [Nonempty α] (G : _root_.SimpleGraph α) [DecidableRel G.Adj]
    (d : ∀ i, G.degree i ≤ 3) (lo : 2 * Fintype.card α ≤ 5 + G.edgeFinset.card)
    (hmin : ∀ i, 2 ≤ G.degree i)
    (hpair : ∀ i j, G.Adj i j → G.degree i = 2 → G.degree j = 2 → False)
    (tri : ∀ i j k, G.Adj i j → G.Adj i k → G.Adj j k → False)
    (quad : ∀ i j k l, i ≠ j → G.Adj i k → G.Adj j k → G.Adj i l → G.Adj j l → k = l)
    (col : ∀ i j, G.Adj i j → ∃ f : α → Bool,
      ∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → G.Adj k l → f k ≠ f l) : False := by
  let N (x : α) := G.neighborFinset x
  have adj (x y : α) : y ∈ N x ↔ G.Adj x y := G.mem_neighborFinset x y
  have sz (x : α) : (N x).card = G.degree x := rfl
  let B (x : α) := insert x (N x) ∪ (N x).biUnion (fun y => (N y).erase x)
  have size (x : α) : (B x).card = 1 + ∑ y ∈ N x, G.degree y := by
    have pair : (↑(N x) : Set α).PairwiseDisjoint (fun y => (N y).erase x) := by
      intro i hi j hj ne
      apply disjoint_left.mpr
      intro k ki kj
      obtain ⟨kx,ik⟩ := mem_erase.mp ki
      exact kx (quad i j k x ne ((adj _ _).mp ik) ((adj _ _).mp (mem_erase.mp kj).2)
        ((adj _ _).mp hi).symm ((adj _ _).mp hj).symm)
    have sep : Disjoint (insert x (N x)) ((N x).biUnion (fun y => (N y).erase x)) := by
      refine disjoint_left.mpr fun k a b => ?_
      obtain ⟨y,yx,ky⟩ := mem_biUnion.mp b
      obtain ⟨ne,yk⟩ := mem_erase.mp ky
      exact tri x y k ((adj _ _).mp yx) ((adj _ _).mp ((mem_insert.mp a).resolve_left ne))
        ((adj _ _).mp yk)
    have sums : (∑ y ∈ N x, (((N y).erase x).card + 1)) = ∑ y ∈ N x, G.degree y := by
      apply sum_congr rfl
      intro y hy
      rw [card_erase_add_one ((adj y x).mpr ((adj x y).mp hy).symm),sz]
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at sums
    unfold B
    rw [card_union_of_disjoint sep,card_biUnion pair,card_insert_of_notMem
      (show x ∉ N x from fun m => ((adj _ _).mp m).ne rfl)]
    omega
  have far (x : α) (hx : G.degree x = 3) (y : α) (ny : ¬ G.Adj x y) :
      G.degree y = 3 := by
    by_contra no
    have strict := sum_lt_sum (s := (N x)ᶜ) (f := fun i => G.degree i) (g := fun _ => (3 : ℕ))
      (fun i _ => d i) ⟨y,mem_compl.mpr (mt (adj _ _).mp ny),lt_of_le_of_ne (d y) no⟩
    rw [sum_const,smul_eq_mul,card_compl,sz,hx] at strict
    have total := sum_add_sum_compl (N x) (fun i => G.degree i)
    rw [G.sum_degrees_eq_twice_card_edges] at total
    have := card_le_univ (B x)
    rw [size] at this
    omega
  have three (y : α) : G.degree y = 3 := by
    by_contra no
    have y2 : G.degree y = 2 := by have := hmin y; have := d y; omega
    obtain ⟨x,hx,z,hz,xz⟩ := one_lt_card.mp (show 1 < (N y).card by rw [sz,y2]; decide)
    have yx := (adj _ _).mp hx
    have yz := (adj _ _).mp hz
    have z3 : G.degree z = 3 := by
      have nz : G.degree z ≠ 2 := hpair y z yz y2
      have low := hmin z
      have high := d z
      omega
    obtain ⟨a,ma,ay⟩ := exists_mem_ne (show 1 < (N x).card by rw [sz]; exact hmin x) y
    have xa := (adj _ _).mp ma
    have a3 := far z z3 a (fun za => ay (quad x z a y xz xa za yx.symm yz.symm))
    exact no (far a a3 y fun e => tri y x a yx e.symm xa)
  have total := G.sum_degrees_eq_twice_card_edges
  simp_rw [three] at total
  rw [sum_const,card_univ,smul_eq_mul] at total
  have ten (x : α) : (B x).card = 10 := by
    rw [size]
    simp_rw [three]
    rw [sum_const,smul_eq_mul,sz,three]
  obtain ⟨i⟩ := ‹Nonempty α›
  have order : Fintype.card α = 10 := by have := card_le_univ (B i); rw [ten] at this; omega
  have common (x y : α) (xy : x ≠ y) (n : ¬ G.Adj x y) : ∃ k, G.Adj x k ∧ G.Adj y k := by
    have m : y ∈ B x := by rw [eq_univ_of_card _ ((ten x).trans order.symm)]; exact mem_univ _
    have a : y ∉ insert x (N x) := fun h =>
      (mem_insert.mp h).elim xy.symm (fun b => n ((adj _ _).mp b))
    obtain ⟨k,p,q⟩ := mem_biUnion.mp ((mem_union.mp m).resolve_left a)
    exact ⟨k,(adj _ _).mp p,((adj _ _).mp (mem_erase.mp q).2).symm⟩
  have union_size (x y : α) : (N x ∪ N y).card ≤ 6 := by
    have := card_union_le (N x) (N y)
    rwa [sz,sz,three,three] at this
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < (N i).card by rw [sz,three]; decide)
  have ij := (adj _ _).mp mj
  obtain ⟨f,valid⟩ := col i j ij
  obtain ⟨x,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (N i ∪ N j).card < (univ : Finset α).card by
      rw [card_univ,order]; exact lt_of_le_of_lt (union_size i j) (by decide))
  have small (k : α) (ne : x ≠ k) : (N x ∩ N k).card ≤ 1 := by
    refine card_le_one.mpr fun p hp q hq => ?_
    obtain ⟨xp,kp⟩ := mem_inter.mp hp
    obtain ⟨xq,kq⟩ := mem_inter.mp hq
    exact quad x k p q ne ((adj _ _).mp xp) ((adj _ _).mp kp) ((adj _ _).mp xq) ((adj _ _).mp kq)
  have outside (z : α) (h : z ∉ N i ∪ N j) :
      z ≠ i ∧ z ≠ j ∧ ¬ G.Adj z i ∧ ¬ G.Adj z j := by
    exact ⟨fun e => h (e.symm ▸ mem_union_right _ ((adj _ _).mpr ij.symm)),
      fun e => h (e.symm ▸ mem_union_left _ mj),
      fun e => h (mem_union_left _ ((adj _ _).mpr e.symm)),
      fun e => h (mem_union_right _ ((adj _ _).mpr e.symm))⟩
  obtain ⟨xi,xj,_,_⟩ := outside x out
  have few := card_union_le (N x ∩ N i) (N x ∩ N j)
  obtain ⟨y,my,out'⟩ := exists_mem_notMem_of_card_lt_card
    (show ((N x ∩ N i) ∪ (N x ∩ N j)).card < (N x).card by
      rw [sz,three]; have := small i xi; have := small j xj; omega)
  have oy : y ∉ N i ∪ N j := by
    intro m
    exact out' ((mem_union.mp m).elim (fun b => mem_union_left _ (mem_inter.mpr ⟨my,b⟩))
      (fun b => mem_union_right _ (mem_inter.mpr ⟨my,b⟩)))
  obtain ⟨yi,yj,_,_⟩ := outside y oy
  have colors := valid x y xi xj yi yj ((adj _ _).mp my)
  have cover : (univ : Finset α) ⊆ {i,j} ∪ (N x ∪ N y) := by
    intro k _
    by_cases h : k ∈ ({i,j} : Finset α)
    · exact mem_union_left _ h
    simp only [mem_insert,mem_singleton,not_or] at h
    have other (z : α) (oz : z ∉ N i ∪ N j) (c : f z ≠ f k) : k ∈ N z := by
      obtain ⟨zi,zj,ni,nj⟩ := outside z oz
      apply (adj _ _).mpr
      by_contra n
      obtain ⟨p,zp,kp⟩ := common z k (fun e => c (congrArg f e)) n
      have pi : p ≠ i := fun e => ni (e ▸ zp)
      have pj : p ≠ j := fun e => nj (e ▸ zp)
      exact c ((Bool.eq_not_of_ne (valid z p zi zj pi pj zp)).trans
        (Bool.eq_not_of_ne (valid k p h.1 h.2 pi pj kp)).symm)
    refine mem_union_right _ (mem_union.mpr ?_)
    by_cases c : f x = f k
    · exact Or.inr (other y oy (fun e => colors (c.trans e.symm)))
    exact Or.inl (other x out c)
  have cap := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ,order,card_pair ij.ne] at cap
  have := union_size x y
  omega

end Conway99.Correspondence
