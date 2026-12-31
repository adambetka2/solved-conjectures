module

public import Conway99.TriangleParity
public import Conway99.LooseCells

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

variable {c : V → ZMod 2}

namespace Root

variable {full : Bool} (r : Root G x full)

def pairs : Finset (Node × Node) := univ.filter fun p => p.1 < p.2

lemma ordered {p : Node × Node} : p ∈ pairs ↔ p.1 < p.2 := by simp [pairs]

lemma sum_tiles {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ y ∈ across G x, f y = ∑ p ∈ pairs, ∑ y ∈ r.cell p.1 p.2, f y := by
  let T (p : Node × Node) := r.cell p.1 p.2
  have b : across G x = pairs.biUnion T := by
    ext y
    rw [mem_biUnion]
    constructor
    · intro m
      obtain ⟨i,j,s,t,h,rfl⟩ := r.represent m
      rcases lt_or_gt_of_ne h with h | h
      · exact ⟨(i,j),ordered.mpr h,r.belongs i j s t⟩
      · refine ⟨(j,i),ordered.mpr h,?_⟩
        rw [r.point_swap]
        exact r.belongs _ _ _ _
    · rintro ⟨p,h,m⟩
      exact r.cell_across (ordered.mp h).ne m
  rw [b,sum_biUnion]
  intro p hp q hq n
  apply disjoint_left.mpr
  intro y u v
  have ip := ordered.mp hp
  have iq := ordered.mp hq
  rcases r.cell_eq_or ip.ne iq.ne u v with a | ⟨e,f⟩
  · exact n (Prod.ext a.1 a.2)
  · rw [e,f] at ip
    exact (not_lt_of_ge iq.le) ip

noncomputable def mismatch (c : V → ZMod 2) (p : Node × Node) :=
  c x + ∑ y ∈ r.cell p.1 p.2, c y

lemma mismatch_total (h : TriangleParity G c) :
    ∑ p ∈ pairs, r.mismatch c p = c x := by
  have e : (pairs.card : ZMod 2) = 1 := by decide
  simp only [mismatch,sum_add_distrib,← r.sum_tiles,h.remote_zero r.h,sum_const,nsmul_eq_mul,e,
    one_mul,add_zero]

lemma mismatch_symm (c : V → ZMod 2) (i j : Node) :
    r.mismatch c (i,j) = r.mismatch c (j,i) := by
  simp only [mismatch,r.swap_cell i j]

lemma parity_axis (h : TriangleParity G c) (i : Node) (s : Bool) :
    ∑ y ∈ across G x, (if G.Adj y (r.pt i s) then c y else 0) = 0 := by
  let a := r.pt i s
  let b := r.pt i (!s)
  have f : ∀ y, (if G.Adj y a then c y else 0) =
      (if y = x then c x else 0) + (if y = b then c b else 0) +
      (if y ∈ across G x then if G.Adj y a then c y else 0 else 0) := by
    intro y
    have xa : G.Adj x a := r.touch _ _
    have xb : G.Adj x b := r.touch _ _
    have ab : G.Adj a b := r.flip _ _
    by_cases v : y = x
    · subst y
      simp [xa,xb.ne]
    by_cases k : y = b
    · subst y
      simp [v,ab.symm,xb]
    by_cases d : G.Adj x y
    · have l : ¬ G.Adj y a := fun e => k (unique r.h xa d e.symm xb ab)
      simp [k,v,l]
    simp [k,v,Ne.symm v,d]
  have z := sum_congr (s₁ := univ) rfl (fun y _ => f y)
  have g : univ.filter (fun y => G.Adj y a) = G.neighborFinset a := by
    ext
    simp [G.adj_comm]
  have e : c x + c b = c a := h (r.touch i s).symm (r.flip _ _) (r.touch _ _)
  simp only [sum_add_distrib,← sum_filter,g,h.star r.h,filter_mem_eq_inter,univ_inter] at z
  simpa [filter_eq',e,a,b,add_eq_left,sum_filter] using z.symm

def incident (i : Node) := pairs.filter fun p => i = p.1 ∨ i = p.2

lemma six_incident (i : Node) : (incident i).card = 6 := by revert i; decide

lemma mismatch_star (h : TriangleParity G c) (k : Node) :
    ∑ p ∈ incident k, r.mismatch c p = 0 := by
  let w (s : Bool) (y : V) := if G.Adj y (r.pt k s) then c y else 0
  have E : (∑ p ∈ incident k, ∑ y ∈ r.cell p.1 p.2, c y) =
      ∑ y ∈ across G x, (w true y + w false y) := by
    rw [incident,sum_filter,r.sum_tiles]
    refine sum_congr rfl fun p hp => ?_
    have d := (ordered.mp hp).ne
    rw [← sum_const_zero (s := r.cell p.1 p.2), ← sum_ite_irrel]
    refine sum_congr rfl fun y m => ?_
    obtain ⟨s,t,rfl⟩ := r.mem_cell.mp m
    simp only [w,r.point_adj d]
    by_cases a : k = p.1
    · subst k
      cases s <;> simp [d]
    by_cases b : k = p.2
    · subst k
      cases t <;> simp [a]
    simp [a,b]
  have F : (6 : ZMod 2) = 0 := by decide
  simp only [mismatch,sum_add_distrib,E,sum_const,six_incident,nsmul_eq_mul,Nat.cast_ofNat,F,
    zero_mul]
  simp only [w,r.parity_axis h,add_zero]

noncomputable def faults (c : V → ZMod 2) := pairs.filter fun p => r.mismatch c p ≠ 0

lemma another {p : Node × Node} (h : TriangleParity G c)
    (m : p ∈ r.faults c) (t : i = p.1 ∨ i = p.2) :
    ∃ q ∈ r.faults c, q ≠ p ∧ (i = q.1 ∨ i = q.2) := by
  have y := mem_filter.mp m
  by_contra! f
  apply y.2
  calc
    _ = ∑ q ∈ incident i, r.mismatch c q := by
      symm
      refine sum_eq_single_of_mem p (mem_filter.mpr ⟨y.1,t⟩) ?_
      intro q u n
      by_contra s
      exact (not_or.mpr (f q (mem_filter.mpr ⟨(mem_filter.mp u).1,s⟩) n)) (mem_filter.mp u).2
    _ = 0 := r.mismatch_star h _

lemma three_faults (h : TriangleParity G c) (t : c x ≠ 0) : 3 ≤ (r.faults c).card := by
  have b : ∃ p ∈ pairs, r.mismatch c p ≠ 0 := by
    by_contra! f
    exact t ((r.mismatch_total h).symm.trans (sum_eq_zero f))
  obtain ⟨p,hp,u⟩ := b
  have a : p ∈ r.faults c := mem_filter.mpr ⟨hp,u⟩
  obtain ⟨q,b,n,m⟩ := r.another h a (Or.inl (rfl : p.1 = p.1))
  obtain ⟨s,e,f,g⟩ := r.another h a (Or.inr (rfl : p.2 = p.2))
  have z : q ≠ s := by
    rintro rfl
    have d := ordered.mp hp
    have w := ordered.mp (mem_filter.mp b).1
    apply n
    apply Prod.ext <;> grind
  have l : ({p,q,s} : Finset (Node × Node)) ⊆ r.faults c :=
    insert_subset a (insert_subset b (singleton_subset_iff.mpr e))
  have d := card_le_card l
  simpa [n.symm,f.symm,z] using d

end Root

end Conway99.Cells
