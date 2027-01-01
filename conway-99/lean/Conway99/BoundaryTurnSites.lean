module

public import Conway99.BoundaryTurnVertices

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V}

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix (ZMod 2)
local notation "D" => bracket G
local notation "S" => evenSpace G
local notation "T" => turning G
local notation "I₂" => (evenSpace G ⊓ LinearMap.ker (bracket G - LinearMap.id))
local notation "C₂" => (evenSpace G ⊓ LinearMap.ker (bracket G))
local notation "R" => (balancedPairs G ⊓ LinearMap.ker (bracket G))

variable {X Y : Matrix V V 𝔽} {f g : V → 𝔽}

variable {H K : Finset V}

local notation "N" => G.neighborFinset
local notation "F" => Diagonal.across G

def boundaryTurnInternal (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) : ℕ :=
  (∑ i ∈ H, (G.neighborFinset i ∩ H).card) / 2

lemma boundaryTurn_touch (H : Finset V) (x : V) :
    (N x ∩ H).card = ∑ i ∈ H, if G.Adj x i then 1 else 0 := by
  rw [← card_filter]
  congr 1
  ext i
  simp [and_comm]

lemma boundaryTurn_insert_sum (m : x ∉ H) :
    ∑ i ∈ insert x H, (N i ∩ insert x H).card =
      (∑ i ∈ H, (N i ∩ H).card) + 2 * (N x ∩ H).card := by
  have grow (i : V) :
      (N i ∩ insert x H).card = (N i ∩ H).card + if G.Adj x i then 1 else 0 := by
    rw [boundaryTurn_touch,boundaryTurn_touch,sum_insert m,add_comm]
    simp only [G.adj_comm i x]
  rw [sum_insert m,grow x]
  simp only [grow,sum_add_distrib,← boundaryTurn_touch,G.loopless.irrefl,ite_false]
  omega

lemma boundaryTurn_internal_twice (H : Finset V) :
    2 * boundaryTurnInternal G H = ∑ i ∈ H, (N i ∩ H).card := by
  unfold boundaryTurnInternal
  induction H using Finset.induction_on with
  | empty => simp
  | @insert x H m ih =>
    rw [boundaryTurn_insert_sum m]
    omega

lemma boundaryTurn_insert_internal (m : x ∉ H) :
    boundaryTurnInternal G (insert x H) = boundaryTurnInternal G H + (N x ∩ H).card := by
  have a := boundaryTurn_internal_twice (G := G) (insert x H)
  have b := boundaryTurn_internal_twice (G := G) H
  rw [boundaryTurn_insert_sum m] at a
  omega

def boundaryTurnFresh (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (x : V) : Finset V :=
  (Diagonal.across G x).filter (fun y => Disjoint (corners G (x,y)) H)

lemma boundaryTurn_used (h : G.IsSRGWith 99 14 1 2) (n : x ≠ i) :
    ((F x).filter fun y => i ∈ corners G (x,y)).card ≤ 1 + 11 * (if G.Adj x i then 1 else 0) := by
  by_cases a : G.Adj x i
  · obtain ⟨z,e,d⟩ := Diagonal.triangle h a
    have s : ((F x).filter fun y => i ∈ corners G (x,y)) ⊆ ((N i).erase x).erase z := by
      intro y m
      obtain ⟨p,q⟩ := mem_filter.mp m
      obtain ⟨u,v⟩ := Diagonal.mem_across.mp p
      simp only [corners,mem_union,mem_insert,mem_singleton,Diagonal.mem_common] at q
      rcases q with (r|r)|r
      · exact (n r.symm).elim
      · exact (v (r ▸ a)).elim
      exact mem_erase.mpr ⟨fun l => v (l.symm ▸ e),
        mem_erase.mpr ⟨u.symm,by simpa using r.2.symm⟩⟩
    have j : x ∈ N i := by simpa using a.symm
    have k : z ∈ (N i).erase x := mem_erase.mpr ⟨e.ne.symm,by simpa using d⟩
    have l := card_le_card s
    rw [card_erase_of_mem k,card_erase_of_mem j,_root_.SimpleGraph.card_neighborFinset_eq_degree,
      h.regular.degree_eq] at l
    rw [ite_eq_left a]
    exact l
  have s : ((F x).filter fun y => i ∈ corners G (x,y)) ⊆ {i} := by
    intro y m
    have q := (mem_filter.mp m).2
    simp only [corners,mem_union,mem_insert,mem_singleton,Diagonal.mem_common,a,false_and,
      or_false] at q
    exact mem_singleton.mpr (q.resolve_left n.symm).symm
  simpa [a] using card_le_card s

lemma boundaryTurn_fresh_count (h : G.IsSRGWith 99 14 1 2) (m : x ∉ H) :
    84 ≤ (boundaryTurnFresh G H x).card + H.card + 11 * (N x ∩ H).card := by
  let L := fun i => (F x).filter fun y => i ∈ corners G (x,y)
  have s : F x ⊆ boundaryTurnFresh G H x ∪ H.biUnion L := by
    intro y p
    by_cases q : Disjoint (corners G (x,y)) H
    · exact mem_union_left _ (mem_filter.mpr ⟨p,q⟩)
    obtain ⟨i,a,b⟩ := not_disjoint_iff.mp q
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,b,mem_filter.mpr ⟨p,a⟩⟩)
  have t := (card_le_card s).trans (card_union_le _ _)
  have e : (H.biUnion L).card ≤ ∑ i ∈ H, (1 + 11 * (if G.Adj x i then 1 else 0)) :=
    (card_biUnion_le).trans (sum_le_sum fun i a => boundaryTurn_used h (fun u => m (u.symm ▸ a)))
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,← boundaryTurn_touch] at e
  rw [Diagonal.count_across h] at t
  omega

end Conway99.Correspondence
