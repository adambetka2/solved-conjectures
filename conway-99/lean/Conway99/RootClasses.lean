module

public import Conway99.BoundaryTurnBounds
public import Conway99.CommutingSquares

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "𝔽" => ZMod 2

def rootBall (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  insert x (G.neighborFinset x)

lemma rootBall_card (h : G.IsSRGWith 99 14 1 2) (x : V) : (rootBall G x).card = 15 := by
  rw [rootBall,card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,h.regular x]

lemma rootBall_proper (h : G.IsSRGWith 99 14 1 2) (x : V) : rootBall G x ≠ univ := by
  intro e
  have a := rootBall_card h x
  rw [e,card_univ,h.card] at a
  omega

lemma rootBall_internal (h : G.IsSRGWith 99 14 1 2) (x : V) :
    boundaryTurnInternal G (rootBall G x) = 21 := by
  have row (a : V) (m : a ∈ G.neighborFinset x) :
      (G.neighborFinset a ∩ G.neighborFinset x).card = 1 := by
    have e := h.of_adj x a (G.mem_neighborFinset x a |>.mp m)
    rw [← Set.toFinset_card] at e
    rw [← e]
    congr 1
    ext z
    simp [_root_.SimpleGraph.mem_commonNeighbors,and_comm]
  have n : boundaryTurnInternal G (G.neighborFinset x) = 7 := by
    rw [boundaryTurnInternal,sum_congr rfl row,sum_const,G.card_neighborFinset_eq_degree,
      h.regular x]
    rfl
  rw [rootBall,boundaryTurn_insert_internal (by simp),n,inter_self,
    G.card_neighborFinset_eq_degree,h.regular x]

lemma rootBall_local (h : G.IsSRGWith 99 14 1 2) (x : V) :
    1008 ≤ finrank 𝔽 (boundaryTurnLocal G (rootBall G x)) := by
  let R := boundaryTurnRestriction G ({x} : Finset V)
  have sub : evenSpace G ⊓ LinearMap.ker R ≤ boundaryTurnLocal G (rootBall G x) := by
    rintro X ⟨e,r⟩
    refine ⟨e,fun i j d => ?_⟩
    by_cases s : (i,j) ∈ separated G
    · have m : (i,j) ∈ boundaryTurnExteriorPairs G ({x} : Finset V) := by
        refine mem_filter.mpr ⟨s,fun y t => outer_mem.mpr ?_⟩
        have n : y ∉ rootBall G x := fun a => disjoint_left.mp d t a
        rw [rootBall,mem_insert,G.mem_neighborFinset,not_or] at n
        refine ⟨by simpa using n.1,fun z b => ?_⟩
        rw [mem_singleton] at b
        subst b
        exact fun a => n.2 a.symm
      let q : ↥(boundaryTurnExterior G ({x} : Finset V)) :=
        ⟨corners G (i,j),mem_image_of_mem _ m⟩
      have c := boundaryTurn_representative q
      have v := corners_value h e s (mem_filter.mp c.1).1 c.2.symm
      exact v.trans (congrFun (LinearMap.mem_ker.mp r) q)
    · by_cases t : i = j
      · subst t
        exact e.2.1 i
      exact e.2.2.1 i j (by_contra fun n => s (mem_filter.mpr
        ⟨mem_univ _,mem_across.mpr ⟨t,n⟩⟩))
  have a := image_dimension (evenSpace G) R
  have b := Submodule.finrank_le ((evenSpace G).map R)
  rw [finrank_fintype_fun_eq_card,Fintype.card_coe,commuting_squares h] at b
  rw [even_dimension_exact h] at a
  have c := Submodule.finrank_mono sub
  omega

theorem root_classes (h : G.IsSRGWith 99 14 1 2) (x : V) :
    2 * finrank ℚ (squareSpace G) + 2 * boundaryTurnLoss G ≤
      1134 + finrank 𝔽 (boundaryTurnClasses G (rootBall G x)) := by
  have a := boundaryTurn_class_count h (rootBall G x)
  have b := boundaryTurn_perimeter_count h (rootBall_proper h x)
  have c := image_dimension (boundaryTurnLocal G (rootBall G x)) (turning G)
  have d := rootBall_local h x
  have e : finrank 𝔽 ((boundaryTurnLocal G (rootBall G x)).map (turning G)) ≤
      boundaryTurnRank G := Submodule.finrank_mono (Submodule.map_mono fun _ p => p.1)
  have f := boundaryTurn_balance h
  rw [rootBall_card h x,rootBall_internal h x] at b
  omega

theorem root_ceiling (h : G.IsSRGWith 99 14 1 2) (x : V)
    (e : finrank 𝔽 (boundaryTurnClasses G (rootBall G x)) ≤ 98) :
    finrank ℚ (squareSpace G) ≤ 616 := by
  have a := root_classes h x
  omega

end Conway99.Correspondence
