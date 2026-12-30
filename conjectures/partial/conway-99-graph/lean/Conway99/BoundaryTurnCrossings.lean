module

public import Conway99.BoundaryTurnChildren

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

variable {H : Finset V} {p q r : V}

local notation "O" => outerPoints G H
local notation "U" => triangleFringe G H
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "δ" => boundaryTurnLoss G
local notation "r₀" => boundaryTurnRank G

local notation "E₀" => boundaryTurnFlags G H
local notation "P₀" => boundaryTurnPaths G H
local notation "Z₀" => boundaryTurnSquares G H
local notation "Q₀" => boundaryTurnFace G

local notation "ι₀" => boundaryTurnEmbedding G H
local notation "ρ₀" => boundaryTurnReading G H

open Diagonal
local notation "N" => G.neighborFinset
local notation "C" => common G

variable {L J : Finset V} {c d e : V}

local notation "W₀" => boundaryTurnInner G H
local notation "Π₀" => boundaryTurnPerimeters G

local notation "P₁" => boundaryTurnPatch G H
local notation "M₀" => boundaryTurnMiddle G H
local notation "b₀" => boundaryTurnValue G H
local notation "μ₀" => boundaryTurnMateMap G H
local notation "K₀" => boundaryTurnDependencies G H
local notation "B₀" => Submodule.map (boundaryTurnPerimeters G) (boundaryTurnPatch G H)

local notation "F₀" => fringeLabels G H
local notation "L₀" => outerLabels G H
local notation "A₀" => across G

def boundaryTurnCrossings (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (p : V) :=
  ∑ a ∈ fringeLabels G H p, (fringeLabels G H p ∩ G.neighborFinset a).card

def boundaryTurnOrdered (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :=
  ∑ p ∈ outerPoints G H, boundaryTurnCrossings G H p

lemma boundaryTurn_crossing_pair (h : G.IsSRGWith 99 14 1 2)
    (u : p ∈ O) (f : a ∈ F₀ p) :
    (L₀ p ∩ N a).card + (F₀ p ∩ N a).card = 1 := by
  have y := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_inter.mp f).2
  have r : L₀ p ∩ N a ∪ F₀ p ∩ N a = C p a := by
    rw [← union_inter_distrib_right,label_split u]
    rfl
  have z : Disjoint (L₀ p ∩ N a) (F₀ p ∩ N a) :=
    label_disjoint.mono inter_subset_left inter_subset_left
  rw [← card_union_of_disjoint z,r,Diagonal.one h y]

lemma boundaryTurn_outer_children (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (u : p ∈ O) (f : a ∈ F₀ p) :
    8 + (F₀ p ∩ N a).card ≤ ((O ∩ A₀ p) ∩ N a).card := by
  have r : L₀ a ⊆ insert p (((O ∩ A₀ p) ∩ N a) ∪ (L₀ p ∩ N a)) := by
    intro q m
    obtain ⟨z,l⟩ := mem_inter.mp m
    rw [mem_insert,mem_union]
    by_cases v : q = p
    · exact Or.inl v
    by_cases w : G.Adj p q
    · exact Or.inr (Or.inr (mem_inter.mpr ⟨mem_inter.mpr
        ⟨z,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr w⟩,l⟩))
    exact Or.inr (Or.inl (mem_inter.mpr ⟨mem_inter.mpr
      ⟨z,mem_across.mpr ⟨Ne.symm v,w⟩⟩,l⟩))
  have b := (boundaryTurn_children h t (mem_inter.mp f).1).trans
    ((card_le_card r).trans (card_insert_le _ _))
  have c := card_union_le ((O ∩ A₀ p) ∩ N a) (L₀ p ∩ N a)
  have e := boundaryTurn_crossing_pair h u f
  omega

lemma boundaryTurn_fan_crossing (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (u : p ∈ O) (f : a ∈ F₀ p) :
    7 + (F₀ p ∩ N a).card ≤ ((P₀).filter (fun z => z.1 = (a,p))).card := by
  have b := boundaryTurn_crossing_pair h u f
  have c := card_sdiff_add_card_inter (L₀ p) (N a)
  rw [outer_label_size h t u] at c
  have s : 7 + (F₀ p ∩ N a).card ≤ (L₀ p \ N a).card := by omega
  refine s.trans (card_le_card_of_injOn (fun q => ((a,p),q)) ?_
    (fun _ _ _ _ y => (Prod.mk.inj y).2))
  intro q v
  obtain ⟨z,l⟩ := mem_sdiff.mp v
  have w : (a,p) ∈ E₀ := mem_filter.mpr ⟨mem_univ _,u,f⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,w,z,
    fun r => l ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr r)⟩,rfl⟩

theorem boundaryTurn_active_crossing (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    2520 + boundaryTurnOrdered G H ≤ 2 * (Z₀).card := by
  let f (z : V × V) := ((P₀).filter (fun w => w.1 = z)).card
  have maps : Set.MapsTo Prod.fst (P₀ : Set ((V × V) × V)) (E₀ : Set (V × V)) :=
    fun _ m => (mem_filter.mp m).2.1
  have u : ∀ i ∈ E₀, i.2 ∈ O := fun _ m => (mem_filter.mp m).2.1
  have e : 2520 = ∑ _ ∈ O, 42 := by rw [sum_const,smul_eq_mul,outer_size h t]
  have z : 2 * (Z₀).card = ∑ a ∈ E₀, f a := by
    rw [← boundaryTurn_paths_twice h,card_eq_sum_card_fiberwise maps]
  rw [e,z,boundaryTurnOrdered,← sum_add_distrib,← sum_fiberwise_of_maps_to u f]
  refine sum_le_sum fun p m => ?_
  have l : (E₀).filter (fun z => z.2 = p) = (F₀ p).image (fun a => (a,p)) := by
    ext ⟨a,b⟩
    by_cases n : b = p
    · subst b
      simp [boundaryTurnFlags,m]
    simp [boundaryTurnFlags,n,Ne.symm n]
  have v : 42 = ∑ _ ∈ F₀ p, 7 := by rw [sum_const,smul_eq_mul,fringe_label_size h t m]
  have s : Function.Injective (fun a : V => (a,p)) := fun _ _ d => (Prod.mk.inj d).1
  rw [v,boundaryTurnCrossings,← sum_add_distrib,l,sum_image s.injOn]
  exact sum_le_sum fun _ r => boundaryTurn_fan_crossing h t m r

end Conway99.Correspondence
