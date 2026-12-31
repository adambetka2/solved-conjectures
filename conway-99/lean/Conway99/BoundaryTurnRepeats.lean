module

public import Conway99.BoundaryTurnCrossings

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

local notation "r₁" => boundaryTurnCrossings G H
local notation "r₂" => boundaryTurnOrdered G H

def boundaryTurnRepeats (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (p : V) :=
  (outerPoints G H ∩ across G p).filter fun q => common G p q ⊆ fringeLabels G H p

local notation "D₀" => boundaryTurnRepeats G H

lemma boundaryTurn_cross_capacity (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (u : p ∈ O) (m : i ∈ H) (f : a ∈ C i p) :
    (F₀ p \ (C i p ∪ (F₀ p ∩ N a))).card + (F₀ p ∩ N a).card = 4 := by
  have y : p ∈ A₀ i := mem_across.mpr ⟨fun e => (outer_mem.mp u).1 (e ▸ m),
    fun e => (outer_mem.mp u).2 i m e.symm⟩
  have v : C i p ⊆ F₀ p := fun _ g => mem_inter.mpr ⟨boundaryTurn_wing_member m u g,
    (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_common.mp g).2⟩
  have s : C i p ∪ (F₀ p ∩ N a) ⊆ F₀ p := union_subset v inter_subset_left
  have l : Disjoint (C i p) (F₀ p ∩ N a) :=
    disjoint_left.mpr fun _ e d => Diagonal.independent h y f e
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_inter.mp d).2)
  have z := card_le_card s
  rw [card_union_of_disjoint l,fringe_label_size h t u,boundaryTurn_wing_size h m u] at z
  rw [card_sdiff_of_subset s,card_union_of_disjoint l,fringe_label_size h t u,
    boundaryTurn_wing_size h m u]
  omega

lemma boundaryTurn_repeat_witness (h : G.IsSRGWith 99 14 1 2)
    (u : p ∈ O) (m : i ∈ H) (f : a ∈ C i p) (e : q ∈ D₀ p ∩ N a) :
    ∃ b ∈ F₀ p \ (C i p ∪ (F₀ p ∩ N a)), q ∈ C a b := by
  obtain ⟨l,w⟩ := mem_inter.mp e
  obtain ⟨s,v⟩ := mem_filter.mp l
  obtain ⟨n,d⟩ := mem_inter.mp s
  have r := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp w
  have y : a ∈ C p q := mem_common.mpr ⟨(mem_common.mp f).2,r.symm⟩
  obtain ⟨b,k,z⟩ := exists_mem_ne (by rw [Diagonal.two h d]; decide : 1 < (C p q).card) a
  obtain ⟨x,g⟩ := mem_common.mp k
  have fa : q ∈ C a b := mem_common.mpr ⟨r,g.symm⟩
  have l₀ : b ∉ C i p := by
    intro b₁
    have l₁ : i ∈ C a b := mem_common.mpr ⟨(mem_common.mp f).1.symm,(mem_common.mp b₁).1.symm⟩
    have l₂ : p ∈ C a b := mem_common.mpr ⟨(mem_common.mp f).2.symm,x.symm⟩
    exact (mem_across.mp d).1 (boundaryTurn_common_unique h z.symm l₁ l₂ fa
      (fun a₁ => (outer_mem.mp u).1 (a₁.symm ▸ m)) (fun a₁ => (outer_mem.mp n).1 (a₁.symm ▸ m)))
  exact ⟨b,mem_sdiff.mpr ⟨v k,fun r => (mem_union.mp r).elim l₀
    (fun s => Diagonal.independent h d y k
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_inter.mp s).2))⟩,fa⟩

lemma boundaryTurn_repeats_at (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (u : p ∈ O) (f : a ∈ F₀ p) : (D₀ p ∩ N a).card + (F₀ p ∩ N a).card ≤ 4 := by
  let _ : Nonempty V := ⟨p⟩
  obtain ⟨v,y⟩ := mem_inter.mp f
  obtain ⟨_,i,m,g⟩ := fringe_mem.mp v
  have l : a ∈ C i p := mem_common.mpr ⟨g.symm,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mp y⟩
  let B := F₀ p \ (C i p ∪ (F₀ p ∩ N a))
  have w : ∀ q ∈ D₀ p ∩ N a, ∃ b ∈ B, q ∈ C a b :=
    fun _ e => boundaryTurn_repeat_witness h u m l e
  choose! j j₁ j₂ using w
  have inj : Set.InjOn j ↑(D₀ p ∩ N a : Finset V) := by
    intro q e r k z
    have b : j q ∈ F₀ p := (mem_sdiff.mp (j₁ q e)).1
    have na : j q ≠ a := fun x => (mem_sdiff.mp (j₁ q e)).2 (mem_union_left _ (x.symm ▸ l))
    have c : p ∈ C a (j q) := mem_common.mpr ⟨(mem_common.mp l).2.symm,
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp (mem_inter.mp b).2).symm⟩
    have f₁ (x : V) (z : x ∈ D₀ p ∩ N a) : x ≠ p :=
      (mem_across.mp (mem_inter.mp (mem_filter.mp (mem_inter.mp z).1).1).2).1.symm
    exact boundaryTurn_common_unique h na.symm c (j₂ q e) (z.symm ▸ j₂ r k) (f₁ q e) (f₁ r k)
  have a₁ := card_le_card_of_injOn j (show Set.MapsTo j ↑(D₀ p ∩ N a : Finset V) (B : Set V) from j₁) inj
  exact (Nat.add_le_add_right a₁ _).trans (boundaryTurn_cross_capacity h t u m l).le

end Conway99.Correspondence
