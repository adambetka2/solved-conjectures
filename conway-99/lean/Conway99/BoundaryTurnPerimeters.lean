module

public import Conway99.BoundaryTurnCenter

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

lemma boundaryTurn_inner_size (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    (W₀).card = 39 := by
  have d : Disjoint H (U) := disjoint_left.mpr fun _ m v => (fringe_mem.mp v).1 m
  rw [boundaryTurnInner,card_union_of_disjoint d,t.2,fringe_size h t]

lemma boundaryTurn_patch_cuts (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    39 ≤ finrank 𝔽 ↥(P₁ ⊓ LinearMap.ker (Π₀)) := by
  have n : W₀ ≠ univ := by
    intro w
    have d := boundaryTurn_inner_size h t
    rw [w,card_univ,h.card] at d
    contradiction
  have z : boundaryTurnSides G (W₀) ⊓ LinearMap.ker (Π₀) ≤ P₁ ⊓ LinearMap.ker (Π₀) := by
    rintro X ⟨a,b⟩
    refine ⟨⟨a,?_⟩,b⟩
    change (Π₀) X ∈ LinearMap.range (ι₀)
    rw [LinearMap.mem_ker.mp b]
    exact zero_mem _
  have x := (boundaryTurn_cuts h n).trans (Submodule.finrank_mono z)
  rwa [boundaryTurn_inner_size h t] at x

theorem boundaryTurn_active_perimeters (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    finrank 𝔽 (B₀) ≤ 92 := by
  have a := boundaryTurn_patch_rank h t
  have b := boundaryTurn_patch_cuts h t
  have c := image_dimension (P₁) (Π₀)
  omega

lemma boundaryTurn_perimeter_embeds (h : G.IsSRGWith 99 14 1 2) :
    B₀ ≤ LinearMap.range ((ι₀).comp (K₀).subtype) := by
  rintro _ ⟨w,u,rfl⟩
  have a := (boundaryTurn_side_kernel h (W₀) (show (Π₀) w ∈
    (boundaryTurnSides G (W₀)).map (Π₀) from ⟨w,u.1,rfl⟩)).2
  obtain ⟨x,e⟩ := u.2
  have b : x ∈ K₀ := by
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.comp_apply,e]
    exact LinearMap.mem_ker.mp a
  exact ⟨⟨x,b⟩,e⟩

abbrev boundaryTurnQuotient (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :=
  ↥(boundaryTurnDependencies G H) ⧸
    ((boundaryTurnPatch G H).map (boundaryTurnPerimeters G)).comap
      ((boundaryTurnEmbedding G H).comp (boundaryTurnDependencies G H).subtype)

theorem boundaryTurn_quotient_size (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (boundaryTurnQuotient G H) + finrank 𝔽 (B₀) = finrank 𝔽 (K₀) := by
  let f := (ι₀).comp (K₀).subtype
  have l : Function.Injective f :=
    (boundaryTurn_embeds h).comp (Submodule.injective_subtype (K₀))
  have a := image_dimension ((B₀).comap f) f
  rw [LinearMap.ker_eq_bot.mpr l,inf_bot_eq,finrank_bot,add_zero,
    Submodule.map_comap_eq,inf_eq_right.mpr (boundaryTurn_perimeter_embeds h)] at a
  rw [a]
  exact Submodule.finrank_quotient_add_finrank ((B₀).comap f)

theorem boundaryTurn_quotient_bound (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    2 * m₀ + 2 * δ ≤ 800 + finrank 𝔽 (boundaryTurnQuotient G H) := by
  have a := boundaryTurn_quotient_size (H := H) h
  have b := boundaryTurn_active_perimeters h t
  have c := boundaryTurn_dependency_bound (H := H) h
  have e := boundaryTurn_graph_size h t
  omega

theorem boundaryTurn_quotient_targets (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    (finrank 𝔽 (boundaryTurnQuotient G H) ≤ 301 + 2 * δ → m₀ ≤ 550) ∧
    (finrank 𝔽 (boundaryTurnQuotient G H) ≤ 99 + 2 * δ → m₀ < 450) ∧
    (450 ≤ m₀ → 100 + 2 * δ ≤ finrank 𝔽 (boundaryTurnQuotient G H)) ∧
    (551 ≤ m₀ → 302 + 2 * δ ≤ finrank 𝔽 (boundaryTurnQuotient G H)) := by
  have a := boundaryTurn_quotient_bound h t
  omega

end Conway99.Correspondence
