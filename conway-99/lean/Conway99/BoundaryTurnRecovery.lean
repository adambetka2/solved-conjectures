module

public import Conway99.BoundaryTurnValues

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

lemma boundaryTurn_middle_edge (h : G.IsSRGWith 99 14 1 2) (e : X ∈ M₀)
    (z : ∀ i ∈ H, b₀ i X = 0) (v : a ∈ W₀) (w : p ∈ O) : X a p = 0 := by
  by_cases r : G.Adj a p
  · rcases mem_union.mp v with m|m
    · exact ((outer_mem.mp w).2 a m r.symm).elim
    obtain ⟨_,i,u,s⟩ := fringe_mem.mp m
    rw [← boundaryTurn_value h e u w (mem_common.mpr ⟨s.symm,r.symm⟩),z i u]
    rfl
  exact e.1.1.1.2 a p r

theorem boundaryTurn_middle_faithful (h : G.IsSRGWith 99 14 1 2) (e : X ∈ M₀)
    (z : ∀ i ∈ H, b₀ i X = 0) : X = 0 := by
  ext a p
  by_cases v : a ∈ W₀
  · by_cases w : p ∈ O
    · exact boundaryTurn_middle_edge h e z v w
    exact e.2 a v p (boundaryTurn_inner.mpr w)
  by_cases w : p ∈ W₀
  · rw [e.1.1.1.1 a p]
    exact boundaryTurn_middle_edge h e z w (by_contra fun m => v (boundaryTurn_inner.mpr m))
  exact e.1.1.2 a p v w

lemma boundaryTurn_one_value (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (i : V) (B : Submodule 𝔽 (Matrix V V 𝔽)) :
    finrank 𝔽 (B.map (b₀ i)) ≤ 60 := by
  let E := B.map (b₀ i)
  have z : ∀ g ∈ E, ∀ q ∉ O, g q = 0 := by
    rintro g ⟨X,_,rfl⟩ q l
    exact boundaryTurn_value_zero i X l
  have y : ∀ p ∈ O, (∃ f ∈ E, f p ≠ 0) → 1 ≤ (boundaryTurnFiber (O) E p).card :=
    fun p u _ => card_pos.mpr ⟨p,(boundaryTurn_fiber_mem E).mpr ⟨u,fun _ _ => rfl⟩⟩
  have a := boundaryTurn_fiber_rank E z y
  rwa [outer_size h t,mul_one] at a

lemma boundaryTurn_values_eq (w : X ∈ LinearMap.ker (b₀ j + b₀ k)) : b₀ j X = b₀ k X := by
  funext p
  exact CharTwo.add_eq_zero.mp (congrFun (LinearMap.mem_ker.mp w) p)

lemma boundaryTurn_double_rank (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (m : i ∈ H) (n : j ∈ H) (o : k ∈ H) (d : i ≠ j) (y : i ≠ k) (v : j ≠ k)
    {B : Submodule 𝔽 (Matrix V V 𝔽)} (s : B ≤ M₀)
    (l : B ≤ LinearMap.ker (b₀ j + b₀ k)) : finrank 𝔽 (B.map (b₀ i + b₀ j)) ≤ 4 := by
  have z : B.map (b₀ i + b₀ j) ≤ B.map (b₀ i + b₀ k) := by
    rintro _ ⟨X,r,rfl⟩
    have e : b₀ j X = b₀ k X := boundaryTurn_values_eq (l r)
    exact ⟨X,r,by rw [LinearMap.add_apply,LinearMap.add_apply,e]⟩
  have a := boundaryTurn_values_coherent h t m o y s
  exact boundaryTurn_comparison_four h t m n o d y v (boundaryTurn_values_coherent h t m n d s)
    ⟨fun f e => a.1 f (z e),fun f e => a.2 f (z e)⟩

theorem boundaryTurn_middle_rank (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    finrank 𝔽 (M₀) ≤ 74 := by
  obtain ⟨i,j,k,d,y,v,s⟩ := card_eq_three.mp t.2
  have m : i ∈ H := by simp [s]
  have n : j ∈ H := by simp [s]
  have o : k ∈ H := by simp [s]
  let B := M₀ ⊓ LinearMap.ker (b₀ j + b₀ k)
  let F := B ⊓ LinearMap.ker (b₀ i + b₀ j)
  have z : F ⊓ LinearMap.ker (b₀ i) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro X ⟨⟨⟨a,b⟩,c⟩,u⟩
    have e := LinearMap.mem_ker.mp u
    have f := (boundaryTurn_values_eq c).symm.trans e
    have g := (boundaryTurn_values_eq b).symm.trans f
    apply boundaryTurn_middle_faithful h a
    intro x w
    rw [s,mem_insert,mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl
    · exact e
    · exact f
    · exact g
  have w := boundaryTurn_comparison_ten h t n o v
    (boundaryTurn_values_coherent h t n o v (le_refl (M₀)))
  have a := boundaryTurn_double_rank h t m n o d y v (B := B) inf_le_left inf_le_right
  have b := boundaryTurn_one_value h t i F
  have c := image_dimension (M₀) (b₀ j + b₀ k)
  have e := image_dimension B (b₀ i + b₀ j)
  have f := image_dimension F (b₀ i)
  rw [z,finrank_bot] at f
  have l₁ : finrank 𝔽 B = finrank 𝔽 ↥(M₀ ⊓ LinearMap.ker (b₀ j + b₀ k)) := rfl
  have l₂ : finrank 𝔽 F = finrank 𝔽 ↥(B ⊓ LinearMap.ker (b₀ i + b₀ j)) := rfl
  omega

end Conway99.Correspondence
