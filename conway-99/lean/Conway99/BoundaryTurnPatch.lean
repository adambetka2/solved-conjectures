module

public import Conway99.BoundaryTurnComparisons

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

def boundaryTurnInner (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :=
  H ∪ triangleFringe G H

local notation "W₀" => boundaryTurnInner G H
local notation "Π₀" => boundaryTurnPerimeters G

def boundaryTurnPatch (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :=
  boundaryTurnSides G (H ∪ triangleFringe G H) ⊓
    (LinearMap.range (boundaryTurnEmbedding G H)).comap (boundaryTurnPerimeters G)

local notation "P₁" => boundaryTurnPatch G H

lemma boundaryTurn_inner : a ∈ W₀ ↔ a ∉ O := by
  simp only [boundaryTurnInner,mem_union,fringe_mem,outer_mem]
  by_cases u : a ∈ H <;> simp [u]

lemma boundaryTurn_inactive (h : G.IsSRGWith 99 14 1 2)
    (q : circuit G x u y v) (m : x ∈ W₀) (n : y ∈ W₀) :
    corners G (x,y) ∉ Z₀ := by
  intro b
  obtain ⟨⟨⟨a,p⟩,s⟩,l,d⟩ := mem_image.mp b
  obtain ⟨j,r⟩ := boundaryTurn_fourth h l
  obtain ⟨⟨o,_,_⟩,⟨w,_⟩,_⟩ := boundaryTurn_path.mp l
  have f : (x,y) ∈ (separated G).filter (fun t => corners G t = corners G (a,s)) :=
    mem_filter.mpr ⟨boundaryTurn_far_pair h q,d.symm⟩
  rw [corner_pairs h r] at f
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at f
  have z := boundaryTurn_inner.mp m
  have k := boundaryTurn_inner.mp n
  rcases f with ⟨_,rfl⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨_,rfl⟩
  · exact k w
  · exact z w
  · exact z o
  · exact k o

theorem boundaryTurn_patch_sum (h : G.IsSRGWith 99 14 1 2) (e : X ∈ P₁)
    (q : circuit G x u y v) (m : x ∈ W₀) (n : y ∈ W₀) :
    X x u + X u y = X x v + X v y := by
  obtain ⟨w,d⟩ := e.2
  have z := congrArg (fun M : Matrix V V 𝔽 => M x y) d
  change (ι₀) w x y = boundaryTurnMask G (perimeter G X) x y at z
  rw [boundaryTurn_read_diagonal w (boundaryTurn_far_pair h q),
    boundaryTurnMask_apply q h,round_perimeter h e.1.1 q] at z
  have a : boundaryTurnWeight (Z₀) w (corners G (x,y)) = 0 :=
    dite_eq_right (boundaryTurn_inactive h q m n)
  rw [a] at z
  exact CharTwo.add_eq_zero.mp z.symm

def boundaryTurnMiddle (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    Submodule 𝔽 (Matrix V V 𝔽) where
  carrier := {X | X ∈ boundaryTurnPatch G H ∧
    ∀ x ∈ H ∪ triangleFringe G H, ∀ y ∈ H ∪ triangleFringe G H, X x y = 0}
  zero_mem' := ⟨zero_mem _,fun _ _ _ _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨a,c⟩ ⟨b,d⟩
    exact ⟨add_mem a b,fun i m j n => by rw [Matrix.add_apply,c i m j n,d i m j n,add_zero]⟩
  smul_mem' := by
    rintro r X ⟨a,b⟩
    exact ⟨Submodule.smul_mem _ r a,fun i m j n => by rw [Matrix.smul_apply,b i m j n,smul_zero]⟩

end Conway99.Correspondence
