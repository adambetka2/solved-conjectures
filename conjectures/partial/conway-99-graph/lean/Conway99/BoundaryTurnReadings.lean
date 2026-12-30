module

public import Conway99.BoundaryTurnEmbedding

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

def boundaryTurnReading (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    (↥(boundaryTurnSquares G H) → 𝔽) →ₗ[𝔽] (↥(boundaryTurnFlags G H) → 𝔽) where
  toFun w e := ∑ d ∈ boundaryTurnPaths G H with d.1 = e.val,
    boundaryTurnWeight (boundaryTurnSquares G H) w (boundaryTurnFace G d)
  map_add' f g := by
    funext e
    simp only [map_add,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' c f := by
    funext e
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]

local notation "ρ₀" => boundaryTurnReading G H

theorem boundaryTurn_reading_sum (h : G.IsSRGWith 99 14 1 2) (w : ↥(Z₀) → 𝔽) :
    ∑ e, (ρ₀) w e = 0 := by
  let f := fun d => boundaryTurnWeight (Z₀) w (Q₀ d)
  let g := fun e => ∑ d ∈ P₀ with d.1 = e, f d
  have a : ∀ i ∈ P₀, i.1 ∈ E₀ := fun i m => (mem_filter.mp m).2.1
  change ∑ e : ↥(E₀), g e.val = 0
  rw [← sum_subtype (E₀) (fun _ => Iff.rfl) g]
  exact (sum_fiberwise_of_maps_to a f).trans (boundaryTurn_zero_charge (H := H) h (boundaryTurnWeight (Z₀) w))

theorem boundaryTurn_reading_rank (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    finrank 𝔽 (LinearMap.range (ρ₀)) ≤ 359 := by
  have n := boundaryTurn_flag_count h t
  obtain ⟨x,u⟩ := card_pos.mp (by omega : 0 < (E₀).card)
  have l : LinearMap.range (ρ₀) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e => ?_
    have m : (Pi.single (⟨x,u⟩ : ↥(E₀)) (1 : 𝔽)) ∈ LinearMap.range (ρ₀) := by
      rw [e]
      exact Submodule.mem_top
    obtain ⟨w,d⟩ := m
    have a := boundaryTurn_reading_sum h w
    rw [d] at a
    simp [Pi.single_apply] at a
  have d := Submodule.finrank_lt_finrank_of_lt l
  rw [finrank_top,finrank_fintype_fun_eq_card,Fintype.card_coe,n] at d
  omega

end Conway99.Correspondence
