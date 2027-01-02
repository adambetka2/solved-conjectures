module

public import Conway99.BoundaryTurnPacking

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

noncomputable def boundaryTurnFiber (L : Finset V) (E : Submodule 𝔽 (V → 𝔽)) (p : V) :
    Finset V := by
  classical
  exact L.filter fun q => ∀ f ∈ E, f q = f p

lemma boundaryTurn_fiber_mem (E : Submodule 𝔽 (V → 𝔽)) :
    q ∈ boundaryTurnFiber L E p ↔ q ∈ L ∧ ∀ f ∈ E, f q = f p := by
  classical
  exact mem_filter

theorem boundaryTurn_fiber_rank (E : Submodule 𝔽 (V → 𝔽)) {d : ℕ}
    (z : ∀ f ∈ E, ∀ q ∉ L, f q = 0)
    (w : ∀ p ∈ L, (∃ f ∈ E, f p ≠ 0) → d ≤ (boundaryTurnFiber L E p).card) :
    finrank 𝔽 E * d ≤ L.card := by
  classical
  let F : V → (E → 𝔽) := fun x f => f.val x
  let B := (L.image F).erase 0
  have r : ∀ b : ↥B, ∃ p ∈ L, F p = b.val := fun b =>
    mem_image.mp (mem_erase.mp b.property).2
  choose g u v using r
  let R₁ : E →ₗ[𝔽] (↥B → 𝔽) :=
    { toFun := fun f b => f.val (g b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have y : Function.Injective R₁ := by
    intro f h e
    ext x
    by_cases m : x ∈ L
    · by_cases s : F x = 0
      · exact (congrFun s f).trans (congrFun s h).symm
      let b : ↥B := ⟨F x,mem_erase.mpr ⟨s,mem_image_of_mem _ m⟩⟩
      exact (congrFun (v b) f).symm.trans ((congrFun e b).trans (congrFun (v b) h))
    exact (z f.val f.property x m).trans (z h.val h.property x m).symm
  have a := LinearMap.finrank_le_finrank_of_injective y
  rw [finrank_fintype_fun_eq_card,Fintype.card_coe] at a
  have k (b : E → 𝔽) (m : b ∈ B) : d ≤ (L.filter fun p => F p = b).card := by
    obtain ⟨s,l⟩ := mem_erase.mp m
    obtain ⟨p,h,rfl⟩ := mem_image.mp l
    have q : ∃ f ∈ E, f p ≠ 0 := by
      by_contra! r
      exact s (by funext f; exact r _ f.property)
    refine (w p h q).trans (card_le_card ?_)
    intro x g
    obtain ⟨e,j⟩ := (boundaryTurn_fiber_mem E).mp g
    exact mem_filter.mpr ⟨e,by funext f; exact j _ f.property⟩
  have b := sum_le_sum k
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at b
  exact (Nat.mul_le_mul_right d a).trans (b.trans (card_filter_le _ _))

end Conway99.Correspondence
