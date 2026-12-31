module

public import Conway99.BoundaryTurnPatch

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

noncomputable def boundaryTurnValue (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (i : V) : Matrix V V 𝔽 →ₗ[𝔽] (V → 𝔽) where
  toFun X p := if r : p ∈ outerPoints G H ∧ (common G i p).Nonempty then
    X (Classical.choose r.2) p else 0
  map_add' X Y := by
    funext p
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' c X := by
    funext p
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp

local notation "b₀" => boundaryTurnValue G H

lemma boundaryTurn_value_zero (i : V) (X : Matrix V V 𝔽) (m : p ∉ O) :
    b₀ i X p = 0 := dite_eq_right fun r => m r.1

theorem boundaryTurn_value (h : G.IsSRGWith 99 14 1 2) (e : X ∈ M₀)
    (m : i ∈ H) (w : p ∈ O) (f : a ∈ C i p) : b₀ i X p = X a p := by
  have r : p ∈ O ∧ (C i p).Nonempty := ⟨w,a,f⟩
  let c := Classical.choose r.2
  have g : c ∈ C i p := Classical.choose_spec r.2
  have u : i ∈ W₀ := mem_union_left _ m
  have v : c ∈ W₀ := mem_union_right _ (boundaryTurn_wing_member m w g)
  have l : a ∈ W₀ := mem_union_right _ (boundaryTurn_wing_member m w f)
  refine (show b₀ i X p = X c p from dite_eq_left r).trans ?_
  by_cases d : c = a
  · rw [d]
  have z : circuit G c i a p :=
    ⟨d,fun s => (outer_mem.mp w).1 (s ▸ m),(mem_common.mp g).1.symm,
      (mem_common.mp f).1,(mem_common.mp f).2.symm,(mem_common.mp g).2⟩
  have y := boundaryTurn_patch_sum h e.1 z v l
  rw [e.2 c v i u,e.2 i u a l,zero_add,e.1.1.1.1 p a] at y
  exact CharTwo.add_eq_zero.mp y.symm

theorem boundaryTurn_values_coherent (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (m : i ∈ H) (n : j ∈ H) (d : i ≠ j) {B : Submodule 𝔽 (Matrix V V 𝔽)}
    (s : B ≤ M₀) : BoundaryTurnCoherent G H i j (B.map (b₀ i + b₀ j)) := by
  constructor
  · rintro _ ⟨X,_,rfl⟩ q l
    rw [LinearMap.add_apply,Pi.add_apply,boundaryTurn_value_zero i X l,
      boundaryTurn_value_zero j X l,add_zero]
  rintro _ ⟨X,u,rfl⟩ p w a f b g _ q l
  have e := s u
  by_cases r : p = q
  · rw [r]
  have v : a ∈ W₀ := mem_union_right _ (boundaryTurn_wing_member m w f)
  have y : b ∈ W₀ := mem_union_right _ (boundaryTurn_wing_member n w g)
  obtain ⟨x,z⟩ := mem_common.mp l
  have k : circuit G a p b q := ⟨boundaryTurn_wing_ne h t m n d w f g,r,
    (mem_common.mp f).2.symm,(mem_common.mp g).2,z,x.symm⟩
  have a₀ := boundaryTurn_patch_sum h e.1 k v y
  rw [e.1.1.1.1 p b,e.1.1.1.1 q b] at a₀
  rw [LinearMap.add_apply,Pi.add_apply,Pi.add_apply,boundaryTurn_value h e m w f,
    boundaryTurn_value h e n w g,a₀]
  by_cases hq : q ∈ O
  · rw [boundaryTurn_value h e m hq (mem_common.mpr ⟨(mem_common.mp f).1,x.symm⟩),
      boundaryTurn_value h e n hq (mem_common.mpr ⟨(mem_common.mp g).1,z.symm⟩)]
  have lq := boundaryTurn_inner.mpr hq
  rw [boundaryTurn_value_zero i X hq,boundaryTurn_value_zero j X hq,
    e.2 a v q lq,e.2 b y q lq]

end Conway99.Correspondence
