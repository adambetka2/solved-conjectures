module

public import Conway99.BoundaryTurnRecovery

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

def BoundaryTurnMate (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (a b : V) : Prop :=
  a ∈ triangleFringe G H ∧ b ∈ triangleFringe G H ∧ G.Adj a b ∧
    ∃ i ∈ H, G.Adj i a ∧ G.Adj i b

lemma BoundaryTurnMate.symm (e : BoundaryTurnMate G H a b) : BoundaryTurnMate G H b a := by
  obtain ⟨r,s,f,i,u,v,w⟩ := e
  exact ⟨s,r,f.symm,i,u,w,v⟩

lemma BoundaryTurnMate.unique (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (l : BoundaryTurnMate G H a b) (w : BoundaryTurnMate G H a c) : b = c := by
  obtain ⟨r,_,f,i,u,v,s⟩ := l
  obtain ⟨_,_,g,j,z,e,k⟩ := w
  have y := boundaryTurn_center_unique h t u z r v e
  subst j
  have d : b ∈ C i a := mem_common.mpr ⟨s,f⟩
  rwa [triangle_common_set h v k g,mem_singleton] at d

lemma boundaryTurn_mate_exists (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (v : a ∈ U) : ∃ b, BoundaryTurnMate G H a b := by
  obtain ⟨_,i,m,d⟩ := fringe_mem.mp v
  obtain ⟨b,w⟩ := card_pos.mp (by rw [Diagonal.one h d]; decide : 0 < (C a i).card)
  obtain ⟨e,z⟩ := mem_common.mp w
  have n : b ∉ H :=
    fun r => z.ne (boundaryTurn_center_unique h t m r v d.symm e.symm)
  exact ⟨b,v,fringe_mem.mpr ⟨n,i,m,z.symm⟩,e,i,m,d.symm,z⟩

noncomputable def boundaryTurnMateMap (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) : Matrix V V 𝔽 →ₗ[𝔽] (V → 𝔽) := by
  classical
  exact
    { toFun := fun X a => if e : ∃ b, BoundaryTurnMate G H a b then X a e.choose else 0
      map_add' := by
        intro X Y
        funext a
        simp only [Pi.add_apply]
        split <;> simp
      map_smul' := by
        intro c X
        funext a
        simp only [Pi.smul_apply,RingHom.id_apply]
        split <;> simp }

lemma boundaryTurn_mate_entry (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (w : BoundaryTurnMate G H a b) (X : Matrix V V 𝔽) :
    boundaryTurnMateMap G H X a = X a b := by
  classical
  have e : ∃ b, BoundaryTurnMate G H a b := ⟨b,w⟩
  have d := BoundaryTurnMate.unique h t e.choose_spec w
  exact (show boundaryTurnMateMap G H X a = X a e.choose from dite_eq_left e).trans
    (congrArg (X a) d)

theorem boundaryTurn_mate_rank (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    {B : Submodule 𝔽 (Matrix V V 𝔽)} (s : B ≤ P₁) :
    finrank 𝔽 (B.map (boundaryTurnMateMap G H)) ≤ 18 := by
  classical
  let E := B.map (boundaryTurnMateMap G H)
  have z : ∀ f ∈ E, ∀ q ∉ U, f q = 0 := by
    rintro f ⟨X,_,rfl⟩ q l
    exact dite_eq_right fun e => l e.choose_spec.1
  have y : ∀ a ∈ U, (∃ f ∈ E, f a ≠ 0) → 2 ≤ (boundaryTurnFiber (U) E a).card := by
    intro a u _
    obtain ⟨b,w⟩ := boundaryTurn_mate_exists h t u
    have l : {a,b} ⊆ boundaryTurnFiber (U) E a := by
      intro c r
      rcases mem_insert.mp r with rfl|e
      · exact (boundaryTurn_fiber_mem E).mpr ⟨u,fun _ _ => rfl⟩
      rw [mem_singleton.mp e]
      refine (boundaryTurn_fiber_mem E).mpr ⟨w.2.1,?_⟩
      rintro _ ⟨X,v,rfl⟩
      rw [boundaryTurn_mate_entry h t w.symm,boundaryTurn_mate_entry h t w]
      exact (s v).1.1.1 b a
    have d := card_le_card l
    rwa [card_pair w.2.2.1.ne] at d
  have r := boundaryTurn_fiber_rank E z y
  rw [fringe_size h t] at r
  change finrank 𝔽 E ≤ 18
  omega

end Conway99.Correspondence
