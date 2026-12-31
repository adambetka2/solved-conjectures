module

public import Conway99.BoundaryTurnMates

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

def boundaryTurnCenter (H : Finset V) : Matrix V V 𝔽 →ₗ[𝔽] Matrix V V 𝔽 where
  toFun X := Matrix.of fun i j => if i ∈ H ∨ j ∈ H then X i j else 0
  map_add' X Y := by
    ext x y
    simp only [Matrix.of_apply,Matrix.add_apply]
    split <;> simp
  map_smul' c X := by
    ext x y
    simp only [Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

local notation "ε₀" => boundaryTurnCenter H

omit [Fintype V] in
lemma boundaryTurn_center_zero (e : X ∈ LinearMap.ker (ε₀)) (n : i ∈ H ∨ j ∈ H) :
    X i j = 0 := by
  have a := congrArg (fun M : Matrix V V 𝔽 => M i j) (LinearMap.mem_ker.mp e)
  exact (show (ε₀) X i j = X i j from ite_eq_left n).symm.trans a

theorem boundaryTurn_center_rank (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    finrank 𝔽 ((P₁).map (ε₀)) ≤ 39 := by
  have l : (P₁).map (ε₀) ≤ boundaryTurnSides G H := by
    rintro _ ⟨X,p,rfl⟩
    refine ⟨⟨fun i j => ?_,fun i j n => ?_⟩,fun i j u v => ?_⟩
    · simp only [boundaryTurnCenter,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
      simp only [or_comm,p.1.1.1 i j]
    · simp [boundaryTurnCenter,p.1.1.2 i j n]
    exact ite_eq_right (not_or.mpr ⟨u,v⟩)
  have f (i : V) (m : i ∈ H) : (N i ∩ H).card = 2 := by
    have e : N i ∩ H = H.erase i := by
      ext j
      simp only [mem_inter,mem_erase,_root_.SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨a,b⟩ => ⟨a.ne.symm,b⟩,fun ⟨n,b⟩ => ⟨t.1 m b n.symm,b⟩⟩
    rw [e,card_erase_of_mem m,t.2]
  have a := Submodule.finrank_mono l
  have b := boundaryTurn_side_count h H
  have d := boundaryTurn_internal_twice (G := G) H
  rw [sum_congr rfl f,sum_const,smul_eq_mul,t.2] at d
  rw [t.2] at b
  omega

lemma boundaryTurn_internal_zero (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H)
    (w : X ∈ P₁) (f : X ∈ LinearMap.ker (ε₀)) (g : X ∈ LinearMap.ker (μ₀)) :
    X ∈ M₀ := by
  refine ⟨w,?_⟩
  intro a r b s
  rcases mem_union.mp r with u|u
  · exact boundaryTurn_center_zero f (Or.inl u)
  rcases mem_union.mp s with v|v
  · exact boundaryTurn_center_zero f (Or.inr v)
  by_cases y : G.Adj a b
  · obtain ⟨n,i,m,d⟩ := fringe_mem.mp u
    obtain ⟨k,j,o,l⟩ := fringe_mem.mp v
    by_cases z : i = j
    · subst j
      have q : BoundaryTurnMate G H a b := ⟨u,v,y,i,m,d.symm,l.symm⟩
      rw [← boundaryTurn_mate_entry h t q X,LinearMap.mem_ker.mp g]
      rfl
    have q : circuit G a b j i := ⟨fun e => n (e.symm ▸ o),fun e => k (e.symm ▸ m),
      y,l,t.1 o m (Ne.symm z),d.symm⟩
    have e := boundaryTurn_patch_sum h w q r (mem_union_left _ o)
    rwa [boundaryTurn_center_zero f (Or.inr o : b ∈ H ∨ j ∈ H),
      boundaryTurn_center_zero f (Or.inr m : a ∈ H ∨ i ∈ H),
      boundaryTurn_center_zero f (Or.inr o : i ∈ H ∨ j ∈ H),add_zero,add_zero] at e
  exact w.1.1.2 a b y

theorem boundaryTurn_patch_rank (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 H) :
    finrank 𝔽 (P₁) ≤ 131 := by
  let B := P₁ ⊓ LinearMap.ker (ε₀)
  have l : B ⊓ LinearMap.ker (μ₀) ≤ M₀ :=
    fun _ e => boundaryTurn_internal_zero h t e.1.1 e.1.2 e.2
  have b := (Submodule.finrank_mono l).trans (boundaryTurn_middle_rank h t)
  have c := boundaryTurn_mate_rank h t (B := B) inf_le_left
  have d := boundaryTurn_center_rank h t
  have u := image_dimension (P₁) (ε₀)
  have v := image_dimension B (μ₀)
  have z : finrank 𝔽 B = finrank 𝔽 ↥(P₁ ⊓ LinearMap.ker (ε₀)) := rfl
  omega

end Conway99.Correspondence
