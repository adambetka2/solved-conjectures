module

public import Conway99.PairClasses
public import Conway99.PrimitiveRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y : V} {U : Type*} [AddCommGroup U] [Module ℚ U]

open Module

def hiddenClasses (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Matrix V V ℚ →ₗ[ℚ] U) :=
  (squareSpace G ⊓ LinearMap.ker ρ).map (rotations G).mkQ

def readColumns (S : Finset V) : Matrix V V ℚ →ₗ[ℚ] (V → ↥S → ℚ) where
  toFun Y i a := Y i a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem observation_identity (h : G.IsSRGWith 99 14 1 2) (ρ : Matrix V V ℚ →ₗ[ℚ] U) :
    finrank ℚ (hiddenClasses G ρ) + 231 + finrank ℚ ((squareSpace G).map ρ) =
    finrank ℚ (squareSpace G) + finrank ℚ ((rotations G).map ρ) := by
  have a := restrict_rank (squareSpace G) ρ
  have b := restrict_rank (rotations G) ρ
  have d := restrict_rank (squareSpace G ⊓ LinearMap.ker ρ) (rotations G).mkQ
  rw [Submodule.ker_mkQ,show squareSpace G ⊓ LinearMap.ker ρ ⊓ rotations G =
      rotations G ⊓ LinearMap.ker ρ from by
    rw [inf_right_comm,inf_eq_right.mpr (rotations_le h)]] at d
  have l : finrank ℚ (rotations G) = 231 := turns_boundary h
  unfold hiddenClasses
  omega

theorem observation_budget (h : G.IsSRGWith 99 14 1 2) (ρ : Matrix V V ℚ →ₗ[ℚ] U) :
    finrank ℚ (hiddenClasses G ρ) + finrank ℚ ((squareSpace G).map ρ) +
      finrank ℚ (edgeKernel G) =
    67 + finrank ℚ (periodSpace G) + finrank ℚ ((rotations G).map ρ) := by
  have a := observation_identity h ρ
  have b := period_rank h
  omega

theorem observation_floor (h : G.IsSRGWith 99 14 1 2) (ρ : Matrix V V ℚ →ₗ[ℚ] U) :
    57 + finrank ℚ ((rotations G).map ρ) ≤
    finrank ℚ (hiddenClasses G ρ) + finrank ℚ ((squareSpace G).map ρ) := by
  have a := observation_budget h ρ
  have b := edge_ten h
  omega

theorem observation_threshold (h : G.IsSRGWith 99 14 1 2) (ρ : Matrix V V ℚ →ₗ[ℚ] U) :
    finrank ℚ (hiddenClasses G ρ) + finrank ℚ ((squareSpace G).map ρ) ≤
      56 + finrank ℚ ((rotations G).map ρ) ↔
    11 + finrank ℚ (periodSpace G) ≤ finrank ℚ (edgeKernel G) := by
  have a := observation_budget h ρ
  omega

theorem pair_threshold (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (t : finrank ℚ (pairClasses G x y) ≤ 10) :
    11 + finrank ℚ (periodSpace G) ≤ finrank ℚ (edgeKernel G) := by
  have a := (pair_class_bounds h e).2
  have b := period_rank h
  omega

theorem rank_threshold (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    (f : Basis (Fin 44) ℚ (eigenspaceF G)) (e : Basis (Fin 54) ℚ (eigenspaceE G))
    (w : ∀ B ∈ primitivePencil c f e, B ≠ 0 → 40 < B.rank) :
    11 + finrank ℚ (periodSpace G) ≤ finrank ℚ (edgeKernel G) := by
  have r := rank_avoidance (r := 40) (primitivePencil c f e) (by simp) (by simp) w
  rw [Fintype.card_fin,Fintype.card_fin] at r
  have t := pencil_dimension f e h c
  have b := period_rank h
  omega

theorem reconstruction_failure (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    ∃ N ≤ squareSpace G, 11 ≤ finrank ℚ (N.map (rotations G).mkQ) ∧
      ∀ T : (V → ↥({x,y} : Finset V) → ℚ) →ₗ[ℚ] Matrix V V ℚ,
        ∀ Y ∈ N, Y - T (readColumns {x,y} Y) = Y := by
  refine ⟨zeroPair G x y,fun Y p => p.1.1,(pair_class_bounds h e).1,?_⟩
  intro T Y p
  rw [zero_pair_iff h e] at p
  have z : readColumns {x,y} Y = 0 := by
    funext i a
    obtain ⟨a,m⟩ := a
    rcases mem_insert.mp m with rfl|m
    · exact column_vanish p.1 i
    rw [mem_singleton] at m
    subst m
    exact column_vanish p.2 i
  rw [z,map_zero,sub_zero]

def PairRigidity : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∃ x y, G.Adj x y ∧ finrank ℚ (pairClasses G x y) ≤ 10

theorem rigidity_iff_nonexistence : PairRigidity ↔ Transport.nonexistence := by
  constructor
  · intro u g
    obtain ⟨H,d,h⟩ := conway99Problem_iff_exists_isSRGWith.mp g
    obtain ⟨x,y,e,t⟩ := u H h
    have a := (pair_class_bounds h e).1
    omega
  intro n V _ _ G _ h
  exact (n (conway99Problem_of_isConway99
    ((isStronglyRegular_iff_isSRGWith (SimpleGraph.ofMathlib G) 99 14 1 2).mpr h))).elim

end Conway99.Correspondence
