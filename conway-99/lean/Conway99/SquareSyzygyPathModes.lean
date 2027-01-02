module

public import Conway99.SquareSyzygyPathProjection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

open Rigidity
local notation "A" => G.adjMatrix ℚ
local notation "𝓛" => G.neighborFinset
local notation "Ω" => eigenspaceE G
local notation "Γ" => triangleFringe G
local notation "𝓒" => fringeGraph G
variable {f : V → ℚ} {w : circuit G x u y v}

local notation "Λ" => triangleFringe G (insert x (insert u (singleton y)))

theorem squareSyzygy_path_rank (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G x u y v) :
    finrank ℚ ↥((Ω) ⊓ LinearMap.ker (pairCutPointEval (Λ))) ≤ 19 := by
  have a : finrank ℚ ((Ω).map (pairCutPointEval (Λ))) = (Λ).card := by
    rw [← range_projE_eq_eigenspaceE h]
    exact neighborMode_independent _ projE_transpose fun _ q b =>
      squareSyzygy_path_independent h w q b
  have t := restrict_rank (Ω) (pairCutPointEval (Λ))
  rw [a,finrank_eigenspaceE h] at t
  have c := squareSyzygy_path_fringe h w
  omega

theorem squareSyzygy_square_nineteen (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G x u y v) :
    finrank ℚ (squareSyzygySquareModes G x u y v) ≤ 19 := by
  refine le_trans (Submodule.finrank_mono ?_) (squareSyzygy_path_rank h w)
  intro z b
  refine ⟨b.1,LinearMap.mem_ker.mpr ?_⟩
  funext i
  refine b.2 i.val ?_
  intro m
  obtain ⟨_,j,n,a⟩ := fringe_mem.mp i.property
  have q : j ∈ ({x,u,y,v} : Finset V) := by
    simp only [mem_insert,mem_singleton] at n ⊢
    tauto
  exact (outer_mem.mp m).2 j q a

theorem squareSyzygy_boundary_nine (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G x u y v) :
    finrank ℚ (squareSyzygyBoundaryKernel G {x,u,y,v}) ≤ 9 := by
  have d := squareSyzygy_square_nineteen h w
  rw [squareSyzygy_boundary_rank h w] at d
  omega

theorem squareSyzygy_shell_nineteen (h : G.IsSRGWith 99 14 1 2)
    (m : i ∈ across G x) :
    squareSyzygyRowRank (squareSyzygyPositiveShell G x) i ≤ 19 := by
  obtain ⟨u,v,w⟩ := circuit_of_across h m
  exact (squareSyzygy_square_rank h w).trans (squareSyzygy_square_nineteen h w)

end Conway99.Correspondence
