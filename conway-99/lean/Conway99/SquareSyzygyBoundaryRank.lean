module

public import Conway99.SquareSyzygySquareFringe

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

def squareSyzygyBoundaryKernel (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :=
  LinearMap.ker ((projE G).submatrix (fun j : ↥(triangleFringe G H) => j.val)
    (fun j : ↥(triangleFringe G H) => j.val)).mulVecLin

theorem squareSyzygy_boundary_equation {z : ↥((Γ) H) → ℚ} :
    z ∈ squareSyzygyBoundaryKernel G H ↔
      ∀ i, ∑ j ∈ ((𝓒) H).neighborFinset i, z j = 2/11 * ∑ j, z j - 4 * z i := by
  rw [squareSyzygyBoundaryKernel,LinearMap.mem_ker,funext_iff]
  constructor
  · intro a i
    have e := fringe_positive_block z i
    have t := a i
    rw [mulVecLin_apply,Pi.zero_apply] at t
    linarith
  intro a i
  rw [mulVecLin_apply,Pi.zero_apply]
  linarith [fringe_positive_block z i,a i]

theorem squareSyzygy_boundary_values (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G x u y v) :
    finrank ℚ (LinearMap.range (siteValues (Ω) ((Γ) {x,u,y,v}))) +
      finrank ℚ (squareSyzygySquareModes G x u y v) = 54 := by
  let H : Finset V := {x,u,y,v}
  let r := siteValues (Ω) ((Γ) H)
  let s := (Ω).subtype.comp (LinearMap.ker r).subtype
  have inj : Function.Injective s := (Ω).subtype_injective.comp (LinearMap.ker r).subtype_injective
  have a : LinearMap.range s = squareSyzygySquareModes G x u y v := by
    ext z
    constructor
    · rintro ⟨⟨⟨z,m⟩,b⟩,rfl⟩
      change z ∈ squareSyzygySquareModes G x u y v
      have l (i) (mi : i ∈ (Γ) H) : z i = 0 :=
        congrFun (LinearMap.mem_ker.mp b) ⟨i,mi⟩
      refine ⟨m,fun i hi => ?_⟩
      by_cases it : i ∈ H
      · exact squareSyzygy_square_zero h w m l i it
      apply l
      rw [outer_mem] at hi
      apply fringe_mem.mpr
      exact ⟨it,by by_contra! p; exact hi ⟨it,p⟩⟩
    · intro m
      refine ⟨⟨⟨z,m.1⟩,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
      funext i
      exact m.2 i.val fun e => disjoint_left.mp outer_disjoint e i.property
  rw [← a,LinearMap.finrank_range_of_inj inj]
  exact r.finrank_range_add_finrank_ker.trans (finrank_eigenspaceE h)

theorem squareSyzygy_boundary_rank (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    finrank ℚ (squareSyzygySquareModes G x u y v) =
      10 + finrank ℚ (squareSyzygyBoundaryKernel G {x,u,y,v}) := by
  have a := squareSyzygy_boundary_values h w
  rw [← range_projE_eq_eigenspaceE h,sites_gram_rank _ projE_transpose (projE_mul_self h)] at a
  have b := ((projE G).submatrix (fun j : ↥((Γ) {x,u,y,v}) => j.val)
        (fun j : ↥((Γ) {x,u,y,v}) => j.val)).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_pi,Fintype.card_coe,squareSyzygy_square_fringe h w] at b
  unfold squareSyzygyBoundaryKernel
  omega

end Conway99.Correspondence
