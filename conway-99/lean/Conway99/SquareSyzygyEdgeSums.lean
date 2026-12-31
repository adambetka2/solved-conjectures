module

public import Conway99.SquareSyzygyWedges

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

local notation "M" => squareSpace G
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "Q" => signs G
local notation "U" => modeImage G

variable {P : Submodule ℚ (Matrix V V ℚ)}
local notation "T" => squareSyzygyTriples G
local notation "L" => squareSyzygyAt H P
local notation "B" => squareSyzygyMap G H P
local notation "B₁" => squareSyzygyMap G H (U)
local notation "B₂" => squareSyzygyMap G H (Q)

variable {X : ↥H → P}

local notation "τ" => squareSyzygyTerm H P

open Diagonal
local notation "A" => G.adjMatrix ℚ
local notation "e₀" => squareSyzygyNullity G H
local notation "c₀" => squareSyzygyCorank G H
local notation "e₁" => squareSyzygyNullity G univ
local notation "c₁" => squareSyzygyCorank G univ

variable {C : Corners G}

local notation "π₀" => signProjection G
local notation "Σ₀" => squareSyzygySide G

variable {W : Matrix V V ℚ}

local notation "L₁" => squareSyzygyAt H (U)

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)

local notation "D₁" => squareSyzygyDual G H
local notation "Z₀" => squareSyzygySlice G
local notation "δ₀" => squareSyzygyExtend G

local notation "J₀" => symSpace V ⊓ LinearMap.ker (Matrix.diagLinearMap V ℚ ℚ)

local notation "E₀" => closeSpace G ⊓ LinearMap.ker (Matrix.diagLinearMap V ℚ ℚ)
local notation "ω₀" => squareSyzygyWeight G
local notation "O" => squareSyzygyObservation G univ (fun _ => 1)

local notation "N₀" => squareSyzygyNormalized G H
local notation "N₁" => squareSyzygyNormalized G univ
local notation "D₂" => squareSyzygyDual G univ
local notation "Y₀" => fun i g => signProjection G (squareSyzygySlice G i g)

local notation "C₀" => squareSyzygyWedges G

def squareSyzygyEdgeSums (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (↥(squareSyzygyTriples G) → ℚ) →ₗ[ℚ] Matrix V V ℚ where
  toFun g := squareSyzygyWedges G g + (squareSyzygyWedges G g)ᵀ
  map_add' f g := by rw [map_add,Matrix.transpose_add]; abel
  map_smul' c f := by rw [map_smul,Matrix.transpose_smul,smul_add]; rfl

local notation "S₀" => squareSyzygyEdgeSums G

theorem squareSyzygy_edge_sums (g : Ω) (e : G.Adj i j) :
    (S₀) g i j = (∑ k ∈ G.neighborFinset i, (δ₀) g {i,j,k}) +
                  ∑ k ∈ G.neighborFinset j, (δ₀) g {i,j,k} := by
  change (C₀) g i j + (C₀) g j i = _
  rw [squareSyzygy_wedges g e,squareSyzygy_wedges g e.symm]
  simp_rw [insert_comm j i]

lemma squareSyzygy_edge_off (g : Ω) (e : ¬ G.Adj i j) : (S₀) g i j = 0 := by
  change (C₀) g i j + (C₀) g j i = _
  have f : (C₀) g i j = 0 := ite_eq_right e
  have a : (C₀) g j i = 0 := ite_eq_right (mt _root_.SimpleGraph.Adj.symm e)
  rw [f,a,zero_add]

lemma squareSyzygy_edge_mem (g : Ω) : (S₀) g ∈ (E₀) := by
  refine ⟨⟨?_,fun _ _ _ e => squareSyzygy_edge_off g e⟩,
    LinearMap.mem_ker.mpr (funext fun i => squareSyzygy_edge_off g (G.loopless.irrefl i))⟩
  change ((C₀) g + ((C₀) g)ᵀ)ᵀ = _
  rw [Matrix.transpose_add,Matrix.transpose_transpose,add_comm]
  rfl

theorem squareSyzygy_edge_total (h : G.IsSRGWith 99 14 1 2) {g : Ω} (p : g ∈ D₂) :
    ∑ i, ∑ j, (S₀) g i j = 0 := by
  have d : ∑ i, ∑ j, (C₀) g i j = 0 :=
    sum_eq_zero fun i _ => squareSyzygy_wedge_sum h p (mem_univ i)
  change ∑ i, ∑ j, ((C₀) g i j + (C₀) g j i) = 0
  simp only [sum_add_distrib,d,zero_add]
  rw [sum_comm]
  exact d

theorem squareSyzygy_edge_cost (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ ((N₁).map (S₀)) ≤ 692 := by
  have a : (N₁).map (S₀) ≤ (E₀) := by
    rintro _ ⟨g,_,rfl⟩
    exact squareSyzygy_edge_mem g
  have b : ¬ (E₀) ≤ (N₁).map (S₀) := by
    intro w
    have d : (A) ∈ (E₀) := by
      refine ⟨⟨G.isSymm_adjMatrix,fun i j _ e => ?_⟩,LinearMap.mem_ker.mpr ?_⟩
      · rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right e]
      funext i
      change (A) i i = 0
      simp
    obtain ⟨g,p,f⟩ := w d
    have q := (squareSyzygy_differences h).mpr ((squareSyzygy_normalized h).mp p).1
    have t := squareSyzygy_edge_total h q
    rw [f] at t
    have v (i : V) : ∑ j, (A) i j = 14 := by
      simp only [_root_.SimpleGraph.adjMatrix_apply,← sum_filter,
        ← _root_.SimpleGraph.neighborFinset_eq_filter,sum_const,nsmul_eq_mul,
        _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq]
      norm_num
    simp only [v,sum_const,nsmul_eq_mul,card_univ,h.card] at t
    norm_num at t
  have t := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge a b)
  rw [squareSyzygy_edge_dimension h] at t
  omega

end Conway99.Correspondence
