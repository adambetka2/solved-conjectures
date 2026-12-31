module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import Conway99.SquareSyzygyRemainder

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

noncomputable def squareSyzygyDual (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :=
  (LinearMap.range (squareSyzygyMap G H (modeImage G))).dualAnnihilator.comap
    (dotProductEquiv ℚ ↥(squareSyzygyTriples G)).toLinearMap

local notation "D₁" => squareSyzygyDual G H

theorem squareSyzygy_dual_iff {g : Ω} :
    g ∈ D₁ ↔ ∀ X : ↥H → U, ∑ s, g s * (B₁) X s = 0 := by
  rw [squareSyzygyDual,Submodule.mem_comap,Submodule.mem_dualAnnihilator]
  refine ⟨fun p X => p _ (LinearMap.mem_range_self _ X),?_⟩
  rintro p _ ⟨X,rfl⟩
  exact p X

theorem squareSyzygy_dual_dimension (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) : finrank ℚ (squareSyzygyDual G H) = squareSyzygyCorank G H := by
  let L₀ := LinearMap.range (squareSyzygyMap G H (modeImage G))
  let r := dotProductEquiv ℚ ↥(squareSyzygyTriples G)
  have f : squareSyzygyDual G H = L₀.dualAnnihilator.map r.symm.toLinearMap := by
    ext x
    change r x ∈ L₀.dualAnnihilator ↔ _
    exact ⟨fun e => ⟨r x,e,r.symm_apply_apply _⟩, by
      rintro ⟨y,e,rfl⟩
      exact (r.apply_symm_apply y).symm ▸ e⟩
  rw [f,r.symm.finrank_map_eq]
  have v := Subspace.finrank_add_finrank_dualAnnihilator_eq L₀
  have t := L₀.finrank_quotient_add_finrank
  change _ = finrank ℚ (_ ⧸ L₀)
  omega

def squareSyzygyExtend (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (↥(squareSyzygyTriples G) → ℚ) →ₗ[ℚ] (Finset V → ℚ) where
  toFun g s := if m : s ∈ squareSyzygyTriples G then g ⟨s,m⟩ else 0
  map_add' _ _ := by funext s; simp only [Pi.add_apply]; split <;> simp
  map_smul' _ _ := by funext s; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

def squareSyzygySlice (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (↥(squareSyzygyTriples G) → ℚ) →ₗ[ℚ] Matrix V V ℚ where
  toFun g := Matrix.of fun j k => squareSyzygyExtend G g {i,j,k}
  map_add' f g := by ext; simp [map_add]
  map_smul' c f := by ext; simp [map_smul]

lemma squareSyzygy_slice_symm (g : Ω) (i : V) : (squareSyzygySlice G i g).IsSymm := by
  ext j k
  change squareSyzygyExtend G g {i,k,j} = squareSyzygyExtend G g {i,j,k}
  rw [pair_comm k j]

lemma squareSyzygy_slice_diag (g : Ω) (i j : V) : squareSyzygySlice G i g j j = 0 := by
  have d : ({i,j,j} : Finset V) ∉ T := by
    intro m
    have e := (mem_powersetCard.mp (mem_sdiff.mp m).1).2
    have u : ({i,j,j} : Finset V).card ≤ 2 := by
      by_cases a : i = j <;> simp [a]
    omega
  exact dite_eq_right d

end Conway99.Correspondence
