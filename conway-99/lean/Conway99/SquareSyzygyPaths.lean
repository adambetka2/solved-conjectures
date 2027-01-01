module

public import Conway99.SquareSyzygyCirculation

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

lemma squareSyzygy_path_mem (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) (m : i ∈ exterior G x y z) :
    G.Adj x i ∧ y ≠ i ∧ ¬ G.Adj y i ∧ ({x,y,i} : Finset V) ∈ T := by
  obtain ⟨n,f⟩ := mem_across.mp (side_apart h e.symm b a m)
  have s := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp
    (mem_erase.mp (mem_erase.mp m).2).2
  exact ⟨s,n,f,mem_sdiff.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,card_eq_three.mpr ⟨x,y,i,e.ne,s.ne,n,rfl⟩⟩,
      fun v => f (_root_.SimpleGraph.is3Clique_triple_iff.mp
        (_root_.SimpleGraph.mem_cliqueFinset_iff.mp v)).2.2⟩⟩

noncomputable def squareSyzygyPath (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x y z : V) : (↥(squareSyzygyTriples G) → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ i ∈ exterior G x y z,
    if m : ({x,y,i} : Finset V) ∈ squareSyzygyTriples G then f ⟨_,m⟩ else 0
  map_add' f g := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  map_smul' c f := by
    rw [smul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp

lemma squareSyzygy_path (h : G.IsSRGWith 99 14 1 2) (p : P ≤ Q)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) (X : ↥H → P) :
    squareSyzygyPath G x y z ((B) X) = (L x X * A) y x := by
  have r := squareSyzygy_local p X
  rw [← (r x).exterior_sum e a b]
  apply sum_congr rfl
  intro i m
  obtain ⟨s,t,_,v⟩ := squareSyzygy_path_mem h e a b m
  rw [dite_eq_left v,squareSyzygy_read p X _ e.ne s.ne t rfl,squareSyzygy_value,
    (r i).edge e,(r y).edge s.symm,add_zero,add_zero]

noncomputable def squareSyzygyCorrect (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x y z : V) :=
  squareSyzygySide G x y z - squareSyzygyPath G x y z + squareSyzygyPath G x z y -
    squareSyzygyPath G y x z + squareSyzygyPath G y z x

lemma squareSyzygy_path_eq (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z) (X : ↥H → U) :
    (L₁ x X * A) y z = (L₁ x X * A) y x - (L₁ x X * A) z x := by
  have t := squareSyzygy_circulation h (squareSyzygy_member X x) e a b
  linarith only [t,squareSyzygy_cancel h (squareSyzygy_mode h) X x e]

theorem squareSyzygy_correct_zero (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z) (X : ↥H → U) :
    squareSyzygyCorrect G x y z ((B₁) X) = 0 := by
  have p := squareSyzygy_mode h
  simp only [squareSyzygyCorrect,LinearMap.add_apply,LinearMap.sub_apply]
  rw [squareSyzygy_side h p e a b,squareSyzygy_path h p e a b,
    squareSyzygy_path h p a e b.symm,squareSyzygy_path h p e.symm b a,
    squareSyzygy_path h p b e.symm a.symm,squareSyzygy_path_eq h e a b,
    squareSyzygy_path_eq h e.symm b a]
  ring

end Conway99.Correspondence
