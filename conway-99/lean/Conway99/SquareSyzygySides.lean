module

public import Conway99.SquareSyzygyTerms
public import Conway99.PairSites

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

lemma squareSyzygy_attach (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) (m : i ∈ exterior G z x y) :
    x ≠ i ∧ y ≠ i ∧ ¬ G.Adj x i ∧ ¬ G.Adj y i ∧ ({x,y,i} : Finset V) ∈ T := by
  obtain ⟨n,f⟩ := mem_across.mp (side_apart h a e b.symm m)
  have k : i ∈ exterior G z y x := by
    simpa only [exterior,erase_right_comm] using m
  obtain ⟨r,g⟩ := mem_across.mp (side_apart h b e.symm a.symm k)
  exact ⟨n,r,f,g,mem_sdiff.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,card_eq_three.mpr ⟨x,y,i,e.ne,n,r,rfl⟩⟩,
      fun v => f (_root_.SimpleGraph.is3Clique_triple_iff.mp
        (_root_.SimpleGraph.mem_cliqueFinset_iff.mp v)).2.1⟩⟩

noncomputable def squareSyzygySide (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x y z : V) : (↥(squareSyzygyTriples G) → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ i ∈ exterior G z x y,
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

lemma squareSyzygy_side (h : G.IsSRGWith 99 14 1 2) (p : P ≤ Q)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) (X : ↥H → P) :
    squareSyzygySide G x y z ((B) X) =
      (L x X * A) y z + (L y X * A) x z := by
  have r := squareSyzygy_local p X
  have f : exterior G z x y = exterior G z y x := by simp [exterior,erase_right_comm]
  rw [← (r x).exterior_sum b.symm a.symm e.symm,
    ← (r y).exterior_sum a.symm b.symm e,← f,← sum_add_distrib]
  apply sum_congr rfl
  intro i m
  obtain ⟨s,t,_,_,v⟩ := squareSyzygy_attach h e a b m
  rw [dite_eq_left v,squareSyzygy_read p X _ e.ne s t rfl,squareSyzygy_value,
    (r i).edge e,add_zero,(r y).symm.apply x i]

noncomputable def squareSyzygyTriangles (C : Corners G) :
    (↥(squareSyzygyTriples G) → ℚ) →ₗ[ℚ] (Face G → ℚ) :=
  LinearMap.pi fun t =>
    squareSyzygySide G (C.x t) (C.y t) (C.z t) +
    squareSyzygySide G (C.y t) (C.z t) (C.x t) +
    squareSyzygySide G (C.z t) (C.x t) (C.y t)

lemma squareSyzygy_cancel (h : G.IsSRGWith 99 14 1 2) (p : P ≤ Q)
    (X : ↥H → P) (i : V) (e : G.Adj j k) : (L i X * A) j k + (L i X * A) k j = 0 := by
  have r := squareSyzygy_local p X i
  have f := r.shift_edge h e
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj r.symm,r.edge e,add_zero,add_comm] at f
  exact f

theorem squareSyzygy_triangles_zero (h : G.IsSRGWith 99 14 1 2) (p : P ≤ Q)
    (C : Corners G) : LinearMap.range (B) ≤ LinearMap.ker (squareSyzygyTriangles C) := by
  rintro _ ⟨X,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext t
  obtain ⟨e,a,b⟩ := C.sides t
  rw [squareSyzygyTriangles,LinearMap.pi_apply,LinearMap.add_apply,LinearMap.add_apply,
    squareSyzygy_side h p e a b,squareSyzygy_side h p b e.symm a.symm,
    squareSyzygy_side h p a.symm b.symm e,Pi.zero_apply]
  linarith only [squareSyzygy_cancel h p X (C.x t) b,squareSyzygy_cancel h p X (C.y t) a,
    squareSyzygy_cancel h p X (C.z t) e]

end Conway99.Correspondence
