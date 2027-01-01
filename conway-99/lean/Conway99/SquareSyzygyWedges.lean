module

public import Conway99.SquareSyzygyNormalization
public import Conway99.ThinRank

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

lemma squareSyzygy_repeat (g : Ω) (i j : V) : (δ₀) g {i,i,j} = 0 := by
  rw [show ({i,i,j} : Finset V) = {j,i,i} from by ext; simp; tauto]
  exact squareSyzygy_slice_diag g j i

lemma squareSyzygy_triangle_zero (g : Ω) (a : G.Adj i j)
    (b : G.Adj i k) (c : G.Adj j k) : (δ₀) g {i,j,k} = 0 := by
  have t := _root_.SimpleGraph.mem_cliqueFinset_iff.mpr
    (_root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨a,b,c⟩)
  have f : ({i,j,k} : Finset V) ∉ T := fun m => (mem_sdiff.mp m).2 t
  exact dite_eq_right f

theorem squareSyzygy_wedge (h : G.IsSRGWith 99 14 1 2) (g : Ω)
    (a : G.Adj i j) (b : G.Adj i k) :
    (Z₀) i g j k = 2 * (Y₀) i g j k := by
  have p : Opposed G ((Y₀) i g) := (sign_proj h).map_mem _
  by_cases d : j = k
  · subst k
    rw [squareSyzygy_slice_diag,p.diag,mul_zero]
  by_cases e : G.Adj j k
  · rw [p.edge e,mul_zero]
    exact squareSyzygy_triangle_zero g a b e
  obtain ⟨u,v,t,l,m,n,o,f⟩ := two_parents h d e
  obtain ⟨r,q⟩ : ∃ r, circuit G j i k r := by
    have z := f i a.symm b.symm
    simp only [mem_insert,mem_singleton] at z
    rcases z with rfl|rfl
    · exact ⟨_,d,t,l,m.symm,o,n.symm⟩
    exact ⟨_,d,t.symm,n,o.symm,m,l.symm⟩
  rw [squareSyzygy_difference h g i q,squareSyzygy_repeat,sub_zero]
  rfl

def squareSyzygyWedges (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (↥(squareSyzygyTriples G) → ℚ) →ₗ[ℚ] Matrix V V ℚ where
  toFun g := Matrix.of fun i j =>
    if G.Adj i j then (squareSyzygySlice G i g * G.adjMatrix ℚ) j i else 0
  map_add' f g := by
    ext i j
    simp only [Matrix.of_apply,map_add,Matrix.add_mul,Matrix.add_apply]
    split <;> simp
  map_smul' c f := by
    ext i j
    simp only [Matrix.of_apply,map_smul,Matrix.smul_mul,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

local notation "C₀" => squareSyzygyWedges G

lemma squareSyzygy_wedges (g : Ω) (e : G.Adj i j) :
    (C₀) g i j = ∑ k ∈ G.neighborFinset i, (δ₀) g {i,j,k} := by
  change (if G.Adj i j then ((Z₀) i g * A) j i else 0) = _
  rw [ite_eq_left e,_root_.SimpleGraph.mul_adjMatrix_apply]
  rfl

theorem squareSyzygy_wedges_signed (h : G.IsSRGWith 99 14 1 2) (g : Ω)
    (e : G.Adj i j) : (C₀) g i j = 2 * ((Y₀) i g * A) j i := by
  rw [squareSyzygy_wedges g e,_root_.SimpleGraph.mul_adjMatrix_apply,mul_sum]
  exact sum_congr rfl fun k m =>
    squareSyzygy_wedge h g e ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)

theorem squareSyzygy_wedge_sum (h : G.IsSRGWith 99 14 1 2) {g : Ω}
    (p : g ∈ D₁) (a : i ∈ H) : ∑ j, (C₀) g i j = 0 := by
  have b := squareSyzygy_focus h p a
  have t := shift_sandwich_zero h (LinearMap.mem_ker.mp b.2.2)
  have d : Opposed G ((π₀) ((Z₀) i g)) := b.1
  trans 2 * (A * ((Y₀) i g * A)) i i
  · rw [_root_.SimpleGraph.adjMatrix_mul_apply,mul_sum]
    rw [← sum_subset (subset_univ (G.neighborFinset i)) (f := fun j => (C₀) g i j) (by
      intro j _ y
      exact ite_eq_right (mt (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr y))]
    exact sum_congr rfl fun j m => squareSyzygy_wedges_signed h g
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
  rw [← Matrix.mul_assoc,t,Matrix.smul_apply,d.diag,smul_zero,mul_zero]

end Conway99.Correspondence
