module

public import Conway99.SquareSyzygyEdgeSums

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

local notation "S₀" => squareSyzygyEdgeSums G

def squareSyzygyGradient (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (↥(squareSyzygyTriples G) → ℚ) →ₗ[ℚ] (V → Matrix V V ℚ) :=
  LinearMap.pi fun i => (signProjection G).comp (squareSyzygySlice G i)

local notation "G₀" => squareSyzygyGradient G

theorem squareSyzygy_flat_iff (h : G.IsSRGWith 99 14 1 2) {g : Ω} :
    g ∈ LinearMap.ker (G₀) ↔
    ∀ (i : V) ⦃j u k v : V⦄, circuit G j u k v →
      (δ₀) g {i,j,k} = (δ₀) g {i,u,v} := by
  constructor
  · intro p i j u k v q
    have d : (π₀) ((Z₀) i g) = 0 := congrFun (LinearMap.mem_ker.mp p) i
    have a := squareSyzygy_difference h g i q
    rw [d,Matrix.zero_apply,mul_zero] at a
    exact sub_eq_zero.mp a.symm
  intro p
  apply LinearMap.mem_ker.mpr
  funext i
  ext j k
  change (π₀) ((Z₀) i g) j k = 0
  by_cases a : k ∈ across G j
  · obtain ⟨u,v,q⟩ := circuit_of_across h a
    have t := squareSyzygy_difference h g i q
    rw [p i q,sub_self] at t
    exact (mul_eq_zero.mp t).resolve_left (by norm_num)
  rw [sign_apply,ite_eq_right a]

theorem squareSyzygy_flat_path (h : G.IsSRGWith 99 14 1 2) {g : Ω}
    (p : g ∈ LinearMap.ker (G₀)) (a : G.Adj i j) (b : G.Adj i k) :
    (δ₀) g {i,j,k} = 0 := by
  have v := squareSyzygy_wedge h g a b
  have d : (Y₀) i g = 0 := congrFun (LinearMap.mem_ker.mp p) i
  rw [d,Matrix.zero_apply,mul_zero] at v
  exact v

lemma squareSyzygy_flat_dual (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    LinearMap.ker (G₀) ≤ squareSyzygyDual G H := by
  intro g p
  rw [squareSyzygy_differences h]
  intro i _
  have d : (π₀) ((Z₀) i g) = 0 := congrFun (LinearMap.mem_ker.mp p) i
  rw [d]
  exact Submodule.zero_mem _

lemma squareSyzygy_flat_edge (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.ker (G₀) ≤ LinearMap.ker (S₀) := by
  intro g p
  apply LinearMap.mem_ker.mpr
  ext i j
  by_cases a : G.Adj i j
  · change (C₀) g i j + (C₀) g j i = 0
    have d (i : V) : (Y₀) i g = 0 := congrFun (LinearMap.mem_ker.mp p) i
    rw [squareSyzygy_wedges_signed h g a,squareSyzygy_wedges_signed h g a.symm,d,d]
    simp
  exact squareSyzygy_edge_off g a

noncomputable def squareSyzygyFlat (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  squareSyzygyNormalized G univ ⊓ LinearMap.ker (squareSyzygyGradient G)

theorem squareSyzygy_flat_conditions (h : G.IsSRGWith 99 14 1 2) {g : Ω} :
    g ∈ squareSyzygyFlat G ↔
      (∀ i ⦃j u k v⦄, circuit G j u k v → (δ₀) g {i,j,k} = (δ₀) g {i,u,v}) ∧
        ∀ ⦃j k⦄, G.Adj j k → (O) g j k = 0 := by
  rw [squareSyzygyFlat,Submodule.mem_inf,← squareSyzygy_flat_iff h,
    squareSyzygy_normalized h,← squareSyzygy_differences h]
  exact ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨squareSyzygy_flat_dual h _ p.1,p.2⟩,p.1⟩⟩

theorem squareSyzygy_flat_independent (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    squareSyzygyNormalized G H ⊓ LinearMap.ker (G₀) = squareSyzygyFlat G := by
  ext g
  rw [Submodule.mem_inf,squareSyzygy_normalized h,← squareSyzygy_differences h,
    squareSyzygy_flat_conditions h,← squareSyzygy_flat_iff h]
  exact ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨squareSyzygy_flat_dual h _ p.1,p.2⟩,p.1⟩⟩

end Conway99.Correspondence
