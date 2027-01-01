module

public import Conway99.SquareSyzygyNegativeRows

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X Y Z : Matrix V V ℚ} {h : G.IsSRGWith 99 14 1 2}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "𝓝₀" => negativeForms G
local notation "𝓐" => Matrix V V ℚ
local notation "𝓕" => eigenspaceF G
local notation "𝓝₁" => squareSyzygyFormZero G
local notation "𝓡" => squareSyzygyFormRow (V:=V)
local notation "𝓚" => squareSyzygyStarZero G

def squareSyzygyEdgeZero (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  squareSyzygyFormZero G x ⊓ LinearMap.ker (squareSyzygyFormRow y)

local notation "𝓝₂" => squareSyzygyEdgeZero G

def squareSyzygyFormPoint (i : V) : Matrix V V ℚ →ₗ[ℚ] ℚ where
  toFun Z := Z i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma squareSyzygy_form_edge_iff : Z ∈ (𝓝₂) x y ↔
    Z ∈ (𝓝₁) x ∧ Z ∈ (𝓝₁) y := by
  rw [squareSyzygyEdgeZero,Submodule.mem_inf,LinearMap.mem_ker,funext_iff,
    squareSyzygy_form_zero,squareSyzygy_form_zero]
  change ((Z ∈ (𝓝₀) ∧ ∀ j, Z x j = 0) ∧ ∀ j, Z y j = 0) ↔ _
  tauto

lemma squareSyzygy_form_step (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (S : Submodule ℚ (Matrix V V ℚ))
    (p : S ≤ (𝓝₁) x) (q : ∀ Z ∈ S, Z y y = 0) :
    finrank ℚ (S.map ((𝓡) y)) ≤ 30 := by
  have b : S.map ((𝓡) y) ≤ (𝓕) ⊓ LinearMap.ker (atNeighbors G x) := by
    rintro _ ⟨Z,d,rfl⟩
    refine ⟨squareSyzygy_form_mode (p d).1 y,LinearMap.mem_ker.mpr ?_⟩
    funext j
    exact squareSyzygy_form_kill h (p d) e (q Z d) ((G.mem_neighborFinset _ _).mp j.property)
  exact (Submodule.finrank_mono b).trans_eq (local_dimensions h x).2

theorem squareSyzygy_form_edge (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank ℚ ((𝓝₁) x) ≤ 31 + finrank ℚ ((𝓝₂) x y) := by
  let f := squareSyzygyFormPoint y
  let S := (𝓝₁) x ⊓ LinearMap.ker f
  have t := restrict_rank ((𝓝₁) x) f
  have b := (((𝓝₁) x).map f).finrank_le
  rw [Module.finrank_self] at b
  have a := restrict_rank S ((𝓡) y)
  have c := squareSyzygy_form_step h e S inf_le_left fun _ q => LinearMap.mem_ker.mp q.2
  have w : S ⊓ LinearMap.ker ((𝓡) y) ≤ (𝓝₂) x y := inf_le_inf_right _ inf_le_left
  have u := Submodule.finrank_mono w
  change finrank ℚ (((𝓝₁) x).map f) + finrank ℚ S = _ at t
  omega

theorem squareSyzygy_form_second (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    finrank ℚ (negativeTests G) ≤ 74 + finrank ℚ ((𝓝₂) x y) := by
  have t := squareSyzygy_form_first h x
  rw [squareSyzygy_form_dimension h] at t
  have s := squareSyzygy_form_edge h e
  omega

end Conway99.Correspondence
