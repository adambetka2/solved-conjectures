module

public import Conway99.SquareSyzygyNegativeStar
public import Conway99.RootAxes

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

def squareSyzygyStarDiag (r : Cells.Root G x false) : Matrix V V ℚ →ₗ[ℚ] (Fin 7 → ℚ) where
  toFun Z a := Z (r.pt a false) (r.pt a false)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def squareSyzygyStarZero (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  squareSyzygyFormZero G x ⊓ LinearMap.ker
    (LinearMap.pi fun a : ↥(G.neighborFinset x) =>
      (atNeighbors G x).comp (squareSyzygyFormRow a.val))

local notation "𝓚" => squareSyzygyStarZero G

theorem squareSyzygy_star_zero : Z ∈ (𝓚) x ↔ Z ∈ (𝓝₁) x ∧
    ∀ i j, G.Adj x i → G.Adj x j → Z i j = 0 := by
  rw [squareSyzygyStarZero,Submodule.mem_inf,LinearMap.mem_ker]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro d i j e f
    exact congrFun (congrFun d ⟨i,(G.mem_neighborFinset _ _).mpr e⟩)
      ⟨j,(G.mem_neighborFinset _ _).mpr f⟩
  intro d
  funext i j
  exact d _ _ ((G.mem_neighborFinset _ _).mp i.property) ((G.mem_neighborFinset _ _).mp j.property)

theorem squareSyzygy_star_chart (r : Cells.Root G x false) :
    (𝓝₁) x ⊓ LinearMap.ker (squareSyzygyStarDiag r) = (𝓚) x := by
  ext Z
  rw [Submodule.mem_inf,LinearMap.mem_ker,squareSyzygy_star_zero]
  refine and_congr_right fun p => ⟨?_,?_⟩
  · intro d i j e f
    refine squareSyzygy_form_kill r.h p e ?_ f
    obtain ⟨a,s,rfl⟩ := r.onto _ e
    have q : Z (r.pt a false) (r.pt a false) = 0 := congrFun d a
    cases s
    · exact q
    rw [← squareSyzygy_form_mate r.h p (r.touch a false) (r.touch a true) (r.flip a false)]
    exact q
  intro d
  funext a
  exact d _ _ (r.touch a false) (r.touch a false)

theorem squareSyzygy_form_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (𝓝₀) = finrank ℚ (negativeTests G) + 1 := by
  have t := restrict_rank (negativeBlock G) (signProjection G)
  rw [negative_block_rank h] at t
  change finrank ℚ (negativeImage G) + finrank ℚ (𝓝₀) = 990 at t
  have r := negative_rank h
  omega

theorem squareSyzygy_form_first (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ (𝓝₀) ≤ 44 + finrank ℚ ((𝓝₁) x) := by
  have b : (𝓝₀).map ((𝓡) x) ≤ (𝓕) := by
    rintro _ ⟨Z,p,rfl⟩
    exact squareSyzygy_form_mode p x
  have s := Submodule.finrank_mono b
  rw [finrank_eigenspaceF h] at s
  rw [← restrict_rank (𝓝₀) ((𝓡) x)]
  exact Nat.add_le_add_right s _

theorem squareSyzygy_form_star (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ (negativeTests G) ≤ 50 + finrank ℚ ((𝓚) x) := by
  obtain ⟨r⟩ := Cells.any_chart h x
  have b := restrict_rank ((𝓝₁) x) (squareSyzygyStarDiag r)
  rw [squareSyzygy_star_chart] at b
  have s := (((𝓝₁) x).map (squareSyzygyStarDiag r)).finrank_le
  rw [finrank_pi,Fintype.card_fin] at s
  have t := squareSyzygy_form_first h x
  rw [squareSyzygy_form_dimension h] at t
  omega

end Conway99.Correspondence
