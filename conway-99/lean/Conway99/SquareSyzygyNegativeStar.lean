module

public import Conway99.SquareSyzygyWeightKernel
public import Conway99.NeighborModeValues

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

def squareSyzygyFormRow (x : V) : Matrix V V ℚ →ₗ[ℚ] (V → ℚ) where
  toFun Z := Z x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def squareSyzygyFormZero (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  negativeForms G ⊓ LinearMap.ker (squareSyzygyFormRow x)

local notation "𝓝₁" => squareSyzygyFormZero G

lemma squareSyzygy_form_zero :
    Z ∈ (𝓝₁) x ↔ Z ∈ (𝓝₀) ∧ ∀ j, Z x j = 0 := by
  rw [squareSyzygyFormZero,Submodule.mem_inf,LinearMap.mem_ker,funext_iff]
  rfl

lemma squareSyzygy_form_mode (p : Z ∈ (𝓝₀)) (i : V) : Z i ∈ (𝓕) := by
  apply Module.End.mem_eigenspace_iff.mpr
  have t := congrArg (fun X : 𝓐 => X i) (negative_right p)
  change (Z i) ᵥ* (A) = (-4 : ℚ) • Z i at t
  rw [← mulVec_transpose,TriangleForest.adjMatrix_transpose] at t
  exact t

lemma squareSyzygy_form_off (h : G.IsSRGWith 99 14 1 2)
    (p : Z ∈ (𝓝₁) x) (e : G.Adj x i) (f : G.Adj x j)
    (u : i ≠ j) (v : ¬G.Adj i j) : Z i j = 0 := by
  obtain ⟨y,a,b⟩ := exists_mem_ne (show 1 < (common G i j).card by
    rw [two h (mem_across.mpr ⟨u,v⟩)]; decide) x
  have c := mem_common.mp a
  have d : circuit G i x j y := ⟨u,b.symm,e.symm,f,c.2,c.1.symm⟩
  rw [zero_projection_equal h p.1.1.1 p.1.2 d]
  exact (squareSyzygy_form_zero.mp p).2 _

lemma squareSyzygy_form_pair (h : G.IsSRGWith 99 14 1 2)
    (p : Z ∈ (𝓝₁) x) (e : G.Adj x i) (f : G.Adj x j) (u : G.Adj i j) :
    Z i i + Z i j = 0 := by
  have s : (Z * (A)) i x = 0 := by
    have d : Z i x = 0 := by
      rw [(show Z.IsSymm from p.1.1.1).apply x i]
      exact (squareSyzygy_form_zero.mp p).2 _
    rw [negative_right p.1,Matrix.smul_apply,d,smul_zero]
  rw [_root_.SimpleGraph.mul_adjMatrix_apply] at s
  rw [← s]
  have t : Z i i + Z i j = ∑ k ∈ ({i,j} : Finset V), Z i k := (sum_pair u.ne).symm
  rw [t]
  refine sum_subset (show ({i,j} : Finset V) ⊆ G.neighborFinset x from
    fun k t => (G.mem_neighborFinset _ _).mpr (by
      rcases mem_insert.mp t with rfl|r
      · exact e
      rw [mem_singleton.mp r]
      exact f)) ?_
  intro k a b
  have d : k ≠ i ∧ k ≠ j := by simpa only [mem_insert,mem_singleton,not_or] using b
  have g : G.Adj x k := (G.mem_neighborFinset _ _).mp a
  exact squareSyzygy_form_off h p e g d.1.symm fun t =>
    d.2 (Diagonal.unique h e g t f u)

theorem squareSyzygy_form_mate (h : G.IsSRGWith 99 14 1 2)
    (p : Z ∈ (𝓝₁) x) (e : G.Adj x i) (f : G.Adj x j) (u : G.Adj i j) :
    Z i i = Z j j := by
  have a := squareSyzygy_form_pair h p e f u
  have b := squareSyzygy_form_pair h p f e u.symm
  rw [(show Z.IsSymm from p.1.1.1).apply i j] at b
  exact add_right_cancel (a.trans b.symm)

theorem squareSyzygy_form_kill (h : G.IsSRGWith 99 14 1 2)
    (p : Z ∈ (𝓝₁) x) (e : G.Adj x i) (d : Z i i = 0)
    (f : G.Adj x j) : Z i j = 0 := by
  by_cases u : i = j
  · exact u ▸ d
  by_cases v : G.Adj i j
  · simpa [d] using squareSyzygy_form_pair h p e f v
  exact squareSyzygy_form_off h p e f u v

end Conway99.Correspondence
