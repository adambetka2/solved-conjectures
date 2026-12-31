module

public import Conway99.SquareSyzygyNegativeEdge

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
local notation "𝓝₂" => squareSyzygyEdgeZero G

def squareSyzygyTripleZero (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :=
  squareSyzygyEdgeZero G x y ⊓ LinearMap.ker (squareSyzygyFormRow z)

local notation "𝓝₃" => squareSyzygyTripleZero G

theorem squareSyzygy_form_triple_iff : Z ∈ (𝓝₃) x y z ↔
    Z ∈ (𝓝₀) ∧ (∀ j, Z x j = 0) ∧ (∀ j, Z y j = 0) ∧ (∀ j, Z z j = 0) := by
  rw [squareSyzygyTripleZero,Submodule.mem_inf,LinearMap.mem_ker,funext_iff,
    squareSyzygy_form_edge_iff,squareSyzygy_form_zero,squareSyzygy_form_zero]
  change (((Z ∈ (𝓝₀) ∧ ∀ j, Z x j = 0) ∧ (Z ∈ (𝓝₀) ∧ ∀ j, Z y j = 0)) ∧ ∀ j, Z z j = 0) ↔ _
  tauto

lemma squareSyzygy_form_tip (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (f : G.Adj x z) (u : G.Adj y z)
    (p : Z ∈ (𝓝₂) x y) : Z z z = 0 := by
  obtain ⟨a,b⟩ := squareSyzygy_form_edge_iff.mp p
  rw [← squareSyzygy_form_mate h a e f u]
  exact (squareSyzygy_form_zero.mp b).2 y

theorem squareSyzygy_form_third (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (f : G.Adj x z) (u : G.Adj y z) :
    finrank ℚ (((𝓝₂) x y).map ((𝓡) z)) ≤ 19 := by
  have b : ((𝓝₂) x y).map ((𝓡) z) ≤
      (𝓕) ⊓ LinearMap.ker (pairCutPointEval (neighborModeSites G x y)) := by
    rintro _ ⟨Z,d,rfl⟩
    obtain ⟨a,c⟩ := squareSyzygy_form_edge_iff.mp d
    refine ⟨squareSyzygy_form_mode a.1 z,LinearMap.mem_ker.mpr ?_⟩
    funext j
    have q := squareSyzygy_form_tip h e f u d
    rcases (neighborMode_mem_sites.mp j.property).1 with l|l
    · exact squareSyzygy_form_kill h a f q l
    exact squareSyzygy_form_kill h c u q l
  exact (Submodule.finrank_mono b).trans_eq (neighborMode_site_kernel h e).2

theorem squareSyzygy_form_triangle (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (f : G.Adj x z) (u : G.Adj y z) :
    finrank ℚ (negativeTests G) ≤ 93 + finrank ℚ ((𝓝₃) x y z) := by
  have b := squareSyzygy_form_second h e
  have a := squareSyzygy_form_third h e f u
  have t := restrict_rank ((𝓝₂) x y) ((𝓡) z)
  unfold squareSyzygyTripleZero
  omega

theorem squareSyzygy_form_path (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (f : G.Adj x z) :
    finrank ℚ (negativeTests G) ≤ 105 + finrank ℚ ((𝓝₃) x y z) := by
  have b := squareSyzygy_form_second h e
  have a := squareSyzygy_form_edge h f
  have v := restrict_rank ((𝓝₁) x) ((𝓡) z)
  have t := restrict_rank ((𝓝₂) x y) ((𝓡) z)
  have c := Submodule.finrank_mono (Submodule.map_mono (f:=(𝓡) z)
    (show (𝓝₂) x y ≤ (𝓝₁) x from inf_le_left))
  change _ + finrank ℚ ((𝓝₂) x z) = _ at v
  unfold squareSyzygyTripleZero
  omega

end Conway99.Correspondence
