module

public import Conway99.SquareSyzygyFlatDimension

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
local notation "U" => modeImage G
local notation "N" => negativeImage G
local notation "D" => signs G
local notation "π₀" => signProjection G
local notation "𝓧" => squareSyzygyFields h univ

noncomputable def squareSyzygyRootTable (h : G.IsSRGWith 99 14 1 2) :
    ↥(squareSyzygyFields h univ) →ₗ[ℚ] Matrix V V ℚ where
  toFun Y i := (Y.val ⟨i,mem_univ i⟩).val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def squareSyzygyRootSigns (h : G.IsSRGWith 99 14 1 2) :=
  (signProjection G).comp (squareSyzygyRootTable h)

noncomputable def squareSyzygyRootTest (h : G.IsSRGWith 99 14 1 2) :=
  (squareSpace G ⊔ negativeImage G).mkQ.comp (squareSyzygyRootSigns h)

noncomputable def squareSyzygyRootNullity (h : G.IsSRGWith 99 14 1 2) :=
  finrank ℚ (LinearMap.ker (squareSyzygyRootTest h))

lemma squareSyzygy_root_test (Y : ↥(𝓧)) :
    Y ∈ LinearMap.ker (squareSyzygyRootTest h) ↔
      (π₀) (squareSyzygyRootTable h Y) ∈ (M) ⊔ (N) := by
  rw [squareSyzygyRootTest,LinearMap.mem_ker,LinearMap.comp_apply]
  exact Submodule.Quotient.mk_eq_zero _

lemma squareSyzygy_root_table_sum (Y : ↥(𝓧)) (i : V) :
    ∑ j, squareSyzygyRootTable h Y i j = 0 :=
  squareSyzygy_mixed_total h (Y.val ⟨i,mem_univ i⟩).property _

lemma squareSyzygy_root_table_col (Y : ↥(𝓧)) (j : V) :
    ∑ i, squareSyzygyRootTable h Y i j = squareSyzygyRootSum h univ Y j := by
  rw [← Finset.sum_attach]
  rfl

lemma squareSyzygy_root_table_diag (Y : ↥(𝓧)) (i : V) :
    squareSyzygyRootTable h Y i i = 0 :=
  (Y.val ⟨i,mem_univ i⟩).property.1.diag i

lemma squareSyzygy_root_table_edge (Y : ↥(𝓧)) (e : G.Adj i j) :
    squareSyzygyRootTable h Y i j = 0 :=
  (Y.val ⟨i,mem_univ i⟩).property.1.edge e

end Conway99.Correspondence
