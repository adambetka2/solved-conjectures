module

public import Conway99.SquareSyzygyRootTable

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

omit [DecidableEq V] in
lemma squareSyzygy_array_zero (v : ∑ i, ∑ j, X i j * X i j = 0) : X = 0 := by
  let w : V × V → ℚ := fun z => X z.1 z.2
  have e : w ⬝ᵥ w = 0 := by
    rw [dotProduct,Fintype.sum_prod_type]
    exact v
  have m := TriangleForest.eq_zero_of_dotProduct_self_eq_zero e
  ext i j
  exact congrFun m (i,j)

lemma squareSyzygy_mode_disjoint (h : G.IsSRGWith 99 14 1 2) :
    (M) ⊓ (U) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro X ⟨m,u⟩
  have a : (π₀) X ∈ (M) := by rw [(sign_proj h).map_id X m.1]; exact m
  exact squareSyzygy_array_zero ((squareSyzygy_signed_iff h X).mp a X u)

lemma squareSyzygy_negative_disjoint (h : G.IsSRGWith 99 14 1 2) :
    (M) ⊓ (N) = ⊥ :=
  eq_bot_iff.mpr ((inf_le_inf_left _ (show (N) ≤ (U) from le_sup_right)).trans
    (squareSyzygy_mode_disjoint h).le)

lemma squareSyzygy_negative_sup (h : G.IsSRGWith 99 14 1 2) :
    (M) ⊔ (N) ≤ (D) := by
  refine sup_le inf_le_left ?_
  rintro _ ⟨Y,_,rfl⟩
  exact (sign_proj h).map_mem Y

theorem squareSyzygy_root_quotient (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ ((D).map ((M) ⊔ (N)).mkQ) + finrank ℚ (M) =
      1090 + finrank ℚ (negativeTests G) := by
  have r := restrict_rank (D) ((M) ⊔ (N)).mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (squareSyzygy_negative_sup h),signs_dimension h] at r
  have f := Submodule.finrank_sup_add_finrank_inf_eq (M) (N)
  rw [squareSyzygy_negative_disjoint h,finrank_bot] at f
  have a := negative_rank h
  omega

theorem squareSyzygy_root_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (LinearMap.range (squareSyzygyRootTest h)) + finrank ℚ (M) ≤
      1090 + finrank ℚ (negativeTests G) := by
  rw [← squareSyzygy_root_quotient h]
  apply Nat.add_le_add_right
  apply Submodule.finrank_mono
  rintro _ ⟨Y,rfl⟩
  exact ⟨_,(sign_proj h).map_mem (squareSyzygyRootTable h Y),rfl⟩

end Conway99.Correspondence
