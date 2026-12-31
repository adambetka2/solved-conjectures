module

public import Conway99.SquareSyzygyRootBalance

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
lemma squareSyzygy_row_modes (u : X * (A) = (3:ℚ) • X)
    (v : Y * (A) = (-4:ℚ) • Y) (i : V) :
    ∑ j, Y i j * X i j = 0 := by
  have a : Y i ᵥ* (A) = (-4:ℚ) • Y i := congrArg (fun Z : Matrix V V ℚ => Z i) v
  have b : X i ᵥ* (A) = (3:ℚ) • X i := congrArg (fun Z : Matrix V V ℚ => Z i) u
  have c := dotProduct_mulVec (Y i) (A) (X i)
  rw [← mulVec_transpose,TriangleForest.adjMatrix_transpose] at b
  rw [b,a,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul] at c
  change Y i ⬝ᵥ X i = 0
  linarith

lemma squareSyzygy_pure_mode (h : G.IsSRGWith 99 14 1 2)
    (p : Opposed G X) (v : X * (A) = (3:ℚ) • X) : X ∈ (U) := by
  have m : X ∈ farMode G 3 := far_mode_iff.mpr ⟨p.symm,p.diag,fun _ _ e => p.edge e,v⟩
  exact Submodule.mem_sup_left ⟨X,m,(sign_proj h).map_id X p⟩

theorem squareSyzygy_pure_negative (h : G.IsSRGWith 99 14 1 2)
    (p : Opposed G X) (v : X * (A) = (3:ℚ) • X) (m : X ∈ (N)) : X = 0 := by
  obtain ⟨Y,b,e⟩ := m
  have w : (π₀) (Y - X) ∈ (M) := by
    rw [map_sub,e,(sign_proj h).map_id X p,sub_self]
    exact Submodule.zero_mem _
  have s := (squareSyzygy_signed_iff h (Y - X)).mp w X (squareSyzygy_pure_mode h p v)
  have f : ∑ i, ∑ j, Y i j * X i j = 0 :=
    sum_eq_zero fun i _ => squareSyzygy_row_modes v (negative_iff_block.mp b).2 i
  simp only [Matrix.sub_apply,sub_mul,sum_sub_distrib,f,zero_sub,neg_eq_zero] at s
  exact squareSyzygy_array_zero s

theorem squareSyzygy_pure_root (h : G.IsSRGWith 99 14 1 2)
    (p : Opposed G X) (v : X * (A) = (3:ℚ) • X)
    (u : (π₀) X ∈ (M) ⊔ (N)) : X = 0 := by
  rw [(sign_proj h).map_id X p] at u
  obtain ⟨Y,y,Z,z,e⟩ := Submodule.mem_sup.mp u
  have c : Y ∈ (M) ⊓ (U) := by
    refine ⟨y,?_⟩
    rw [show Y = X - Z by rw [← e,add_sub_cancel_right]]
    exact Submodule.sub_mem _ (squareSyzygy_pure_mode h p v) (Submodule.mem_sup_right z)
  rw [squareSyzygy_mode_disjoint h,Submodule.mem_bot] at c
  rw [c,zero_add] at e
  exact squareSyzygy_pure_negative h p v (e ▸ z)

end Conway99.Correspondence
