module

public import Conway99.NortonTriangle

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l u v : V} {X Y W : Matrix V V ℚ} {a b c d : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "R" => pairCutFrame G
local notation "δ" => (fun i : V => (Pi.single i (1 : ℚ) : V → ℚ))
local notation "F" => pairCutForm
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G
local notation "H" => pairCutPair
local notation "Z₀" => pairCutProbe G

local notation "B" => nortonBlock G
local notation "M" => nortonMask G
local notation "L" => nortonSchur G
local notation "w" => nortonRow G

variable {t r s : ℚ}

local notation "P" => edgeHalf G
local notation "S" => shift G

lemma norton_sides (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (d : ∀ i, X i i = 0) (q : circuit G i u j v) (t : ℚ) :
    L t X i j = t ^ 2 * X i j + 16 * X u v + 4 * t * S (P X) i j := by
  rw [← mul_right_inj' (show (2 : ℚ) ≠ 0 by norm_num),norton_mask_form h m,norton_row_far h q,
    shift_square h (half_close X) q]
  have s : X.IsSymm := m.1
  obtain ⟨-, -, a,b,c,f⟩ := q
  rw [norton_edge_projection s a,norton_edge_projection s b,norton_edge_projection s c,
    norton_edge_projection s f]
  simp only [pairCutForm,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_single_one,
    add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul,
    single_dotProduct,Matrix.col_apply,d]
  rw [s.apply i j,s.apply u v,s.apply i u,s.apply u j,s.apply j v,s.apply v i]
  ring

lemma norton_sides_rotate (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v) :
    S (P X) u v = S (P X) i j := by
  rw [shift_square h (half_close X) q.rot,shift_square h (half_close X) q]
  ring

lemma norton_sides_zero (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (p : L t X = 0) (n : t ^ 2 ≠ 16) (q : circuit G i u j v) :
    (t ^ 2 + 16) * X i j + 4 * t * S (P X) i j = 0 := by
  have d := norton_zero_diagonal h m p
  have a := norton_sides h m d q t
  have b := norton_sides h m d q.rot t
  rw [p,Matrix.zero_apply] at a
  rw [p,Matrix.zero_apply,(show X.IsSymm from m.1).apply i j,
    norton_sides_rotate h q] at b
  have e : X i j - X u v = 0 :=
    (mul_eq_zero.mp (show (t ^ 2 - 16) * (X i j - X u v) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr n)
  linarith

lemma norton_sides_pair (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (p : L t X = 0) (n : t ^ 2 ≠ 16) :
    (t ^ 2 + 16) * H (X - P X) (X - P X) =
    4 * t * H (P X) (S (P X)) := by
  have z : H (X - P X) ((t ^ 2 + 16) • (X - P X) + (4 * t) • S (P X)) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases e : G.Adj i j
    · rw [Matrix.sub_apply,norton_edge_projection m.1 e,sub_self,zero_mul]
    by_cases a : i = j
    · subst j
      rw [Matrix.sub_apply,norton_zero_diagonal h m p,half_diag,sub_self,zero_mul]
    obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨a,e⟩)
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.sub_apply,half_off _ e,
      sub_zero,smul_eq_mul,smul_eq_mul,norton_sides_zero h m p n q,mul_zero]
  have u : H (X - P X) (S (P X)) = -H (P X) (S (P X)) := by
    have e : H (X - P X + P X) (S (P X)) = 0 := by
      rw [sub_add_cancel,← norton_shift_pair (G := G),show S X = 0 from m.2]
      simp [pairCutPair]
    rw [(pairCut_pair_add _ _ _).1] at e
    exact eq_neg_of_add_eq_zero_left e
  rw [(pairCut_pair_add _ _ _).2,(pairCut_pair_smul _ _ _).2,
    (pairCut_pair_smul _ _ _).2,u] at z
  linarith

end Conway99.Correspondence
