module

public import Conway99.NortonRows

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

lemma norton_schur_diagonal (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (t : ℚ) (i : V) :
    2 * L t X i i = (13 + 2 * t) * (2 * t - 15) * X i i := by
  have v : (A).col i = (A).row i := funext fun k =>
    (show (A).IsSymm from TriangleForest.adjMatrix_transpose).apply i k
  have e (b : V → ℚ) : F (B X) ((A).col i) b = 3 * F (B X) (δ i) b := by
    have e' : F (B X) ((A).col i) b = F (A * B X) (δ i) b := by
      rw [v,pairCut_unit,← Matrix.mulVec_mulVec]
      rfl
    rw [e',norton_left h m,pairCutForm,Matrix.smul_mulVec,dotProduct_smul,
      smul_eq_mul]
    rfl
  have f : F (B X) (δ i) ((A).col i) = -4 * B X i i := by
    rw [pairCut_unit]
    exact congrArg (fun Z => Z i i) (norton_right h m)
  have g (a b : V → ℚ) (c d : ℚ) :
      F (B X) (c • a + d • b) (c • a + d • b) =
      c * (c * F (B X) a a + d * F (B X) a b) +
      d * (c * F (B X) b a + d * F (B X) b b) := by
    simp only [pairCutForm,Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,
      add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul]
    ring
  rw [norton_mask_row h m,norton_row_self,g,e,e,f,pairCut_basis,← norton_diagonal m]
  ring

lemma norton_schur_edge (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (d : ∀ i, X i i = 0) (e : G.Adj i j)
    (a : G.Adj i k) (b : G.Adj j k) (t : ℚ) :
    L t X i j = (t + 2) * ((t + 2) * X i j + 4 * (X i k + X j k)) := by
  rw [← mul_right_inj' (show (2 : ℚ) ≠ 0 by norm_num),norton_mask_form h m,norton_row_edge h e a b]
  have s : X.IsSymm := m.1
  simp only [pairCutForm,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_single_one,
    add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul,
    single_dotProduct,Matrix.col_apply,d,s.apply i j,s.apply i k,s.apply j k]
  ring

lemma norton_schur_far (h : G.IsSRGWith 99 14 1 2) (m : X ∈ mixed G)
    (d : ∀ i, X i i = 0) (e : ∀ ⦃i j⦄, G.Adj i j → X i j = 0)
    (q : circuit G i u j v) (t : ℚ) :
    L t X i j = t ^ 2 * X i j + 16 * X u v := by
  rw [← mul_right_inj' (show (2 : ℚ) ≠ 0 by norm_num),norton_mask_form h m,norton_row_far h q]
  have s : X.IsSymm := m.1
  obtain ⟨-, -, a,b,c,f⟩ := q
  simp only [pairCutForm,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_single_one,
    add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul,
    single_dotProduct,Matrix.col_apply,d,s.apply i j,s.apply u v,e a,e b,e c,e f,
    e a.symm,e b.symm,e c.symm,e f.symm]
  ring

end Conway99.Correspondence
