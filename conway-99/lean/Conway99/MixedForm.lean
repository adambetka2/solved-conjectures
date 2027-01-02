module

public import Conway99.EqualSquares
public import Conway99.RunTotal

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v i j z : V}

local notation "A" => G.adjMatrix ℚ
local notation "ℓ" => loads V

def loadForm (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (3/8 : ℚ) • G.adjMatrix ℚ - (1/2 : ℚ) • (1 : Matrix V V ℚ) - (1/36 : ℚ) • onesMatrix V

def mixedImage (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  (25 : ℚ) • LinearMap.id - shift G - (2 : ℚ) • sandwich G +
    endpoints V ∘ₗ (loadForm G).mulVecLin ∘ₗ loads V

def mixedForm (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X Y : Matrix V V ℚ) : ℚ :=
  entryPair X (mixedImage G Y)

def squareMark (x u y v : V) : Matrix V V ℚ :=
  Matrix.single x y 1 + Matrix.single y x 1 + Matrix.single u v 1 + Matrix.single v u 1

def faceMark (i j z : V) : Matrix V V ℚ :=
  Matrix.single i j 1 + Matrix.single j i 1 + Matrix.single i z 1 + Matrix.single z i 1 +
    Matrix.single j z 1 + Matrix.single z j 1

def tipMark (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : Matrix V V ℚ :=
  Matrix.of fun i j => G.adjMatrix ℚ i j *
    ((if i = x then 1 else 0) + (if j = x then 1 else 0) + G.adjMatrix ℚ x i * G.adjMatrix ℚ x j)

def tipCount (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℚ :=
  (∑ i, ∑ j, G.adjMatrix ℚ x i * G.adjMatrix ℚ x j * G.adjMatrix ℚ i j * hubCount G i j y) / 2

def faceCount (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j z x : V) : ℚ :=
  hubCount G i j x + hubCount G i z x + hubCount G j z x

lemma mixed_image_apply (Y : Matrix V V ℚ) : mixedImage G Y =
    (24 : ℚ) • Y - (A * Y + Y * A) - (2 : ℚ) • (A * Y * A) + endpoints V (loadForm G *ᵥ ℓ Y) := by
  change (25 : ℚ) • Y - (A * Y + Y * A + Y) - (2 : ℚ) • sandwich G Y +
    endpoints V (loadForm G *ᵥ ℓ Y) = _
  rw [sandwich_apply]
  module

lemma mixed_form_add (X Y W : Matrix V V ℚ) :
    mixedForm G (X + Y) W = mixedForm G X W + mixedForm G Y W := entry_add _ _ _

lemma mixed_form_add_right (X Y W : Matrix V V ℚ) :
    mixedForm G W (X + Y) = mixedForm G W X + mixedForm G W Y := by
  rw [mixedForm,map_add,entry_add_right]; rfl

lemma mixed_form_smul (c : ℚ) (X Y : Matrix V V ℚ) : mixedForm G (c • X) Y = c * mixedForm G X Y :=
  entry_smul _ _ _

lemma mixed_form_smul_right (c : ℚ) (X Y : Matrix V V ℚ) :
    mixedForm G X (c • Y) = c * mixedForm G X Y := by
  rw [mixedForm,map_smul,entry_smul_right]; rfl

lemma mixed_form_value (p : X.IsSymm) (Y : Matrix V V ℚ) : mixedForm G X Y =
    24 * entryPair X Y - entryPair X (A * Y + Y * A) - 2 * entryPair X (A * Y * A) +
      2 * ((loadForm G *ᵥ ℓ Y) ⬝ᵥ ℓ X) := by
  rw [mixedForm,mixed_image_apply,entry_add_right,entry_sub_right,entry_sub_right,entry_smul_right,
    entry_smul_right,entry_comm X (endpoints V _),endpoint_loads _ p]

omit [Fintype V] in
lemma mixed_load_transpose [Fintype V] : (loadForm G)ᵀ = loadForm G := by
  have o : (onesMatrix V)ᵀ = onesMatrix V := rfl
  rw [loadForm,transpose_sub,transpose_sub,transpose_smul,transpose_smul,transpose_smul,
    transpose_one,o,_root_.SimpleGraph.transpose_adjMatrix]

lemma mixed_load_apply (f : V → ℚ) (x : V) :
    (loadForm G *ᵥ f) x = 3/8 * (A *ᵥ f) x - f x / 2 - (∑ i, f i) / 36 := by
  have o : (onesMatrix V *ᵥ f) x = ∑ i, f i := by
    change (∑ j, onesMatrix V x j * f j) = _
    exact sum_congr rfl fun j _ => one_mul _
  rw [loadForm,sub_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
  change 3/8 * (A *ᵥ f) x - 1/2 * f x - 1/36 * (onesMatrix V *ᵥ f) x = _
  rw [o]
  ring

omit [Fintype V] in
lemma square_mark_symm (x u y v : V) : (squareMark x u y v).IsSymm := by
  unfold Matrix.IsSymm squareMark
  simp only [transpose_add,transpose_single]
  abel

omit [Fintype V] in
lemma face_mark_symm (i j z : V) : (faceMark i j z).IsSymm := by
  unfold Matrix.IsSymm faceMark
  simp only [transpose_add,transpose_single]
  abel

omit [Fintype V] in
lemma tip_mark_symm (x : V) : (tipMark G x).IsSymm := by
  ext i j
  change A j i * ((if j = x then 1 else 0) + (if i = x then 1 else 0) + A x j * A x i) =
    A i j * ((if i = x then 1 else 0) + (if j = x then 1 else 0) + A x i * A x j)
  rw [show A j i = A i j by simp only [_root_.SimpleGraph.adjMatrix_apply,G.adj_comm]]
  ring

lemma square_mark_form (x u y v : V) (Y : Matrix V V ℚ) : mixedForm G (squareMark x u y v) Y =
    mixedImage G Y x y + mixedImage G Y y x + mixedImage G Y u v + mixedImage G Y v u := by
  simp only [mixedForm,squareMark,entry_add,entry_single]

lemma face_mark_form (i j z : V) (Y : Matrix V V ℚ) : mixedForm G (faceMark i j z) Y =
    mixedImage G Y i j + mixedImage G Y j i + mixedImage G Y i z + mixedImage G Y z i +
      mixedImage G Y j z + mixedImage G Y z j := by
  simp only [mixedForm,faceMark,entry_add,entry_single]

end Conway99.Correspondence
