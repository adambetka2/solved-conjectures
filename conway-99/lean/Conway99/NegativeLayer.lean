module

public import Conway99.SkewLoad

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

def negativeLayer (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (-1/135 : ℚ) • (potential G ∘ₗ (projF G).mulVecLin ∘ₗ loads V ∘ₗ signProjection G)

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G
local notation "U" => reduced G
local notation "B" => potential G
local notation "H" => halfLaplacian G
local notation "d" => impulse x y u v
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

local notation "Z" => doubleMove G
local notation "F" => projF G
local notation "D" => negativeLayer G

lemma negative_apply (X : Matrix V V ℚ) :
    D X = (-1/135 : ℚ) • B (F *ᵥ loads V (P X)) := rfl

lemma negative_signs (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    Opposed G (D X) := (signs G).smul_mem _ (potential_signs h _)

lemma negative_factor (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : D (P X) = D X := by
  rw [negative_apply,negative_apply,(sign_proj h).map_id _ ((sign_proj h).map_mem _)]

lemma negative_mixed (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareSpace G) :
    D X = 0 := by
  have t : loads V X = 0 := by
    funext x
    rw [← loads_ones X x x,shift_centered h p.2.2,Matrix.zero_apply,Pi.zero_apply]
  rw [negative_apply,(sign_proj h).map_id _ p.1,t,mulVec_zero,map_zero,smul_zero]

lemma negative_adjoint (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) (q : Opposed G Y) :
    (D X * Y).trace = (X * D Y).trace := by
  rw [negative_apply,negative_apply,(sign_proj h).map_id _ p,(sign_proj h).map_id _ q,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,trace_mul_comm X,potential_pair h q,
    potential_pair h p,dotProduct_comm (F *ᵥ loads V X),dotProduct_mulVec,← mulVec_transpose,
    projF_transpose]

lemma negative_half (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    H (F *ᵥ f) = (9 : ℚ) • F *ᵥ f := by
  rw [halfLaplacian,mulVecLin_apply,mulVec_mulVec,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,adjMatrix_mul_projF h,smul_smul,← sub_smul,smul_mulVec]
  norm_num

lemma load_negative (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    loads V (B (F *ᵥ f)) = (-135 : ℚ) • F *ᵥ f := by
  have t : liftLoad G (B (F *ᵥ f)) = H (F *ᵥ f) := LinearMap.congr_fun (load_potential h) _
  rw [liftLoad_apply h (potential_signs h _),negative_half h] at t
  have r : A * rowInverse G - (11 : ℚ) • rowInverse G = 1 := by
    have e := congrArg transpose (row_inverse h)
    have s : (rowInverse G)ᵀ = rowInverse G := by
      simp only [rowInverse,transpose_sub,transpose_smul,projOne_transpose,
        projE_transpose,projF_transpose]
    rw [transpose_sub,transpose_mul,s,adjMatrix_transpose,transpose_smul,s,transpose_one] at e
    exact e
  have w := congrArg (fun g => A *ᵥ g - (11 : ℚ) • g) t
  rw [mulVec_mulVec,← smul_mulVec,← sub_mulVec,r,one_mulVec,mulVec_smul,mulVec_mulVec,
    adjMatrix_mul_projF h,smul_mulVec,smul_smul,smul_smul,← sub_smul] at w
  norm_num at w ⊢
  exact w

lemma negative_fixed (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    D (B (F *ᵥ f)) = B (F *ᵥ f) := by
  rw [negative_apply,(sign_proj h).map_id _ (potential_signs h _),load_negative h,
    mulVec_smul,mulVec_mulVec,projF_mul_self h,map_smul,smul_smul]
  norm_num

lemma negative_id (h : G.IsSRGWith 99 14 1 2) : D ∘ₗ D = D := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply,negative_apply X,map_smul,negative_fixed h]

lemma negative_trace (h : G.IsSRGWith 99 14 1 2) : tr D = 44 := by
  have t : (loads V ∘ₗ P) ∘ₗ (B ∘ₗ (projF G).mulVecLin) = (-135 : ℚ) • (projF G).mulVecLin := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply,mulVecLin_apply,LinearMap.smul_apply,
      (sign_proj h).map_id _ (potential_signs h _),load_negative h]
  rw [negativeLayer,map_smul,← LinearMap.comp_assoc,LinearMap.trace_comp_comm',
    t,map_smul,Matrix.trace_mulVecLin_eq,trace_projF h,smul_eq_mul,smul_eq_mul]
  norm_num

lemma negative_rayleigh (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    (B (F *ᵥ f) * Z (B (F *ᵥ f))).trace ≤
      (-769/22) * (B (F *ᵥ f) * B (F *ᵥ f)).trace := by
  apply double_potential_bound h (potential_signs h _)
  · rw [load_negative h,mulVec_smul,mulVec_mulVec,adjMatrix_mul_projF h,smul_mulVec,smul_comm]
  · have t : T (B (F *ᵥ f)) = B (H (F *ᵥ f)) := LinearMap.congr_fun (contact_potential h) _
    rw [t,negative_half h,map_smul]
  · rw [potential_pair h (potential_signs h _),load_negative h,smul_dotProduct,smul_eq_mul]
    ring

lemma negative_range (p : X ∈ LinearMap.range D) :
    ∃ f : V → ℚ, X = B (F *ᵥ f) := by
  obtain ⟨Y,rfl⟩ := p
  refine ⟨(-1/135 : ℚ) • loads V (P Y),?_⟩
  rw [negative_apply,mulVec_smul,map_smul]

lemma negative_proj (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.IsProj (LinearMap.range D) D := by
  constructor
  · intro X
    exact ⟨_,rfl⟩
  intro X p
  obtain ⟨f,rfl⟩ := negative_range p
  exact negative_fixed h _

theorem negative_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (LinearMap.range D) = 44 := by
  have t := (negative_proj h).trace
  rw [negative_trace h] at t
  exact_mod_cast t.symm

end Conway99.Correspondence
