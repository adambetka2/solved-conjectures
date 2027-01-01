module

public import Conway99.JointCount

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ} {f : V → ℚ}

def positiveLayer (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (-1/44 : ℚ) • (potential G ∘ₗ (projE G).mulVecLin ∘ₗ loads V ∘ₗ signProjection G)

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "T" => contact G
local notation "B" => potential G
local notation "H" => halfLaplacian G
local notation "Z" => doubleMove G
local notation "E" => projE G
local notation "F" => projF G
local notation "D" => negativeLayer G
local notation "R" => positiveLayer G
local notation "S" => starEdge G
local notation "O" => opposite G
local notation "ℓ" => loads V
local notation "e'" => endpoints V
local notation "c" => negativeColumn G
local notation "p" => positiveColumn G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma positive_apply (X : Matrix V V ℚ) : R X = (-1/44 : ℚ) • B (E *ᵥ ℓ (P X)) := rfl

lemma positive_signs (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : Opposed G (R X) :=
  (signs G).smul_mem _ (potential_signs h _)

lemma positive_factor (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : R (P X) = R X := by
  rw [positive_apply,positive_apply,(sign_proj h).map_id _ ((sign_proj h).map_mem _)]

lemma positive_zero (h : G.IsSRGWith 99 14 1 2) (q : Opposed G X) (t : ℓ X = 0) : R X = 0 := by
  rw [positive_apply,(sign_proj h).map_id _ q,t,mulVec_zero,map_zero,smul_zero]

lemma positive_mixed (h : G.IsSRGWith 99 14 1 2) (q : X ∈ squareSpace G) : R X = 0 := by
  refine positive_zero h q.1 ?_
  funext x
  rw [← loads_ones X x x,shift_centered h q.2.2,Matrix.zero_apply,Pi.zero_apply]

lemma positive_adjoint (h : G.IsSRGWith 99 14 1 2) (q : Opposed G X) (r : Opposed G Y) :
    (R X * Y).trace = (X * R Y).trace := by
  rw [positive_apply,positive_apply,(sign_proj h).map_id _ q,(sign_proj h).map_id _ r,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,trace_mul_comm X,potential_pair h r,
    potential_pair h q,dotProduct_comm (E *ᵥ ℓ X),dotProduct_mulVec,← mulVec_transpose,
    projE_transpose]

lemma positive_vector (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    A *ᵥ (E *ᵥ f) = (3 : ℚ) • E *ᵥ f := by
  rw [mulVec_mulVec,adjMatrix_mul_projE h,smul_mulVec]

lemma positive_half (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    H (E *ᵥ f) = (11/2 : ℚ) • E *ᵥ f := by
  rw [halfLaplacian,mulVecLin_apply,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,positive_vector h]
  module

lemma load_image (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    ℓ (B (E *ᵥ f)) = (-44 : ℚ) • E *ᵥ f := by
  have t : liftLoad G (B (E *ᵥ f)) = H (E *ᵥ f) := LinearMap.congr_fun (load_potential h) _
  rw [liftLoad_apply h (potential_signs h _),positive_half h] at t
  have r := row_inverse_right h
  have s := congrArg (fun q => (A - (11 : ℚ) • (1 : Matrix V V ℚ)) *ᵥ q) t
  have v : (A - (11 : ℚ) • (1 : Matrix V V ℚ)) * rowInverse G = 1 := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
    exact r
  simp only [mulVec_mulVec,v,one_mulVec,mulVec_smul] at s
  rw [s,← mulVec_mulVec,sub_mulVec,smul_mulVec,one_mulVec,positive_vector h]
  module

lemma positive_fixed (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    R (B (E *ᵥ f)) = B (E *ᵥ f) := by
  rw [positive_apply,(sign_proj h).map_id _ (potential_signs h _),load_image h,
    mulVec_smul,mulVec_mulVec,projE_mul_self h,map_smul,smul_smul]
  norm_num

lemma positive_id (h : G.IsSRGWith 99 14 1 2) : R ∘ₗ R = R := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply,positive_apply X,map_smul,positive_fixed h]

lemma positive_first (h : G.IsSRGWith 99 14 1 2) : tr R = 54 := by
  have t : (loads V ∘ₗ P) ∘ₗ (B ∘ₗ (projE G).mulVecLin) = (-44 : ℚ) • (projE G).mulVecLin := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply,mulVecLin_apply,LinearMap.smul_apply,
      (sign_proj h).map_id _ (potential_signs h _),load_image h]
  rw [positiveLayer,map_smul,← LinearMap.comp_assoc,LinearMap.trace_comp_comm',
    t,map_smul,Matrix.trace_mulVecLin_eq,trace_projE h,smul_eq_mul,smul_eq_mul]
  norm_num

lemma contact_positive (h : G.IsSRGWith 99 14 1 2) : T ∘ₗ R = (11/2 : ℚ) • R := by
  apply LinearMap.ext
  intro X
  have a := LinearMap.congr_fun (contact_potential h) (E *ᵥ ℓ (P X))
  rw [LinearMap.comp_apply,LinearMap.comp_apply,positive_half h,map_smul] at a
  rw [LinearMap.comp_apply,LinearMap.smul_apply,positive_apply,map_smul,a]
  module

lemma layers_apart (h : G.IsSRGWith 99 14 1 2) : R ∘ₗ D = 0 := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply,negative_apply,map_smul,positive_apply,
    (sign_proj h).map_id _ (potential_signs h _),load_negative h,mulVec_smul,mulVec_mulVec,
    projE_mul_projF h,zero_mulVec,smul_zero,map_zero,smul_zero,smul_zero]
  rfl

lemma positive_rayleigh (h : G.IsSRGWith 99 14 1 2) (e : A *ᵥ f = (3 : ℚ) • f)
    (l : ℓ (B f) = (-44 : ℚ) • f) :
    entryPair (B f) (A * B f * A) = 1518 * (f ⬝ᵥ f) + 9/4 * entryPair (S f) (O (S f)) := by
  have q := potential_signs h f
  have m (X Y : Matrix V V ℚ) : entryPair X (A * Y * A) = entryPair (A * X * A) Y := by
    rw [entry_right,entry_left,adjMatrix_transpose,Matrix.mul_assoc]
  have sq : entryPair (B f) (B f) = 176 * (f ⬝ᵥ f) := by
    rw [entry_trace q.symm,potential_pair h q,l,dotProduct_smul,smul_eq_mul]
    ring
  have a : entryPair (B f) (S f) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases r : G.Adj i j
    · rw [q.edge r,zero_mul]
    rw [starEdge,trim_off _ r,mul_zero]
  have d : entryPair (B f) (diagonal f) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases r : i = j
    · subst j; rw [q.diag,zero_mul]
    rw [diagonal_apply_ne _ r,mul_zero]
  have w : entryPair (B f) (A * diagonal f * A) = 88 * (f ⬝ᵥ f) := by
    have t := path_diagonal h f
    have s : entryPair (B f) (A * diagonal f * A) = entryPair (B f) (P (A * diagonal f * A)) := by
      rw [← sign_dual h,(sign_proj h).map_id _ q]
    rw [s,t,entry_smul_right,sq]
    ring
  have k : entryPair (B f) (e' f) = -(88 * (f ⬝ᵥ f)) := by
    rw [entry_comm,endpoint_loads _ q.symm,l,dotProduct_smul,smul_eq_mul]
    ring
  have g : entryPair (B f) (A * S f * A) =
      -(484/3) * (f ⬝ᵥ f) + 3/2 * entryPair (S f) (O (S f)) := by
    rw [m,entry_comm,eigen_potential h e]
    ring
  rw [eigen_sandwich h e,eigen_margin h e]
  simp only [entry_add_right,entry_smul_right,entry_sub_right,a,d,w,k,g,sq]
  ring

lemma layer_value (h : G.IsSRGWith 99 14 1 2) {K : Matrix V V ℚ} {q : V → V → ℚ} {r : ℚ}
    (t : ∀ M : (V → ℚ) →ₗ[ℚ] (V → ℚ),
      LinearMap.trace ℚ (V → ℚ) (K.mulVecLin ∘ₗ M) = ∑ x, q x ⬝ᵥ M (q x)) :
    tr ((r • (potential G ∘ₗ K.mulVecLin ∘ₗ loads V ∘ₗ signProjection G)) ∘ₗ Z) =
      -r/4 * ∑ x, entryPair (B (q x)) (A * B (q x) * A) := by
  have a : (r • (potential G ∘ₗ K.mulVecLin ∘ₗ loads V ∘ₗ signProjection G)) ∘ₗ Z =
      r • (potential G ∘ₗ (K.mulVecLin ∘ₗ loads V ∘ₗ Z)) := by
    apply LinearMap.ext
    intro X
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,(sign_proj h).map_id _ (double_signs h X)]
  have s (x : V) : entryPair (B (q x)) (A * B (q x) * A) =
      -4 * (q x ⬝ᵥ (loads V ∘ₗ Z ∘ₗ potential G) (q x)) := by
    have u := potential_signs h (q x)
    have v := double_signs h (B (q x))
    have w : entryPair (B (q x)) (A * B (q x) * A) = entryPair (B (q x)) (Z (B (q x))) := by
      rw [double_apply,(sign_proj h).map_id _ u,← sign_dual h,(sign_proj h).map_id _ u]
    rw [w,entry_trace u.symm,potential_pair h v]
    rfl
  rw [a,map_smul,LinearMap.trace_comp_comm',smul_eq_mul]
  change r * LinearMap.trace ℚ (V → ℚ) (K.mulVecLin ∘ₗ (loads V ∘ₗ Z ∘ₗ potential G)) = _
  rw [t]
  simp only [s,← mul_sum]
  ring

theorem positive_layer_trace (h : G.IsSRGWith 99 14 1 2) :
    tr (R ∘ₗ Z) = 945/2 + 3/308 * ((prismPairs G).card : ℚ) := by
  rw [positiveLayer,layer_value h (positive_trace h)]
  simp only [positive_rayleigh h (positive_eigen h _) (load_positive h _),sum_add_distrib,← mul_sum,
    positive_mass h,positive_opposite h]
  ring

theorem negative_layer_trace (h : G.IsSRGWith 99 14 1 2) :
    tr (D ∘ₗ Z) = -8008/5 - 1/315 * ((prismPairs G).card : ℚ) := by
  rw [negativeLayer,layer_value h (column_trace h)]
  simp only [potential_rayleigh h (column_eigen h _) (column_loads h _),sum_add_distrib,← mul_sum,
    column_mass h,negative_opposite h]
  ring

end Conway99.Correspondence
