module

public import Conway99.StarBound

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j : V} {X Y K : Matrix V V ℚ} {f : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "B" => potential G
local notation "E" => projE G
local notation "F" => projF G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "S" => starEdge G
local notation "ℓ" => loads V
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def loadTest (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (K : Matrix V V ℚ) :
    Module.End ℚ (Matrix V V ℚ) :=
  trim G ∘ₗ endpoints V ∘ₗ K.mulVecLin ∘ₗ loads V ∘ₗ signProjection G

local notation "N" => loadTest G

lemma load_dual (h : G.IsSRGWith 99 14 1 2) (k : Kᵀ = K) :
    dualMap (N K) = (-1/2 : ℚ) • (potential G ∘ₗ (K.mulVecLin ∘ₗ loads V ∘ₗ trim G)) := by
  refine dual_unique fun X Y => ?_
  have q := (sign_proj h).map_mem X
  change entryPair (Q (endpoints V (K *ᵥ ℓ (P X)))) Y =
    entryPair X ((-1/2 : ℚ) • B (K *ᵥ ℓ (Q Y)))
  have b := potential_signs h (K *ᵥ ℓ (Q Y))
  have s : (K *ᵥ ℓ (P X)) ⬝ᵥ ℓ (Q Y) = (K *ᵥ ℓ (Q Y)) ⬝ᵥ ℓ (P X) := by
    rw [dotProduct_comm (K *ᵥ ℓ (P X)),dotProduct_mulVec,← mulVec_transpose,k]
  rw [trim_pair,endpoint_loads _ (trim_symm Y),entry_smul_right,s]
  have t : entryPair X (B (K *ᵥ ℓ (Q Y))) = -4 * ((K *ᵥ ℓ (Q Y)) ⬝ᵥ ℓ (P X)) := by
    rw [← potential_pair h q,← entry_trace b.symm,entry_comm _ (P X),sign_dual h,
      (sign_proj h).map_id _ b]
  rw [t]
  ring

lemma load_pair (h : G.IsSRGWith 99 14 1 2) (k : Kᵀ = K) {q : V → V → ℚ}
    (t : ∀ M : (V → ℚ) →ₗ[ℚ] (V → ℚ),
      LinearMap.trace ℚ (V → ℚ) (K.mulVecLin ∘ₗ M) = ∑ x, q x ⬝ᵥ M (q x))
    (R : Module.End ℚ (Matrix V V ℚ)) :
    tr (dualMap (N K) ∘ₗ R) = -1/4 * ∑ x, entryPair (S (q x)) (R (B (q x))) := by
  have a : dualMap (N K) ∘ₗ R = (-1/2 : ℚ) • (potential G ∘ₗ (K.mulVecLin ∘ₗ
      (loads V ∘ₗ trim G ∘ₗ R))) := by
    rw [load_dual h k,LinearMap.smul_comp]
    rfl
  have r : LinearMap.trace ℚ (V → ℚ) ((K.mulVecLin ∘ₗ (loads V ∘ₗ trim G ∘ₗ R)) ∘ₗ
      potential G) = LinearMap.trace ℚ (V → ℚ) (K.mulVecLin ∘ₗ
        (loads V ∘ₗ trim G ∘ₗ R ∘ₗ potential G)) := rfl
  have s (f : V → ℚ) : f ⬝ᵥ (loads V ∘ₗ trim G ∘ₗ R ∘ₗ potential G) f =
      entryPair (S f) (R (B f)) / 2 := star_ray f _
  rw [a,map_smul,LinearMap.trace_comp_comm',r,t,smul_eq_mul]
  simp only [s,← sum_div]
  ring

lemma load_entries (N' R : Module.End ℚ (Matrix V V ℚ)) :
    tr (dualMap N' ∘ₗ R) = ∑ i, ∑ j, entryPair (N' (Matrix.single i j 1)) (R (Matrix.single i j
        1)) := by
  rw [trace_entries]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [dual_pair,entry_single]
  rfl

lemma near_split (h : G.IsSRGWith 99 14 1 2) (z : (∑ i, f i) = 0) :
    A *ᵥ f = (3 : ℚ) • E *ᵥ f - (4 : ℚ) • F *ᵥ f := by
  have o : projOne V *ᵥ f = 0 := by
    funext i
    rw [projOne,smul_mulVec,Pi.smul_apply,mulVec,dotProduct]
    simp only [onesMatrix,Matrix.of_apply,one_mul,z,smul_zero,Pi.zero_apply]
  have e := congrArg (fun M => A *ᵥ (M *ᵥ f)) (projOne_add_projE_add_projF (G := G))
  simp only [add_mulVec,o,zero_add,one_mulVec,mulVec_add,mulVec_mulVec,adjMatrix_mul_projE h,
    adjMatrix_mul_projF h,smul_mulVec] at e
  rw [← e]
  module

lemma near_sum (h : G.IsSRGWith 99 14 1 2) :
    (∑ i, ∑ j, 2 * ((A *ᵥ ℓ (P (Matrix.single i j 1))) ⬝ᵥ
      ℓ (Q (A * P (Matrix.single i j 1) * A)))) = 47124 - 2 * ((prismPairs G).card : ℚ) := by
  let R : Module.End ℚ (Matrix V V ℚ) := sandwich G ∘ₗ signProjection G
  have r (f : V → ℚ) : R (B f) = A * B f * A := by
    change sandwich G (P (B f)) = _
    rw [(sign_proj h).map_id _ (potential_signs h _),sandwich_apply]
  have a := load_pair h projE_transpose (positive_trace h) R
  have b := load_pair h projF_transpose (column_trace h) R
  simp only [r,layers_second h] at a
  simp only [r,layers_first h] at b
  rw [load_entries] at a b
  have v (K X : Matrix V V ℚ) : entryPair (N K X) (R X) =
      2 * ((K *ᵥ ℓ (P X)) ⬝ᵥ ℓ (Q (A * P X * A))) := by
    change entryPair (Q (endpoints V (K *ᵥ ℓ (P X)))) (sandwich G (P X)) = _
    rw [trim_pair,endpoint_loads _ (trim_symm _),sandwich_apply]
  simp only [v] at a b
  have z (X : Matrix V V ℚ) : (∑ i, ℓ (P X) i) = 0 := by
    have q := (sign_proj h).map_mem X
    have t := potential_pair h q (f := 1)
    have o : B (1 : V → ℚ) = 0 := by
      ext i j
      by_cases m : j ∈ Diagonal.across G i
      · obtain ⟨u,v,w⟩ := circuit_of_across h m
        rw [potential_apply,Matrix.smul_apply,sign_circuit h _ w]
        simp [endpoints]
      · exact (potential_signs h _).out m
    rw [o,Matrix.zero_mul,trace_zero,one_dotProduct] at t
    linarith only [t]
  have s (i j : V) : 2 * ((A *ᵥ ℓ (P (Matrix.single i j 1))) ⬝ᵥ
      ℓ (Q (A * P (Matrix.single i j 1) * A))) =
      3 * (2 * ((E *ᵥ ℓ (P (Matrix.single i j 1))) ⬝ᵥ ℓ (Q (A * P (Matrix.single i j 1) * A)))) -
      4 * (2 * ((F *ᵥ ℓ (P (Matrix.single i j 1))) ⬝ᵥ ℓ (Q (A * P (Matrix.single i j 1) * A)))) :=
          by
    rw [near_split h (z _),sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    ring
  simp only [s,sum_sub_distrib,← mul_sum] at a b ⊢
  linarith only [a,b]

theorem star_bound (h : G.IsSRGWith 99 14 1 2) :
    7126 - 76/99 * ((prismPairs G).card : ℚ) ≤
      entryNorm (starPart G ∘ₗ sandwich G ∘ₗ signProjection G) := by
  have t (x y : V) : 38/99 * (2 * ((A *ᵥ ℓ (P (Matrix.single x y 1))) ⬝ᵥ
      ℓ (Q (A * P (Matrix.single x y 1) * A)))) -
        (if y ∈ Diagonal.across G x then (29/22 : ℚ) else 0) ≤
      entryPair ((starPart G ∘ₗ sandwich G ∘ₗ signProjection G) (Matrix.single x y 1))
        ((starPart G ∘ₗ sandwich G ∘ₗ signProjection G) (Matrix.single x y 1)) := by
    change _ ≤ entryPair (starPart G (sandwich G (P (Matrix.single x y 1))))
      (starPart G (sandwich G (P (Matrix.single x y 1))))
    rw [sandwich_apply]
    by_cases m : y ∈ Diagonal.across G x
    · obtain ⟨u,v,w⟩ := circuit_of_across h m
      have e : P (Matrix.single x y 1) = (1/4 : ℚ) • impulse x y u v := by
        rw [← impulse_projection h w]; module
      have s := star_square_lower h w
      rw [ite_eq_left m,e]
      simp only [Matrix.mul_smul,Matrix.smul_mul,map_smul,mulVec_smul,smul_dotProduct,
        dotProduct_smul,entry_smul,entry_smul_right,smul_eq_mul]
      linarith only [s]
    · rw [ite_eq_right m,single_outside h m]
      simp [entryPair]
  have s := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => t x y
  have o : (∑ x, ∑ y, if y ∈ Diagonal.across G x then (29/22 : ℚ) else 0) = 10962 := by
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,Diagonal.count_across h,
      nsmul_eq_mul,card_univ,h.card]
    norm_num
  simp only [sum_sub_distrib,o] at s
  simp only [← mul_sum] at s
  have n := near_sum h
  simp only [← mul_sum] at n
  rw [n] at s
  refine le_trans (le_of_eq ?_) s
  ring

lemma thin_star (h : G.IsSRGWith 99 14 1 2) :
    entryNorm (Θ ∘ₗ sandwich G ∘ₗ P) ≤ 33068 - 221/99 * ((prismPairs G).card : ℚ) := by
  have a := trim_split h (sandwich G ∘ₗ P)
  linarith only [a,sandwich_tips h,tip_prism_total h,star_bound h]

theorem star_ceiling (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 736 := by
  have t := layer_rank_test h (thin_star h) (f := 2) (g := 1) (l := 81) (p := -6)
    (t := 51/50) (by norm_num) (by norm_num) (by norm_num) 41
  rw [opposite_trace h,positive_layer_trace h,negative_layer_trace h] at t
  by_contra! e
  have k : (737 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : ((prismPairs G).card : ℚ) ≤ 852 := by
    exact_mod_cast (show (prismPairs G).card ≤ 852 by have b := Diagonal.prism_endpoint h; omega)
  linarith only [t,k,p,square_moment h]

end Conway99.Correspondence
