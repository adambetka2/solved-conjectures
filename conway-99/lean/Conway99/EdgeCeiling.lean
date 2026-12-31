module

public import Conway99.EdgeSquare

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y H : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "E" => projE G
local notation "F" => projF G
local notation "M" => edgeHalf G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "O" => opposite G
local notation "τ" => faceMean G
local notation "ℓ" => loads V
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma trim_trace_cycle (h : G.IsSRGWith 99 14 1 2) (X : Module.End ℚ (Matrix V V ℚ)) :
    tr ((Q ∘ₗ X) ∘ₗ Q) = tr (Q ∘ₗ X) := by
  rw [LinearMap.trace_comp_comm',← LinearMap.comp_assoc,trim_twice h]

lemma trimmed_norm (h : G.IsSRGWith 99 14 1 2) :
    entryNorm (Q ∘ₗ (O ∘ₗ Q)) = tr (Q ∘ₗ (O ∘ₗ (Q ∘ₗ O))) := by
  have d : dualMap (Q ∘ₗ (O ∘ₗ Q)) = Q ∘ₗ (O ∘ₗ Q) := by
    rw [dual_comp,dual_comp,trim_dual,opposite_dual,LinearMap.comp_assoc]
  have e : (Q ∘ₗ (O ∘ₗ Q)) ∘ₗ (Q ∘ₗ (O ∘ₗ Q)) = (Q ∘ₗ (O ∘ₗ (Q ∘ₗ O))) ∘ₗ Q := by
    rw [LinearMap.comp_assoc,LinearMap.comp_assoc,← LinearMap.comp_assoc (O ∘ₗ Q) Q Q,trim_twice h,
      LinearMap.comp_assoc,LinearMap.comp_assoc,LinearMap.comp_assoc]
  rw [norm_trace,d,e,trim_trace_cycle h]

lemma half_norm (h : G.IsSRGWith 99 14 1 2) : entryNorm (Q ∘ₗ O) = tr (Q ∘ₗ (O ∘ₗ O)) := by
  have d : dualMap (Q ∘ₗ O) = O ∘ₗ Q := by rw [dual_comp,trim_dual,opposite_dual]
  have e : (O ∘ₗ Q) ∘ₗ (Q ∘ₗ O) = O ∘ₗ (Q ∘ₗ O) := by
    rw [LinearMap.comp_assoc,← LinearMap.comp_assoc O Q Q,trim_twice h]
  rw [norm_trace,d,e,LinearMap.trace_comp_comm',LinearMap.comp_assoc]

lemma half_opposite : M ∘ₗ O = O := LinearMap.ext fun X => opposite_half X

omit [DecidableEq V] in
lemma trim_face : (Q : Module.End ℚ (Matrix V V ℚ)) = M - τ := by
  rw [faceMean,sub_sub_cancel]

lemma split_right (X : Module.End ℚ (Matrix V V ℚ)) :
    tr (X ∘ₗ (Q ∘ₗ O)) = tr (X ∘ₗ O) - tr (X ∘ₗ (τ ∘ₗ O)) := by
  rw [trim_face,LinearMap.sub_comp,LinearMap.comp_sub,map_sub,half_opposite]

lemma split_left (X : Module.End ℚ (Matrix V V ℚ)) :
    tr (Q ∘ₗ (O ∘ₗ X)) = tr (O ∘ₗ X) - tr (τ ∘ₗ (O ∘ₗ X)) := by
  rw [trim_face,LinearMap.sub_comp,map_sub,← LinearMap.comp_assoc X O M,half_opposite]

lemma trimmed_square (h : G.IsSRGWith 99 14 1 2) :
    entryNorm (Q ∘ₗ (O ∘ₗ Q)) ≤ 3696 + 4/3 * ((prismPairs G).card : ℚ) := by
  have n := opposite_norm h
  rw [half_norm h] at n
  have c := split_right (G := G) (Q ∘ₗ O)
  have e := split_left (G := G) (τ ∘ₗ O)
  have f : tr (τ ∘ₗ (O ∘ₗ (τ ∘ₗ O))) = tr (O ∘ₗ τ ∘ₗ O ∘ₗ τ) := by
    rw [LinearMap.trace_comp_comm',LinearMap.comp_assoc,LinearMap.comp_assoc]
  rw [LinearMap.comp_assoc,LinearMap.comp_assoc,LinearMap.comp_assoc] at c
  rw [trimmed_norm h,c,e,f]
  linarith only [n,face_first h,face_second h]

def starMode (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (K : Matrix V V ℚ) :
    Module.End ℚ (Matrix V V ℚ) :=
  (trim G ∘ₗ endpoints V) ∘ₗ (K.mulVecLin ∘ₗ loads V ∘ₗ trim G)

lemma test_dual (k : Hᵀ = H) : dualMap (starMode G H) = starMode G H := by
  refine dual_unique fun X Y => ?_
  have t (X Y : Matrix V V ℚ) : entryPair (Q X) Y = entryPair X (Q Y) := by rw [dual_pair,trim_dual]
  change entryPair (Q (endpoints V (H *ᵥ ℓ (Q X)))) Y = entryPair X (Q (endpoints V (H *ᵥ ℓ (Q Y))))
  rw [t,endpoint_loads _ (trim_symm Y),← t,entry_comm (Q X),
    endpoint_loads _ (trim_symm X),dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,k]

lemma load_star (h : G.IsSRGWith 99 14 1 2) :
    loads V ∘ₗ trim G ∘ₗ endpoints V = ((1/3 : ℚ) • ((14 : ℚ) • (1 : Matrix V V ℚ) - A)).mulVecLin
        := by
  apply LinearMap.ext
  intro f
  change ℓ (Q (endpoints V f)) = _
  rw [trim_load h,mulVecLin_apply,smul_mulVec,sub_mulVec,smul_mulVec,one_mulVec]

lemma mode_trace (h : G.IsSRGWith 99 14 1 2) (K : Matrix V V ℚ) (X : Module.End ℚ (Matrix V V ℚ)) :
    tr (starMode G K ∘ₗ (X ∘ₗ Q)) = LinearMap.trace ℚ (V → ℚ)
      (K.mulVecLin ∘ₗ (loads V ∘ₗ (trim G ∘ₗ (X ∘ₗ (trim G ∘ₗ endpoints V))))) := by
  rw [starMode,LinearMap.comp_assoc,LinearMap.trace_comp_comm']
  congr 1
  rw [LinearMap.comp_assoc,LinearMap.comp_assoc,LinearMap.comp_assoc,LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (endpoints V) Q Q,trim_twice h]

def modeMatrix (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (4/11 : ℚ) • projE G - (1/6 : ℚ) • projF G

local notation "K" => modeMatrix G
local notation "N" => starMode G (modeMatrix G)
local notation "U" => (1/3 : ℚ) • ((14 : ℚ) • (1 : Matrix V V ℚ) - A)

omit [Fintype V] in
lemma mode_transpose [Fintype V] : (K)ᵀ = K := by
  rw [modeMatrix,transpose_sub,transpose_smul,transpose_smul,projE_transpose,projF_transpose]

lemma mode_load (h : G.IsSRGWith 99 14 1 2) : K * U = (4/3 : ℚ) • projE G - projF G := by
  have ea : projE G * A = (3 : ℚ) • projE G := by
    have t := congrArg transpose (adjMatrix_mul_projE h)
    rwa [transpose_mul,projE_transpose,adjMatrix_transpose,transpose_smul,projE_transpose] at t
  have fa : projF G * A = (-4 : ℚ) • projF G := by
    have t := congrArg transpose (adjMatrix_mul_projF h)
    rwa [transpose_mul,projF_transpose,adjMatrix_transpose,transpose_smul,projF_transpose] at t
  rw [modeMatrix,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.smul_mul,ea,fa]
  module

lemma mode_square (h : G.IsSRGWith 99 14 1 2) :
    (K * U) * (K * U) = (16/9 : ℚ) • projE G + projF G := by
  rw [mode_load h,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul,projE_mul_self h,projE_mul_projF h,projF_mul_projE h,
    projF_mul_self h]
  module

lemma mode_trim (h : G.IsSRGWith 99 14 1 2) : N ∘ₗ Q = N := by
  rw [starMode,LinearMap.comp_assoc (Q) ((K).mulVecLin ∘ₗ (loads V ∘ₗ trim G)) (trim G ∘ₗ
      endpoints V),
    LinearMap.comp_assoc (Q) (loads V ∘ₗ trim G) (K).mulVecLin,
    LinearMap.comp_assoc (Q) (Q) (loads V),trim_twice h]

lemma mode_norm (h : G.IsSRGWith 99 14 1 2) : tr (dualMap (N) ∘ₗ N) = 140 := by
  have a : dualMap (N) ∘ₗ N = N ∘ₗ (N ∘ₗ Q) := by rw [test_dual mode_transpose,mode_trim h]
  have b : loads V ∘ₗ (trim G ∘ₗ (N ∘ₗ (trim G ∘ₗ endpoints V))) =
      (U).mulVecLin ∘ₗ ((K).mulVecLin ∘ₗ (U).mulVecLin) := by
    rw [← load_star h,starMode]
    rw [LinearMap.comp_assoc (trim G ∘ₗ endpoints V) ((K).mulVecLin ∘ₗ (loads V ∘ₗ trim G))
        (trim G ∘ₗ endpoints V),
      LinearMap.comp_assoc (trim G ∘ₗ endpoints V) (loads V ∘ₗ trim G) (K).mulVecLin,
      LinearMap.comp_assoc (trim G ∘ₗ endpoints V) (Q) (loads V),
      ← LinearMap.comp_assoc (endpoints V) (Q) (Q),trim_twice h,
      ← LinearMap.comp_assoc _ (trim G ∘ₗ endpoints V) (Q),
      ← LinearMap.comp_assoc (endpoints V) (Q) (Q),trim_twice h,
      LinearMap.comp_assoc _ (trim G ∘ₗ endpoints V) (loads V)]
  have c : (K).mulVecLin ∘ₗ ((U).mulVecLin ∘ₗ ((K).mulVecLin ∘ₗ (U).mulVecLin)) =
      ((16/9 : ℚ) • projE G + projF G).mulVecLin := by
    rw [← mode_square h,mulVecLin_mul,mulVecLin_mul,LinearMap.comp_assoc]
  rw [a,mode_trace h,b,c,Matrix.trace_mulVecLin_eq,Matrix.trace_add,Matrix.trace_smul,
    trace_projE h,trace_projF h,smul_eq_mul]
  norm_num

lemma mode_star (h : G.IsSRGWith 99 14 1 2) : N ∘ₗ starPart G = N := by
  have t : starPart G ∘ₗ N = N := LinearMap.ext fun X => starPart_edge h _
  have u := congrArg dualMap t
  rwa [dual_comp,test_dual mode_transpose,star_dual] at u

lemma mode_overlap (h : G.IsSRGWith 99 14 1 2) :
    tr (dualMap (N) ∘ₗ (starPart G ∘ₗ (O ∘ₗ Q))) = 140 + 20/99 * ((prismPairs G).card : ℚ) := by
  let W : (V → ℚ) →ₗ[ℚ] (V → ℚ) :=
    loads V ∘ₗ (trim G ∘ₗ (opposite G ∘ₗ (trim G ∘ₗ endpoints V)))
  have r (f : V → ℚ) : f ⬝ᵥ W f = entryPair (starEdge G f) (O (starEdge G f)) / 2 := star_ray f _
  have k : (K).mulVecLin = (4/11 : ℚ) • (projE G).mulVecLin - (1/6 : ℚ) • (projF G).mulVecLin := by
    apply LinearMap.ext
    intro f
    simp only [modeMatrix,LinearMap.sub_apply,LinearMap.smul_apply,mulVecLin_apply,sub_mulVec,
      smul_mulVec]
  rw [test_dual mode_transpose,← LinearMap.comp_assoc,mode_star h,mode_trace h]
  change LinearMap.trace ℚ (V → ℚ) ((K).mulVecLin ∘ₗ W) = _
  rw [k,LinearMap.sub_comp,LinearMap.smul_comp,LinearMap.smul_comp,map_sub,map_smul,map_smul,
    positive_trace h,column_trace h]
  simp only [r,← sum_div,positive_opposite h,negative_opposite h,smul_eq_mul]
  ring

theorem star_square_part (h : G.IsSRGWith 99 14 1 2) :
    140 + 40/99 * ((prismPairs G).card : ℚ) ≤ entryNorm (starPart G ∘ₗ (O ∘ₗ Q)) := by
  have b := entry_below (starPart G ∘ₗ (O ∘ₗ Q)) (N) 1
  rw [mode_norm h,mode_overlap h] at b
  linarith only [b]

theorem edge_square (h : G.IsSRGWith 99 14 1 2) :
    tr (((12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ) ∘ₗ ((12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ)) ≤
      47600 + 92/99 * ((prismPairs G).card : ℚ) + 22 * tr (Θ ∘ₗ O) := by
  let C := Θ ∘ₗ O ∘ₗ Θ
  have a : tr C = tr (Θ ∘ₗ O) := by
    change tr (Θ ∘ₗ O ∘ₗ Θ) = _
    rw [← LinearMap.comp_assoc,LinearMap.trace_comp_comm',← LinearMap.comp_assoc,thin_twice h]
  have b : Θ ∘ₗ C = C := by
    change Θ ∘ₗ Θ ∘ₗ O ∘ₗ Θ = _
    rw [← LinearMap.comp_assoc,thin_twice h]
  have c : C ∘ₗ Θ = C := by
    change (Θ ∘ₗ O ∘ₗ Θ) ∘ₗ Θ = _
    rw [LinearMap.comp_assoc,LinearMap.comp_assoc,thin_twice h]
  have e : dualMap C = C := by
    change dualMap (Θ ∘ₗ O ∘ₗ Θ) = _
    rw [dual_comp,dual_comp,thin_dual,opposite_dual,LinearMap.comp_assoc]
  have n : tr (C ∘ₗ C) ≤ 3556 + 92/99 * ((prismPairs G).card : ℚ) := by
    have t : tr (C ∘ₗ C) = entryNorm C := by rw [norm_trace,e]
    have w : dualMap (O ∘ₗ Θ) = Θ ∘ₗ O := by rw [dual_comp,thin_dual,opposite_dual]
    have x : dualMap (Θ ∘ₗ O ∘ₗ Q) = Q ∘ₗ (O ∘ₗ Θ) := by
      rw [dual_comp,dual_comp,thin_dual,opposite_dual,trim_dual,LinearMap.comp_assoc]
    have r : C = Θ ∘ₗ (Q ∘ₗ (O ∘ₗ Θ)) := by
      rw [← LinearMap.comp_assoc (O ∘ₗ Θ),thin_trim h]
    have s : entryNorm C ≤ entryNorm (Θ ∘ₗ O ∘ₗ Q) := by
      rw [r]
      refine (norm_shrinks (thin_twice h) thin_dual _).trans ?_
      rw [← x,norm_dual]
    have k := trim_split h (O ∘ₗ Q)
    rw [t]
    linarith only [s,k,trimmed_square h,star_square_part h]
  have d : (12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ = (11 : ℚ) • Θ + C := by
    rw [thin_sandwich h]
    module
  rw [d,LinearMap.add_comp,LinearMap.comp_add,LinearMap.comp_add,LinearMap.smul_comp,
    LinearMap.comp_smul,LinearMap.smul_comp,LinearMap.comp_smul,thin_twice h,b,c]
  simp only [map_add,map_smul,smul_eq_mul,thin_trace h,a]
  linarith only [n]

theorem full_rank_test (h : G.IsSRGWith 99 14 1 2) {C J L f g l p t : ℚ}
    (c : entryNorm (Θ ∘ₗ sandwich G ∘ₗ signProjection G) ≤ C)
    (e : tr (doubleMove G ∘ₗ contact G) ≤ J)
    (o : tr (((12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ) ∘ₗ ((12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ)) ≤ L)
    (r : 0 ≤ f) (q : 0 ≤ g) (s : 0 ≤ t) (z : ℚ) :
    2 * z * (20790*f + 2079*g + 44*l + 54*p + t * (f * (4004 + tr (Θ ∘ₗ O)))) -
      ((tr (doubleMove G ∘ₗ doubleMove G)+199584)*f^2 + (49896 + 2*J)*f*g +
        (27027 + 3 * ((prismPairs G).card : ℚ))*g^2 +
        (1056+2*tr (negativeLayer G ∘ₗ doubleMove G))*f*l + 792*g*l + 44*l^2 +
        2*p*(f*(tr (positiveLayer G ∘ₗ doubleMove G)+648)+297*g) + 54*p^2 +
        2 * t * (f^2 * C) + t^2 * (f^2 * L)) ≤
      z^2 * (2079 - Module.finrank ℚ (squareSpace G)) := by
  have a := weighted_rank (layerMove G f g l p) (thinSource G) (layer_dual h f g l p) s z
  have b : (Module.finrank ℚ (LinearMap.range (layerMove G f g l p)) : ℚ) ≤
      2079 - Module.finrank ℚ (squareSpace G) := by
    have k : (Module.finrank ℚ (LinearMap.range (layerMove G f g l p)) : ℚ) +
      Module.finrank ℚ (squareSpace G) ≤ 2079 := by exact_mod_cast layer_range h f g l p
    linarith only [k]
  have m := mul_le_mul_of_nonneg_left b (sq_nonneg z)
  rw [layer_source h,source_compress h,LinearMap.smul_comp,LinearMap.comp_smul,map_smul,map_smul,
    map_smul,compress_trace h,layer_first h,layer_second h,joint_second h] at a
  simp only [smul_eq_mul] at a
  have u := mul_le_mul_of_nonneg_left (source_scaled h c f g l) (mul_nonneg zero_le_two s)
  have n := mul_le_mul_of_nonneg_left o (mul_nonneg (sq_nonneg t) (sq_nonneg f))
  have i := mul_le_mul_of_nonneg_left e (mul_nonneg r q)
  have j := mul_le_mul_of_nonneg_left (contact_count h) (sq_nonneg g)
  linarith only [a,m,u,n,i,j]

theorem edge_ceiling (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 732 := by
  have t := full_rank_test h (thin_density h) (joint_density h) (edge_square h) (f := 2) (g := 1)
    (l := 81) (p := -6) (t := 53/50) (by norm_num) (by norm_num) (by norm_num) 41
  rw [opposite_trace h,positive_layer_trace h,negative_layer_trace h] at t
  by_contra! e
  have k : (733 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : ((prismPairs G).card : ℚ) ≤ 852 := by
    exact_mod_cast (show (prismPairs G).card ≤ 852 by have b := Diagonal.prism_endpoint h; omega)
  linarith only [t,k,p,moment_density h]

end Conway99.Correspondence
