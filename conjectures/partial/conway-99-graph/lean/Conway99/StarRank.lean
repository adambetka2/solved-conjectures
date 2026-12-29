module

public import Conway99.StarPart

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "B" => potential G
local notation "F" => projF G
local notation "Q" => trim G
local notation "Θ" => thinProjection G
local notation "O" => opposite G
local notation "ℓ" => loads V
local notation "S" => starEdge G
local notation "c" => negativeColumn G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

lemma entry_below (R N : Module.End ℚ (Matrix V V ℚ)) (s : ℚ) :
    2 * s * tr (dualMap N ∘ₗ R) - s^2 * tr (dualMap N ∘ₗ N) ≤ entryNorm R := by
  have t (R N : Module.End ℚ (Matrix V V ℚ)) : tr (dualMap N ∘ₗ R) =
      ∑ i, ∑ j, entryPair (N (Matrix.single i j 1)) (R (Matrix.single i j 1)) := by
    rw [trace_entries]
    rfl
  have n : 0 ≤ ∑ i, ∑ j, entryPair (R (Matrix.single i j 1) - s • N (Matrix.single i j 1))
      (R (Matrix.single i j 1) - s • N (Matrix.single i j 1)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => entry_nonneg _
  have e (i j : V) : entryPair (R (Matrix.single i j 1) - s • N (Matrix.single i j 1))
      (R (Matrix.single i j 1) - s • N (Matrix.single i j 1)) =
      entryPair (R (Matrix.single i j 1)) (R (Matrix.single i j 1)) -
        2 * s * entryPair (N (Matrix.single i j 1)) (R (Matrix.single i j 1)) +
        s^2 * entryPair (N (Matrix.single i j 1)) (N (Matrix.single i j 1)) := by
    simp only [entry_sub,entry_sub_right,entry_smul,entry_smul_right,
      entry_comm (R (Matrix.single i j 1)) (N (Matrix.single i j 1))]
    ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum] at n
  rw [t,t,entryNorm]
  linarith only [n]

def layerTest (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Module.End ℚ (Matrix V V ℚ) :=
  trim G ∘ₗ endpoints V ∘ₗ (projF G).mulVecLin ∘ₗ loads V ∘ₗ signProjection G

local notation "N" => layerTest G

lemma layerTest_dual (h : G.IsSRGWith 99 14 1 2) :
    dualMap (N) = (-1/2 : ℚ) • (potential G ∘ₗ ((projF G).mulVecLin ∘ₗ loads V ∘ₗ trim G)) := by
  refine dual_unique fun X Y => ?_
  have p := (sign_proj h).map_mem X
  change entryPair (Q (endpoints V (F *ᵥ ℓ (P X)))) Y =
    entryPair X ((-1/2 : ℚ) • B (F *ᵥ ℓ (Q Y)))
  have b := potential_signs h (F *ᵥ ℓ (Q Y))
  have s : (F *ᵥ ℓ (P X)) ⬝ᵥ ℓ (Q Y) = (F *ᵥ ℓ (Q Y)) ⬝ᵥ ℓ (P X) := by
    rw [dotProduct_comm (F *ᵥ ℓ (P X)),dotProduct_mulVec,← mulVec_transpose,projF_transpose]
  rw [trim_pair,endpoint_loads _ (trim_symm Y),entry_smul_right,s]
  have t : entryPair X (B (F *ᵥ ℓ (Q Y))) = -4 * ((F *ᵥ ℓ (Q Y)) ⬝ᵥ ℓ (P X)) := by
    rw [← potential_pair h p,← entry_trace b.symm,entry_comm _ (P X),sign_dual h,
      (sign_proj h).map_id _ b]
  rw [t]
  ring

lemma layerTest_square (h : G.IsSRGWith 99 14 1 2) : tr (dualMap (N) ∘ₗ N) = 17820 := by
  have t : dualMap (N) ∘ₗ N = (-1/2 : ℚ) • (potential G ∘ₗ ((projF G).mulVecLin ∘ₗ
      (loads V ∘ₗ trim G ∘ₗ N))) := by
    rw [layerTest_dual h,LinearMap.smul_comp]
    rfl
  have r : LinearMap.trace ℚ (V → ℚ) (((projF G).mulVecLin ∘ₗ (loads V ∘ₗ trim G ∘ₗ N)) ∘ₗ
      potential G) = LinearMap.trace ℚ (V → ℚ) ((projF G).mulVecLin ∘ₗ
        (loads V ∘ₗ trim G ∘ₗ N ∘ₗ potential G)) := rfl
  rw [t,map_smul,LinearMap.trace_comp_comm',r,column_trace h,smul_eq_mul]
  have q (t : V) : (loads V ∘ₗ trim G ∘ₗ N ∘ₗ potential G) (c t) = (-810 : ℚ) • c t := by
    change ℓ (Q (Q (endpoints V (F *ᵥ ℓ (P (B (c t))))))) = _
    rw [(sign_proj h).map_id _ (potential_signs h _),column_loads h,mulVec_smul,column_image h,
      map_smul,map_smul,map_smul,map_smul]
    change (-135 : ℚ) • ℓ (Q (S (c t))) = _
    rw [starEdge_trim h,starEdge_loads h (column_eigen h t),smul_smul]
    norm_num
  simp only [q,dotProduct_smul,smul_eq_mul,← mul_sum,column_mass h]
  norm_num

lemma starPart_edge (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) : starPart G (S f) = S f := by
  have t : Θ (S f) = 0 := by
    have a : Θ (S f) = Θ (endpoints V f) := LinearMap.congr_fun (thin_trim h) _
    rw [a]
    refine entry_ext fun X => ?_
    have m : entryPair (Θ X) (endpoints V f) = entryPair X (Θ (endpoints V f)) := by
      rw [dual_pair,thin_dual]
    rw [← m,entry_comm,endpoint_loads _ (thin_symm X),thin_loads h,dotProduct_zero]
    simp [entryPair]
  have s : Θ (S f) = Q (S f) - starPart G (S f) := rfl
  rw [t,starEdge_trim h] at s
  exact (sub_eq_zero.mp s.symm).symm

lemma layerTest_cross (h : G.IsSRGWith 99 14 1 2) :
    tr (dualMap (N) ∘ₗ (starPart G ∘ₗ sandwich G ∘ₗ signProjection G)) ≤ -9900 := by
  let R := starPart G ∘ₗ sandwich G ∘ₗ signProjection G
  have t : dualMap (N) ∘ₗ R = (-1/2 : ℚ) • (potential G ∘ₗ ((projF G).mulVecLin ∘ₗ
      (loads V ∘ₗ trim G ∘ₗ R))) := by
    rw [layerTest_dual h,LinearMap.smul_comp]
    rfl
  have r : LinearMap.trace ℚ (V → ℚ) (((projF G).mulVecLin ∘ₗ (loads V ∘ₗ trim G ∘ₗ R)) ∘ₗ
      potential G) = LinearMap.trace ℚ (V → ℚ) ((projF G).mulVecLin ∘ₗ
        (loads V ∘ₗ trim G ∘ₗ R ∘ₗ potential G)) := rfl
  have q (t : V) : c t ⬝ᵥ (loads V ∘ₗ trim G ∘ₗ R ∘ₗ potential G) (c t) =
      entryPair (S (c t)) (A * B (c t) * A) / 2 := by
    change c t ⬝ᵥ ℓ (Q (starPart G (sandwich G (P (B (c t)))))) = _
    rw [(sign_proj h).map_id _ (potential_signs h _),sandwich_apply]
    have a := endpoint_loads (c t) (trim_symm (G := G) (starPart G (A * B (c t) * A)))
    have b : entryPair (endpoints V (c t)) (Q (starPart G (A * B (c t) * A))) =
        entryPair (S (c t)) (A * B (c t) * A) := by
      have m (X Y : Matrix V V ℚ) : entryPair (starPart G X) Y = entryPair X (starPart G Y) := by
        rw [dual_pair,star_dual]
      rw [← trim_pair]
      change entryPair (S (c t)) _ = _
      rw [← m,starPart_edge h]
    linarith only [a,b]
  have w := column_first h
  change tr (dualMap (N) ∘ₗ R) ≤ _
  rw [t,map_smul,LinearMap.trace_comp_comm',r,column_trace h,smul_eq_mul]
  simp only [q,← sum_div]
  linarith only [w]

theorem starPart_norm (h : G.IsSRGWith 99 14 1 2) :
    5500 ≤ entryNorm (starPart G ∘ₗ sandwich G ∘ₗ signProjection G) := by
  have t := entry_below (starPart G ∘ₗ sandwich G ∘ₗ signProjection G) (N) (-5/9)
  rw [layerTest_square h] at t
  linarith only [t,layerTest_cross h]

lemma trim_split (h : G.IsSRGWith 99 14 1 2) (R : Module.End ℚ (Matrix V V ℚ)) :
    entryNorm (Q ∘ₗ R) = entryNorm (Θ ∘ₗ R) + entryNorm (starPart G ∘ₗ R) := by
  simp only [entryNorm,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let Y := R (Matrix.single i j 1)
  have s : Q Y = Θ Y + starPart G Y := by
    change _ = Q Y - starPart G Y + starPart G Y
    abel
  have m (X Y : Matrix V V ℚ) : entryPair (Θ X) Y = entryPair X (Θ Y) := by rw [dual_pair,thin_dual]
  have z : entryPair (Θ Y) (starPart G Y) = 0 := by
    have a : starPart G Y = Q Y - Θ Y := by
      change _ = Q Y - (Q Y - starPart G Y)
      abel
    have b : Θ (Q Y) = Θ Y := LinearMap.congr_fun (thin_trim h) Y
    have d : Θ (Θ Y) = Θ Y := LinearMap.congr_fun (thin_twice h) Y
    rw [a,m,map_sub,b,d,sub_self]
    simp [entryPair]
  change entryPair (Q Y) (Q Y) = entryPair (Θ Y) (Θ Y) + entryPair (starPart G Y) (starPart G Y)
  rw [s,entry_add,entry_add_right,entry_add_right,z,entry_comm (starPart G Y) (Θ Y),z]
  ring

lemma thin_norm (h : G.IsSRGWith 99 14 1 2) :
    entryNorm (Θ ∘ₗ sandwich G ∘ₗ P) ≤ 36080 := by
  have a := trim_split h (sandwich G ∘ₗ P)
  linarith only [a,sandwich_trim h,starPart_norm h]

lemma source_reduced (h : G.IsSRGWith 99 14 1 2) (f g l : ℚ) :
    entryNorm (jointMove G f g l ∘ₗ thinSource G) ≤ f^2 * 36080 := by
  have t : jointMove G f g l ∘ₗ thinSource G = (-f) • (P ∘ₗ sandwich G ∘ₗ Θ) := by
    apply LinearMap.ext
    intro X
    change jointMove G f g l (boundary G (edgeSection G (Θ X))) = (-f) • P (sandwich G (Θ X))
    rw [source_move h (thin_mem h X),sandwich_apply]
  have r (R : Module.End ℚ (Matrix V V ℚ)) : entryNorm ((-f) • R) = f^2 * entryNorm R := by
    simp only [entryNorm,LinearMap.smul_apply,entry_smul,entry_smul_right,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have w : dualMap (P ∘ₗ sandwich G ∘ₗ Θ) = Θ ∘ₗ sandwich G ∘ₗ P := by
    have p : dualMap (P) = P := dual_unique (sign_dual h)
    rw [dual_comp,dual_comp,thin_dual,sandwich_dual,p,LinearMap.comp_assoc]
  rw [t,r]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← norm_dual,w]
  exact thin_norm h

theorem star_rank_test (h : G.IsSRGWith 99 14 1 2) {f g l t : ℚ} (p : 0 ≤ g) (r : g ≤ f)
    (s : 0 ≤ t) (z : ℚ) :
    2 * z * (20790*f + 2079*g + 44*l + t * (f * (4004 + tr (Θ ∘ₗ O)))) -
      ((tr (doubleMove G ∘ₗ doubleMove G)+199584)*f^2 + 29106*f*g + 27027*g^2 +
        (1056+2*tr (negativeLayer G ∘ₗ doubleMove G))*f*l + 792*g*l + 44*l^2 +
        2 * t * (f^2 * 36080) + t^2 * (f^2 * (49588 + 22 * tr (Θ ∘ₗ O)))) ≤
      z^2 * (2079 - Module.finrank ℚ (squareSpace G)) := by
  have a := weighted_rank (jointMove G f g l) (thinSource G) (joint_dual h f g l) s z
  have b : (Module.finrank ℚ (LinearMap.range (jointMove G f g l)) : ℚ) ≤
      2079 - Module.finrank ℚ (squareSpace G) := by
    have k : (Module.finrank ℚ (LinearMap.range (jointMove G f g l)) : ℚ) +
      Module.finrank ℚ (squareSpace G) ≤ 2079 := by exact_mod_cast joint_range h f g l
    linarith only [k]
  have q := mul_le_mul_of_nonneg_left b (sq_nonneg z)
  rw [source_compress h,LinearMap.smul_comp,LinearMap.comp_smul,map_smul,map_smul,map_smul,
    compress_trace h,joint_first h,joint_second h] at a
  simp only [smul_eq_mul] at a
  have d := mul_le_mul_of_nonneg_left (source_reduced h f g l) (mul_nonneg zero_le_two s)
  have e := mul_le_mul_of_nonneg_left (compress_square h) (mul_nonneg (sq_nonneg t) (sq_nonneg f))
  have i := mul_le_mul_of_nonneg_left (joint_trace h) (mul_nonneg (p.trans r) p)
  have j := mul_le_mul_of_nonneg_left (contact_trace h) (mul_nonneg p (sub_nonneg.mpr r))
  linarith only [a,q,d,e,i,j]

theorem star_upper (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 766 := by
  have t := star_rank_test h (f := 4) (g := 2) (l := 163) (t := 19/20)
    (by norm_num) (by norm_num) (by norm_num) 83
  by_contra! e
  have k : (767 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  linarith only [t,k,prism_square_moment h,layer_trace h,thin_opposite h]

end Conway99.Correspondence
