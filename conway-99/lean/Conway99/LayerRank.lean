module

public import Conway99.PositiveLayer

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ}

local notation "P" => signProjection G
local notation "T" => contact G
local notation "Z" => doubleMove G
local notation "D" => negativeLayer G
local notation "R" => positiveLayer G
local notation "S" => thinSource G
local notation "Θ" => thinProjection G
local notation "O" => opposite G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

def layerMove (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f g l p : ℚ) :
    Module.End ℚ (Matrix V V ℚ) :=
  jointMove G f g l + p • positiveLayer G

local notation "K" => layerMove G

lemma positive_dual (h : G.IsSRGWith 99 14 1 2) : dualMap (R) = R := by
  refine dual_unique fun X Y => ?_
  have a (X : Matrix V V ℚ) := (sign_proj h).map_mem X
  have o := positive_signs h (G := G)
  rw [← (sign_proj h).map_id _ (o X),sign_dual h,← positive_factor h X,entry_trace (o _).symm,
    positive_adjoint h (a X) (a Y),positive_factor h Y,← entry_trace (a X).symm,sign_dual h,
    (sign_proj h).map_id _ (o Y)]

lemma layer_dual (h : G.IsSRGWith 99 14 1 2) (f g l p : ℚ) :
    dualMap (K f g l p) = K f g l p := by
  refine dual_unique fun X Y => ?_
  change entryPair (jointMove G f g l X + p • R X) Y = entryPair X (jointMove G f g l Y + p • R Y)
  rw [entry_add,entry_smul,entry_add_right,entry_smul_right,dual_pair,dual_pair,joint_dual h,
    positive_dual h]

lemma layer_range (h : G.IsSRGWith 99 14 1 2) (f g l p : ℚ) :
    Module.finrank ℚ (LinearMap.range (K f g l p)) +
      Module.finrank ℚ (squareSpace G) ≤ 2079 := by
  have q (X : Matrix V V ℚ) : K f g l p (P X) = K f g l p X := by
    simp only [layerMove,jointMove,LinearMap.add_apply,LinearMap.smul_apply,double_factor h,
      contact_factor h,negative_factor h,positive_factor h,
      (sign_proj h).map_id _ ((sign_proj h).map_mem X)]
  have e : (signs G).map (K f g l p) = LinearMap.range (K f g l p) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X,_,rfl⟩
      exact ⟨X,rfl⟩
    rintro _ ⟨X,rfl⟩
    exact ⟨P X,(sign_proj h).map_mem X,q X⟩
  have v := restrict_rank (signs G) (K f g l p)
  rw [e,signs_dimension h] at v
  have u : squareSpace G ≤ signs G ⊓ LinearMap.ker (K f g l p) := by
    refine fun X q => ⟨q.1,?_⟩
    have t : shift G X = 0 := q.2.2
    change K f g l p X = 0
    simp only [layerMove,jointMove,LinearMap.add_apply,LinearMap.smul_apply,contact_apply,
      double_mixed h q,(sign_proj h).map_id _ q.1,t,map_zero,negative_mixed h q,positive_mixed h q]
    module
  exact (Nat.add_le_add_left (Submodule.finrank_mono u) _).trans_eq v

lemma layer_source (h : G.IsSRGWith 99 14 1 2) (f g l p : ℚ) :
    K f g l p ∘ₗ S = jointMove G f g l ∘ₗ S := by
  have z : R ∘ₗ S = 0 := by
    apply LinearMap.ext
    intro X
    change R (boundary G (edgeSection G (Θ X))) = 0
    exact positive_zero h (boundary_signs h _) (boundary_loads h (thin_mem h X))
  rw [layerMove,LinearMap.add_comp,LinearMap.smul_comp,z,smul_zero,add_zero]

lemma layer_first (h : G.IsSRGWith 99 14 1 2) (f g l p : ℚ) :
    tr (K f g l p) = 20790*f + 2079*g + 44*l + 54*p := by
  rw [layerMove,map_add,map_smul,joint_first h,positive_first h,smul_eq_mul]
  ring

lemma layer_cross (h : G.IsSRGWith 99 14 1 2) (f g l : ℚ) :
    tr (R ∘ₗ jointMove G f g l) = f * (tr (R ∘ₗ Z) + 648) + 297 * g := by
  have a : R ∘ₗ P = R := by
    apply LinearMap.ext; intro X; rw [LinearMap.comp_apply,positive_factor h]
  have b : tr (R ∘ₗ T) = 297 := by
    rw [LinearMap.trace_comp_comm',contact_positive h,map_smul,positive_first h,smul_eq_mul]
    norm_num
  simp only [jointMove,LinearMap.comp_add,LinearMap.comp_smul,map_add,map_smul,a,b,layers_apart h,
    positive_first h,smul_eq_mul,map_zero]
  ring

lemma layer_second (h : G.IsSRGWith 99 14 1 2) (f g l p : ℚ) :
    tr (K f g l p ∘ₗ K f g l p) = tr (jointMove G f g l ∘ₗ jointMove G f g l) +
      2 * p * (f * (tr (R ∘ₗ Z) + 648) + 297 * g) + 54 * p^2 := by
  have a : tr (jointMove G f g l ∘ₗ R) = tr (R ∘ₗ jointMove G f g l) :=
    LinearMap.trace_comp_comm' _ _
  simp only [layerMove,LinearMap.add_comp,LinearMap.comp_add,LinearMap.smul_comp,
    LinearMap.comp_smul,map_add,map_smul,smul_eq_mul,positive_id h,a,layer_cross h,
    positive_first h]
  ring

theorem layer_rank_test (h : G.IsSRGWith 99 14 1 2) {C f g l p t : ℚ}
    (c : entryNorm (Θ ∘ₗ sandwich G ∘ₗ P) ≤ C) (r : 0 ≤ f) (q : 0 ≤ g) (s : 0 ≤ t) (z : ℚ) :
    2 * z * (20790*f + 2079*g + 44*l + 54*p + t * (f * (4004 + tr (Θ ∘ₗ O)))) -
      ((tr (Z ∘ₗ Z)+199584)*f^2 +
        (27027 - 3/2 * ((prismPairs G).card : ℚ))*f*g +
        (27027 + 3 * ((prismPairs G).card : ℚ))*g^2 +
        (1056+2*tr (D ∘ₗ Z))*f*l + 792*g*l + 44*l^2 +
        2*p*(f*(tr (R ∘ₗ Z)+648)+297*g) + 54*p^2 +
        2 * t * (f^2 * C) + t^2 * (f^2 * (49588 + 22 * tr (Θ ∘ₗ O)))) ≤
      z^2 * (2079 - Module.finrank ℚ (squareSpace G)) := by
  have a := weighted_rank (K f g l p) (S) (layer_dual h f g l p) s z
  have b : (Module.finrank ℚ (LinearMap.range (K f g l p)) : ℚ) ≤
      2079 - Module.finrank ℚ (squareSpace G) := by
    have k : (Module.finrank ℚ (LinearMap.range (K f g l p)) : ℚ) +
      Module.finrank ℚ (squareSpace G) ≤ 2079 := by exact_mod_cast layer_range h f g l p
    linarith only [k]
  have m := mul_le_mul_of_nonneg_left b (sq_nonneg z)
  rw [layer_source h,source_compress h,LinearMap.smul_comp,LinearMap.comp_smul,map_smul,map_smul,
    map_smul,compress_trace h,layer_first h,layer_second h,joint_second h] at a
  simp only [smul_eq_mul] at a
  have o := mul_le_mul_of_nonneg_left (source_scaled h c f g l) (mul_nonneg zero_le_two s)
  have e := mul_le_mul_of_nonneg_left (compress_square h) (mul_nonneg (sq_nonneg t) (sq_nonneg f))
  have i := mul_le_mul_of_nonneg_left (joint_count h) (mul_nonneg r q)
  have j := mul_le_mul_of_nonneg_left (contact_count h) (sq_nonneg g)
  linarith only [a,m,o,e,i,j]

theorem layer_ceiling (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 737 := by
  have t := layer_rank_test h (thin_layers h) (f := 23) (g := 12) (l := 923) (p := -74)
    (t := 49/50) (by norm_num) (by norm_num) (by norm_num) 469
  rw [opposite_trace h,positive_layer_trace h,negative_layer_trace h] at t
  by_contra! e
  have k : (738 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  linarith only [t,k,p,square_moment h]

end Conway99.Correspondence
