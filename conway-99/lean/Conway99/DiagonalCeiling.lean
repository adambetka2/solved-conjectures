module

public import Conway99.ZeroDiagonal
public import Conway99.RunTotal
public import Conway99.EdgeEight
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Transport
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "Θ" => thinProjection G
local notation "O" => opposite G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)
local notation "End'" => Module.End ℚ (Matrix V V ℚ)

lemma known_trace {U : Type*} [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]
    (B : LinearMap.BilinForm ℚ U) (s : LinearMap.IsSymm B) (p : ∀ v, v ≠ 0 → 0 < B v v)
    (R : Module.End ℚ U) (r : ∀ v w, B v (R w) = B (R v) w) (W : Submodule ℚ U) (c : ℚ)
    (e : ∀ v ∈ W, R v = c • v) (z : ℚ) :
    2 * z * LinearMap.trace ℚ U R - LinearMap.trace ℚ U (R ∘ₗ R) +
      (z - c)^2 * Module.finrank ℚ W ≤ z^2 * Module.finrank ℚ U := by
  have n (v : U) : 0 ≤ B v v := by
    by_cases a : v = 0
    · rw [a,map_zero]
    exact (p v a).le
  have i := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint s.isRefl (W := W)).mpr
    (Submodule.disjoint_def.mpr fun v a b => by_contra fun q => (p v q).ne' (b v a))
  let Q := W.projection (B.orthogonal W) i
  have q : LinearMap.IsProj W Q := ⟨Submodule.projection_apply_mem i,
    fun _ => Submodule.projection_apply_of_mem_left i⟩
  have t := trace_bound B s p ((2*z) • R - R ∘ₗ R + (z-c)^2 • Q) (z^2) fun v => by
    have a : B (Q v) (v - Q v) = 0 := Submodule.sub_projection_mem i v (Q v) (q.map_mem v)
    have b := n (z • v - R v - (z - c) • Q v)
    have d : B (R v) (Q v) = c * B v (Q v) := by
      rw [← r,e _ (q.map_mem v),map_smul,smul_eq_mul]
    have f (v w : U) : B v w = B w v := s.eq v w
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      f (Q v) v,f (Q v) (R v),d,← r v (R v),← r v v] at a b
    simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      map_add,map_sub,map_smul,smul_eq_mul]
    linear_combination b - (z-c)^2 * a
  rwa [map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,q.trace] at t

theorem known_rank (K S : End') (s : dualMap K = K) {t : ℚ} (p : 0 ≤ t) {c : ℚ} (o : c ≠ 0)
    (W : Submodule ℚ (Matrix V V ℚ)) (g : ∀ X ∈ W, K (X + t • S (dualMap S X)) = c • X) (z : ℚ) :
    2 * z * (tr K + t * tr (dualMap S ∘ₗ K ∘ₗ S)) -
      (tr (K ∘ₗ K) + 2 * t * entryNorm (K ∘ₗ S) +
        t^2 * tr ((dualMap S ∘ₗ K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ K ∘ₗ S))) +
      (z - c)^2 * Module.finrank ℚ W ≤ z^2 * Module.finrank ℚ (LinearMap.range K) := by
  let N : End' := LinearMap.id + t • (S ∘ₗ dualMap S)
  let U := LinearMap.range K
  let ρ : Module.End ℚ U := K.rangeRestrict ∘ₗ N ∘ₗ U.subtype
  have k (X Y : Matrix V V ℚ) : entryPair (K X) Y = entryPair X (K Y) := by rw [dual_pair,s]
  have n (X Y : Matrix V V ℚ) : entryPair X (N Y) =
      entryPair X Y + t * entryPair (dualMap S X) (dualMap S Y) := by
    change entryPair X (Y + t • S (dualMap S Y)) = _
    rw [entry_add_right,entry_smul_right,entry_comm X (S _),dual_pair,entry_comm (dualMap S Y)]
  have m (X Y : Matrix V V ℚ) : entryPair X (N Y) = entryPair (N X) Y := by
    rw [n,entry_comm (N X),n,entry_comm Y,entry_comm (dualMap S Y)]
  let B : LinearMap.BilinForm ℚ U := LinearMap.mk₂ ℚ (fun X Y => entryPair X.val (N Y.val))
    (fun _ _ _ => entry_add _ _ _) (fun _ _ _ => entry_smul _ _ _)
    (fun X Y W => by change entryPair _ (N (Y.val + W.val)) = _; rw [map_add,entry_add_right])
    fun a X Y => by change entryPair _ (N (a • Y.val)) = _; rw [map_smul,entry_smul_right]; rfl
  have b (X Y : U) : B X Y = entryPair X.val (N Y.val) := rfl
  have q (X : U) (e : X ≠ 0) : 0 < B X X := by
    have i := entry_nonneg X.val
    have j := mul_nonneg p (entry_nonneg (dualMap S X.val))
    rw [b,n]
    refine lt_of_le_of_ne (add_nonneg i j) fun f => e (Subtype.ext (entry_zero ?_))
    linarith only [f,i,j]
  have l : W ≤ U := fun X a => ⟨c⁻¹ • N X,by rw [map_smul]; exact (inv_smul_eq_iff₀ o).mpr (g X a)⟩
  have u := known_trace B ⟨fun X Y => (m X.val Y.val).trans (entry_comm _ _)⟩ q ρ
    (fun X Y => (m X.val (K (N Y.val))).trans (k (N X.val) (N Y.val)).symm) (W.comap U.subtype) c
    (fun X a => Subtype.ext (g X.val a)) z
  rw [(Submodule.comapSubtypeEquivOfLe l).finrank_eq] at u
  have v : LinearMap.trace ℚ U ρ = tr K + t * tr (dualMap S ∘ₗ K ∘ₗ S) := by
    have a : (N ∘ₗ U.subtype) ∘ₗ K.rangeRestrict = K + t • (S ∘ₗ (dualMap S ∘ₗ K)) := rfl
    change LinearMap.trace ℚ U (K.rangeRestrict ∘ₗ (N ∘ₗ U.subtype)) = _
    rw [LinearMap.trace_comp_comm',a,map_add,map_smul,LinearMap.trace_comp_comm',smul_eq_mul,
      LinearMap.comp_assoc]
  have w : LinearMap.trace ℚ U (ρ ∘ₗ ρ) = tr (K ∘ₗ K) + 2 * t * entryNorm (K ∘ₗ S) +
      t^2 * tr ((dualMap S ∘ₗ K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ K ∘ₗ S)) := by
    let T := S ∘ₗ (dualMap S ∘ₗ K)
    have d : entryNorm (K ∘ₗ S) = tr ((dualMap S ∘ₗ K) ∘ₗ (K ∘ₗ S)) := by
      rw [norm_trace,dual_comp,s]
    have a : tr (K ∘ₗ T) = entryNorm (K ∘ₗ S) :=
      (LinearMap.trace_comp_comm' (dualMap S ∘ₗ K) (K ∘ₗ S)).trans d.symm
    have e : tr (T ∘ₗ K) = entryNorm (K ∘ₗ S) :=
      (LinearMap.trace_comp_comm' ((dualMap S ∘ₗ K) ∘ₗ K) S).trans d.symm
    have f : tr (T ∘ₗ T) = tr ((dualMap S ∘ₗ K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ K ∘ₗ S)) :=
      LinearMap.trace_comp_comm' ((dualMap S ∘ₗ K) ∘ₗ T) S
    have h : (N ∘ₗ K ∘ₗ N ∘ₗ U.subtype) ∘ₗ K.rangeRestrict = (K + t • T) ∘ₗ (K + t • T) := rfl
    change LinearMap.trace ℚ U (K.rangeRestrict ∘ₗ (N ∘ₗ K ∘ₗ N ∘ₗ U.subtype)) = _
    rw [LinearMap.trace_comp_comm',h]
    simp only [LinearMap.add_comp,LinearMap.comp_add,LinearMap.smul_comp,LinearMap.comp_smul,
      map_add,map_smul,a,e,f,smul_eq_mul]
    ring
  rwa [v,w] at u

theorem diagonal_rank_test (h : G.IsSRGWith 99 14 1 2) {C J L : ℚ}
    (c : entryNorm (Θ ∘ₗ sandwich G ∘ₗ signProjection G) ≤ C)
    (e : tr (doubleMove G ∘ₗ contact G) ≤ J)
    (o : tr (((12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ) ∘ₗ ((12 : ℚ) • Θ + Θ ∘ₗ sandwich G ∘ₗ Θ)) ≤ L)
    (z : ℚ) :
    2 * z * (333403/6 + 2 * tr (Θ ∘ₗ O)) -
      (109857391/72 + 4 * tr (doubleMove G ∘ₗ doubleMove G) + 4 * J +
        3 * ((prismPairs G).card : ℚ) + 1060/3 * tr (negativeLayer G ∘ₗ doubleMove G) +
        tr (positiveLayer G ∘ₗ doubleMove G) + 8 * C + 4 * L) + 165 * (z - 49)^2 ≤
      z^2 * (2079 - Module.finrank ℚ (squareSpace G)) := by
  have a := known_rank (layerMove G 2 1 (265/3) (1/4)) (thinSource G)
    (layer_dual h 2 1 (265/3) (1/4)) zero_le_one (show (49 : ℚ) ≠ 0 by norm_num) (knownSpace G)
    (fun X q => by rw [one_smul]; exact known_value h q) z
  have b : (Module.finrank ℚ (LinearMap.range (layerMove G 2 1 (265/3) (1/4))) : ℚ) ≤
      2079 - Module.finrank ℚ (squareSpace G) := by
    have k : (Module.finrank ℚ (LinearMap.range (layerMove G 2 1 (265/3) (1/4))) : ℚ) +
      Module.finrank ℚ (squareSpace G) ≤ 2079 := by exact_mod_cast layer_range h 2 1 (265/3) (1/4)
    linarith only [k]
  have d : (165 : ℚ) ≤ Module.finrank ℚ (knownSpace G) := by exact_mod_cast known_dimension h
  have m := mul_le_mul_of_nonneg_left b (sq_nonneg z)
  have v := mul_le_mul_of_nonneg_left d (sq_nonneg (z - 49))
  rw [layer_source h,source_compress h,LinearMap.smul_comp,LinearMap.comp_smul,map_smul,map_smul,
    map_smul,compress_trace h,layer_first h,layer_second h,joint_second h] at a
  simp only [smul_eq_mul] at a
  have u := source_scaled h c 2 1 (265/3)
  have j := contact_count h
  linarith only [a,m,v,u,o,e,j]

theorem diagonal_ceiling (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 719 := by
  have t := diagonal_rank_test h (thin_sharp h) (joint_corner h) (hub_edge_square h) (79/2)
  rw [opposite_trace h,positive_layer_trace h,negative_layer_trace h] at t
  by_contra! e
  have k : (720 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  obtain ⟨g,_,d,u⟩ := gap_signs h
  have split (F : Walk G → ℚ) : (∑ w, F w * (1 - flat w)) = (∑ w, F w) - ∑ w, F w * flat w := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  have z : 0 ≤ ∑ w, soleGap (G := G) h w := sum_nonneg fun w _ => by
    unfold soleGap rungValue flat
    split <;> split <;> split <;> norm_num
  have o := run_total h
  rw [split met,split (doubled h)] at o
  linarith only [t,k,g,d,u,z,o,moment_capped h,corner_met h,(fork_total h).2.1,(fork_total h).2.2,
    flat_sole h,flat_wide h,own_flats h,(skew_gaps h).1,(skew_gaps h).2,flat_total h]

theorem diagonal_bounds (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    290 ≤ Module.finrank ℚ (squareSpace G) ∧ Module.finrank ℚ (squareSpace G) ≤ 719 ∧
      59 ≤ Module.finrank ℚ (primitive c) ∧ Module.finrank ℚ (primitive c) ≤ 488 := by
  have t := diagonal_ceiling h
  have u := square_lower_eight h
  have e := primitive_exact h c
  omega

theorem diagonal_periods (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (periodSpace G) ≤ 429 := by
  have t := diagonal_ceiling h
  have k := edge_eight h
  have r := period_rank h
  omega

end Conway99.Correspondence
