module

public import Conway99.ExactMoment

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

def entryPair (X Y : Matrix V V ℚ) : ℚ := ∑ i, ∑ j, X i j * Y i j

local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)
local notation "End'" => Module.End ℚ (Matrix V V ℚ)

section Pair

omit [DecidableEq V]

lemma entry_comm (X Y : Matrix V V ℚ) : entryPair X Y = entryPair Y X := by
  simp only [entryPair,mul_comm]

lemma entry_add (X Y W : Matrix V V ℚ) : entryPair (X + Y) W = entryPair X W + entryPair Y W := by
  simp only [entryPair,Matrix.add_apply,add_mul,sum_add_distrib]

lemma entry_sub (X Y W : Matrix V V ℚ) : entryPair (X - Y) W = entryPair X W - entryPair Y W := by
  simp only [entryPair,Matrix.sub_apply,sub_mul,sum_sub_distrib]

lemma entry_smul (c : ℚ) (X W : Matrix V V ℚ) : entryPair (c • X) W = c * entryPair X W := by
  simp only [entryPair,Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

lemma entry_add_right (X Y W : Matrix V V ℚ) :
    entryPair W (X + Y) = entryPair W X + entryPair W Y := by
  rw [entry_comm,entry_add,entry_comm X,entry_comm Y]

lemma entry_sub_right (X Y W : Matrix V V ℚ) :
    entryPair W (X - Y) = entryPair W X - entryPair W Y := by
  rw [entry_comm,entry_sub,entry_comm X,entry_comm Y]

lemma entry_smul_right (c : ℚ) (X W : Matrix V V ℚ) :
    entryPair W (c • X) = c * entryPair W X := by
  rw [entry_comm,entry_smul,entry_comm]

lemma entry_nonneg (X : Matrix V V ℚ) : 0 ≤ entryPair X X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

lemma entry_zero {X : Matrix V V ℚ} (p : entryPair X X = 0) : X = 0 := by
  ext i j
  have a := (sum_eq_zero_iff_of_nonneg fun i _ =>
    sum_nonneg fun j _ => mul_self_nonneg (X i j)).mp p i (mem_univ _)
  exact mul_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (X i j)).mp a j (mem_univ _))

lemma entry_trace {X : Matrix V V ℚ} (p : X.IsSymm) (Y : Matrix V V ℚ) :
    entryPair X Y = (X * Y).trace := by
  simp only [entryPair,Matrix.trace,diag_apply,Matrix.mul_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [p.apply i j]

lemma entry_transpose (X Y : Matrix V V ℚ) : entryPair Xᵀ Y = entryPair X Yᵀ := by
  rw [entryPair,sum_comm]
  rfl

end Pair

lemma entry_single (i j : V) (X : Matrix V V ℚ) : entryPair (Matrix.single i j 1) X = X i j := by
  rw [entryPair,sum_eq_single i,sum_eq_single j]
  · simp
  · intro b _ e
    simp [e.symm]
  · simp
  · intro a _ e
    exact sum_eq_zero fun b _ => by simp [e.symm]
  · simp

lemma entry_ext {X Y : Matrix V V ℚ} (p : ∀ W, entryPair W X = entryPair W Y) : X = Y := by
  ext i j
  rw [← entry_single i j X,← entry_single i j Y,p]

def dualMap (R : End') : End' where
  toFun X := Matrix.of fun i j => entryPair (R (Matrix.single i j 1)) X
  map_add' X Y := by ext i j; exact entry_add_right _ _ _
  map_smul' c X := by ext i j; exact entry_smul_right _ _ _

lemma dual_pair (R : End') (X Y : Matrix V V ℚ) :
    entryPair (R X) Y = entryPair X (dualMap R Y) := by
  let a : Matrix V V ℚ →ₗ[ℚ] ℚ :=
    { toFun X := entryPair (R X) Y
      map_add' X W := by rw [map_add,entry_add]
      map_smul' c X := by rw [map_smul,entry_smul]; rfl }
  let b : Matrix V V ℚ →ₗ[ℚ] ℚ :=
    { toFun X := entryPair X (dualMap R Y)
      map_add' X W := entry_add _ _ _
      map_smul' c X := entry_smul _ _ _ }
  have e : a = b := by
    refine Matrix.ext_linearMap ℚ fun i j => LinearMap.ext_ring ?_
    change entryPair (R (Matrix.single i j 1)) Y = entryPair (Matrix.single i j 1) (dualMap R Y)
    rw [entry_single]
    rfl
  exact LinearMap.congr_fun e X

lemma dual_unique {R Q : End'} (p : ∀ X Y, entryPair (R X) Y = entryPair X (Q Y)) :
    dualMap R = Q :=
  LinearMap.ext fun Y => entry_ext fun X => by rw [← dual_pair,p]

lemma dual_trace (R : End') : tr (dualMap R) = tr R := by
  rw [trace_entries,trace_entries]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change entryPair (R (Matrix.single i j 1)) (Matrix.single i j 1) = _
  rw [entry_comm,entry_single]

lemma dual_twice (R : End') : dualMap (dualMap R) = R :=
  dual_unique fun X Y => by rw [entry_comm,← dual_pair,entry_comm]

lemma dual_comp (R Q : End') : dualMap (R ∘ₗ Q) = dualMap Q ∘ₗ dualMap R :=
  dual_unique fun X Y => by rw [LinearMap.comp_apply,dual_pair,dual_pair]; rfl

def entryNorm (R : End') : ℚ :=
  ∑ i, ∑ j, entryPair (R (Matrix.single i j 1)) (R (Matrix.single i j 1))

lemma norm_trace (R : End') : entryNorm R = tr (dualMap R ∘ₗ R) := by
  rw [trace_entries]
  rfl

lemma norm_dual (R : End') : entryNorm (dualMap R) = entryNorm R := by
  rw [norm_trace,norm_trace,dual_twice,LinearMap.trace_comp_comm']

lemma projection_shrinks {Q : End'} (p : Q ∘ₗ Q = Q) (s : dualMap Q = Q) (X : Matrix V V ℚ) :
    entryPair (Q X) (Q X) ≤ entryPair X X := by
  have a : entryPair (Q X) X = entryPair (Q X) (Q X) := by
    nth_rw 1 [← p]
    rw [LinearMap.comp_apply,dual_pair,s]
  have n := entry_nonneg (X - Q X)
  rw [entry_sub,entry_sub_right,entry_sub_right,entry_comm X (Q X),a] at n
  linarith only [n]

lemma norm_shrinks {Q : End'} (p : Q ∘ₗ Q = Q) (s : dualMap Q = Q) (R : End') :
    entryNorm (Q ∘ₗ R) ≤ entryNorm R :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => projection_shrinks p s _

theorem weighted_rank (K S : End') (s : dualMap K = K) {t : ℚ} (p : 0 ≤ t) (z : ℚ) :
    2 * z * (tr K + t * tr (dualMap S ∘ₗ K ∘ₗ S)) -
      (tr (K ∘ₗ K) + 2 * t * entryNorm (K ∘ₗ S) +
        t^2 * tr ((dualMap S ∘ₗ K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ K ∘ₗ S))) ≤
      z^2 * Module.finrank ℚ (LinearMap.range K) := by
  let N : End' := LinearMap.id + t • (S ∘ₗ dualMap S)
  let U := LinearMap.range K
  let ρ : Module.End ℚ U := K.rangeRestrict ∘ₗ N ∘ₗ U.subtype
  have k (X Y : Matrix V V ℚ) : entryPair (K X) Y = entryPair X (K Y) := by rw [dual_pair,s]
  have n (X Y : Matrix V V ℚ) : entryPair X (N Y) =
      entryPair X Y + t * entryPair (dualMap S X) (dualMap S Y) := by
    change entryPair X (Y + t • S (dualMap S Y)) = _
    rw [entry_add_right,entry_smul_right,entry_comm X (S _),dual_pair,entry_comm (dualMap S Y)]
  let B : LinearMap.BilinForm ℚ U :=
    { toFun X :=
        { toFun Y := entryPair X.val (N Y.val)
          map_add' Y W := by change entryPair _ (N (Y.val + W.val)) = _; rw [map_add,entry_add_right]
          map_smul' c Y := by
            change entryPair _ (N (c • Y.val)) = _; rw [map_smul,entry_smul_right]; rfl }
      map_add' X Y := LinearMap.ext fun W => entry_add _ _ _
      map_smul' c X := LinearMap.ext fun W => entry_smul _ _ _ }
  have b (X Y : U) : B X Y = entryPair X.val (N Y.val) := rfl
  have y : LinearMap.IsSymm B := ⟨fun X Y => by
    change entryPair X.val (N Y.val) = entryPair Y.val (N X.val)
    rw [n,n,entry_comm X.val,entry_comm (dualMap S X.val)]⟩
  have q (X : U) : 0 ≤ B X X := by
    rw [b,n]
    exact add_nonneg (entry_nonneg _) (mul_nonneg p (entry_nonneg _))
  have q' (X : U) (e : X ≠ 0) : 0 < B X X := by
    refine lt_of_le_of_ne (q X) fun f => e (Subtype.ext (entry_zero ?_))
    rw [b,n] at f
    linarith only [f,entry_nonneg X.val,mul_nonneg p (entry_nonneg (dualMap S X.val))]
  have r (X Y : U) : B X (ρ Y) = B (ρ X) Y := by
    have c : (ρ X).val = K (N X.val) := rfl
    have d : (ρ Y).val = K (N Y.val) := rfl
    have e (X Y : Matrix V V ℚ) : entryPair X (N Y) = entryPair (N X) Y := by
      rw [n,entry_comm (N X),n,entry_comm Y,entry_comm (dualMap S Y)]
    rw [b,b,c,d,e,k]
  have u := trace_bound B y q' ((2*z) • ρ - ρ ∘ₗ ρ) (z^2) fun X => by
    have a := q (z • X - ρ X)
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at a
    rw [← r X X,← r X (ρ X)] at a
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_sub,map_smul,
      smul_eq_mul]
    linarith only [a]
  have v : LinearMap.trace ℚ U ρ = tr (K ∘ₗ N) := by
    change LinearMap.trace ℚ U (K.rangeRestrict ∘ₗ (N ∘ₗ U.subtype)) = _
    rw [LinearMap.trace_comp_comm',LinearMap.comp_assoc,LinearMap.trace_comp_comm']
    rfl
  have w : LinearMap.trace ℚ U (ρ ∘ₗ ρ) = tr ((K ∘ₗ N) ∘ₗ (K ∘ₗ N)) := by
    change LinearMap.trace ℚ U (K.rangeRestrict ∘ₗ (N ∘ₗ K ∘ₗ N ∘ₗ U.subtype)) = _
    rw [LinearMap.trace_comp_comm']
    change tr ((N ∘ₗ K ∘ₗ N) ∘ₗ K) = _
    rw [LinearMap.trace_comp_comm']
    rfl
  have i : tr (K ∘ₗ N) = tr K + t * tr (dualMap S ∘ₗ K ∘ₗ S) := by
    have e : K ∘ₗ N = K + t • ((K ∘ₗ S) ∘ₗ dualMap S) := by
      apply LinearMap.ext; intro X
      change K (X + t • S (dualMap S X)) = _
      rw [map_add,map_smul]; rfl
    rw [e,map_add,map_smul,LinearMap.trace_comp_comm',smul_eq_mul]
  have j : tr ((K ∘ₗ N) ∘ₗ (K ∘ₗ N)) = tr (K ∘ₗ K) + 2 * t * entryNorm (K ∘ₗ S) +
      t^2 * tr ((dualMap S ∘ₗ K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ K ∘ₗ S)) := by
    have e : (K ∘ₗ N) ∘ₗ (K ∘ₗ N) = K ∘ₗ K + t • ((K ∘ₗ K ∘ₗ S) ∘ₗ dualMap S) +
        t • ((K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ K)) +
        t^2 • ((K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ (K ∘ₗ S) ∘ₗ dualMap S)) := by
      apply LinearMap.ext; intro X
      change K (K (X + t • S (dualMap S X)) + t • S (dualMap S (K (X + t • S (dualMap S X))))) = _
      simp only [map_add,map_smul,smul_add,smul_smul,LinearMap.add_apply,LinearMap.smul_apply,
        LinearMap.comp_apply,pow_two]
      abel
    have f : tr ((K ∘ₗ K ∘ₗ S) ∘ₗ dualMap S) = entryNorm (K ∘ₗ S) := by
      rw [norm_trace,dual_comp,s,LinearMap.trace_comp_comm']
      rfl
    have g : tr ((K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ K)) = entryNorm (K ∘ₗ S) := by
      rw [norm_trace,dual_comp,s,LinearMap.trace_comp_comm']
    have l : tr ((K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ (K ∘ₗ S) ∘ₗ dualMap S)) =
        tr ((dualMap S ∘ₗ K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ K ∘ₗ S)) := by
      rw [LinearMap.trace_comp_comm']
      change tr (((dualMap S ∘ₗ K ∘ₗ S) ∘ₗ dualMap S) ∘ₗ (K ∘ₗ S)) = _
      rfl
    rw [e,map_add,map_add,map_add,map_smul,map_smul,map_smul,f,g,l]
    simp only [smul_eq_mul]
    ring
  have a := map_sub (LinearMap.trace ℚ U) ((2*z) • ρ) (ρ ∘ₗ ρ)
  have c := map_smul (LinearMap.trace ℚ U) (2*z) ρ
  rw [smul_eq_mul,v,i] at c
  rw [c,w,j] at a
  exact a.symm.trans_le u

end Conway99.Correspondence
