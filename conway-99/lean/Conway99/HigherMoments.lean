module

public import Conway99.EntryTrace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)
local notation "End'" => Module.End ℚ (Matrix V V ℚ)

lemma entry_dual_self {K : End'} (s : dualMap K = K) (X Y : Matrix V V ℚ) :
    entryPair (K X) Y = entryPair X (K Y) := by
  rw [dual_pair,s]

lemma psd_ker_iff {K : End'} (s : dualMap K = K) (p : ∀ X, 0 ≤ entryPair X (K X))
    (X : Matrix V V ℚ) : K X = 0 ↔ entryPair X (K X) = 0 := by
  refine ⟨fun h => by rw [h]; simp [entryPair], fun h => ?_⟩
  refine entry_ext fun Z => ?_
  have z : entryPair Z 0 = 0 := by simp [entryPair]
  rw [z]
  by_contra n
  let a := entryPair Z (K Z) + 1
  have ha : 0 < a := by linarith only [p Z]
  let t : ℚ := -(entryPair Z (K X)) / a
  have q := p (X + t • Z)
  rw [map_add,map_smul,entry_add,entry_add_right,entry_add_right,entry_smul,entry_smul_right,
    entry_smul,entry_smul_right,entry_comm X (K Z),entry_dual_self s Z X,h] at q
  have e : t * (entryPair Z (K X)) + (t * (entryPair Z (K X)) + t * (t * entryPair Z (K Z))) ≤
      t * (2 * entryPair Z (K X) + t * a) := by
    have b : 0 ≤ t * t := mul_self_nonneg t
    nlinarith only [b]
  have w : 2 * entryPair Z (K X) + t * a = entryPair Z (K X) := by
    dsimp [t]
    field_simp [ha.ne']
    ring
  rw [w] at e
  have neg : t * entryPair Z (K X) < 0 := by
    dsimp [t]
    rw [div_mul_eq_mul_div,neg_mul]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_self_pos.mpr n)) ha
  linarith only [q,e,neg]

omit [DecidableEq V] in
lemma range_trace_bound (K T : End') (c : ℚ)
    (t : ∀ X ∈ LinearMap.range K, entryPair X (K (T X)) ≤ c * entryPair X X) :
    tr (K ∘ₗ T) ≤ c * Module.finrank ℚ (LinearMap.range K) := by
  let U := LinearMap.range K
  let B : LinearMap.BilinForm ℚ U :=
    { toFun X :=
        { toFun Y := entryPair X.val Y.val
          map_add' Y W := entry_add_right _ _ _
          map_smul' r Y := entry_smul_right r _ _ }
      map_add' X Y := LinearMap.ext fun W => entry_add _ _ _
      map_smul' r X := LinearMap.ext fun W => entry_smul r _ _ }
  have sb : LinearMap.IsSymm B := ⟨fun X Y => entry_comm X.val Y.val⟩
  have pb (X : U) (n : X ≠ 0) : 0 < B X X :=
    lt_of_le_of_ne (entry_nonneg X.val) fun e => n (Subtype.ext (entry_zero e.symm))
  have d : K ∘ₗ T = U.subtype ∘ₗ (K.rangeRestrict ∘ₗ T) := rfl
  rw [d,LinearMap.trace_comp_comm']
  exact trace_bound B sb pb _ c fun X => t X.val X.property

theorem quad_rank_bound (K : End') (s : dualMap K = K) (z : ℚ) :
    2 * z * tr K - tr (K ∘ₗ K) ≤ z^2 * Module.finrank ℚ (LinearMap.range K) := by
  let T : End' := (2 * z) • LinearMap.id - K
  have t := range_trace_bound K T (z^2) fun X _ => by
    have n := entry_nonneg (z • X - K X)
    rw [entry_sub,entry_sub_right,entry_sub_right,entry_smul,entry_smul_right,entry_smul,
      entry_smul_right,entry_comm (K X) X,entry_dual_self s X (K X)] at n
    simp only [T,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,
      entry_sub_right,entry_smul_right]
    linarith only [n]
  simp only [T,LinearMap.comp_sub,LinearMap.comp_smul,LinearMap.comp_id,map_sub,map_smul,
    smul_eq_mul] at t
  exact t

omit [Fintype V] [DecidableEq V] in
theorem quad_bound_ceiling {s1 s2 : ℚ} (hs2 : 0 < s2) (z : ℚ) :
    2 * z * s1 - s2 ≤ z^2 * (s1^2 / s2) := by
  have h : 0 ≤ (z * s1 - s2)^2 / s2 := div_nonneg (sq_nonneg _) hs2.le
  have e : z^2 * (s1^2 / s2) - (2 * z * s1 - s2) = (z * s1 - s2)^2 / s2 := by
    field_simp [hs2.ne']
    ring
  linarith only [h,e]

theorem cubic_rank_bound (K : End') (s : dualMap K = K)
    (u : ∀ X, entryPair X (K X) ≤ entryPair X X) (a : ℚ) :
    (1 + 2 * a) * tr K - (a^2 + 2 * a) * tr (K ∘ₗ K) + a^2 * tr (K ∘ₗ K ∘ₗ K) ≤
      Module.finrank ℚ (LinearMap.range K) := by
  let T : End' := (1 + 2 * a) • LinearMap.id - (a^2 + 2 * a) • K + a^2 • (K ∘ₗ K)
  have t := range_trace_bound K T 1 fun X _ => by
    let Y := X - a • K X
    have n := u Y
    have k1 : entryPair Y Y = entryPair X X - 2 * a * entryPair X (K X) +
        a^2 * entryPair X (K (K X)) := by
      dsimp [Y]
      rw [entry_sub,entry_sub_right,entry_sub_right,entry_smul,entry_smul_right,entry_smul,
        entry_smul_right,entry_comm (K X) X,entry_dual_self s X (K X)]
      ring
    have k2 : entryPair Y (K Y) = entryPair X (K X) - 2 * a * entryPair X (K (K X)) +
        a^2 * entryPair X (K (K (K X))) := by
      dsimp [Y]
      rw [map_sub,map_smul,entry_sub,entry_sub_right,entry_sub_right,entry_smul,entry_smul_right,
        entry_smul,entry_smul_right,entry_dual_self s X (K X),entry_dual_self s X (K (K X))]
      ring
    rw [k1,k2] at n
    simp only [T,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.comp_apply,map_add,map_sub,map_smul,entry_add_right,entry_sub_right,
      entry_smul_right,one_mul]
    linarith only [n]
  simp only [T,LinearMap.comp_add,LinearMap.comp_sub,LinearMap.comp_smul,LinearMap.comp_id,
    map_add,map_sub,map_smul,smul_eq_mul,one_mul] at t
  exact t

theorem quartic_rank_bound (K : End') (s : dualMap K = K) (a b : ℚ) :
    2 * a * tr K - (a^2 - 2 * b) * tr (K ∘ₗ K) - 2 * a * b * tr (K ∘ₗ K ∘ₗ K) -
      b^2 * tr (K ∘ₗ K ∘ₗ K ∘ₗ K) ≤ Module.finrank ℚ (LinearMap.range K) := by
  let T : End' := (2 * a) • LinearMap.id - (a^2 - 2 * b) • K - (2 * a * b) • (K ∘ₗ K) -
    b^2 • (K ∘ₗ K ∘ₗ K)
  have t := range_trace_bound K T 1 fun X _ => by
    let Y := X - a • K X - b • K (K X)
    have n := entry_nonneg Y
    have d1 : entryPair (K X) X = entryPair X (K X) := entry_comm _ _
    have d2 : entryPair (K (K X)) X = entryPair X (K (K X)) := entry_comm _ _
    have d3 : entryPair (K X) (K X) = entryPair X (K (K X)) := entry_dual_self s X (K X)
    have d4 : entryPair (K X) (K (K X)) = entryPair X (K (K (K X))) := entry_dual_self s X (K (K X))
    have d5 : entryPair (K (K X)) (K X) = entryPair X (K (K (K X))) := by rw [entry_comm,d4]
    have d6 : entryPair (K (K X)) (K (K X)) = entryPair X (K (K (K (K X)))) := by
      rw [entry_dual_self s (K X) (K (K X)),entry_dual_self s X (K (K (K X)))]
    dsimp [Y] at n
    simp only [entry_sub,entry_sub_right,entry_smul,entry_smul_right,d1,d2,d3,d4,d5,d6] at n
    simp only [T,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.comp_apply,
      map_sub,map_smul,entry_sub_right,entry_smul_right,one_mul]
    linarith only [n]
  simp only [T,LinearMap.comp_sub,LinearMap.comp_smul,LinearMap.comp_id,map_sub,map_smul,
    smul_eq_mul,one_mul] at t
  exact t

theorem quintic_rank_bound (K : End') (s : dualMap K = K)
    (u : ∀ X, entryPair X (K X) ≤ entryPair X X) (a b : ℚ) :
    (1 + 2 * a) * tr K - (a^2 + 2 * a - 2 * b) * tr (K ∘ₗ K) -
      (2 * a * b - a^2 + 2 * b) * tr (K ∘ₗ K ∘ₗ K) -
      (b^2 - 2 * a * b) * tr (K ∘ₗ K ∘ₗ K ∘ₗ K) +
      b^2 * tr (K ∘ₗ K ∘ₗ K ∘ₗ K ∘ₗ K) ≤ Module.finrank ℚ (LinearMap.range K) := by
  let T : End' := (1 + 2 * a) • LinearMap.id - (a^2 + 2 * a - 2 * b) • K -
    (2 * a * b - a^2 + 2 * b) • (K ∘ₗ K) - (b^2 - 2 * a * b) • (K ∘ₗ K ∘ₗ K) +
    b^2 • (K ∘ₗ K ∘ₗ K ∘ₗ K)
  have t := range_trace_bound K T 1 fun X _ => by
    let Y := X - a • K X - b • K (K X)
    have n := u Y
    have d1 : entryPair (K X) X = entryPair X (K X) := entry_comm _ _
    have d2 : entryPair (K (K X)) X = entryPair X (K (K X)) := entry_comm _ _
    have d3 : entryPair (K X) (K X) = entryPair X (K (K X)) := entry_dual_self s X (K X)
    have d4 : entryPair (K X) (K (K X)) = entryPair X (K (K (K X))) := entry_dual_self s X (K (K X))
    have d5 : entryPair (K (K X)) (K X) = entryPair X (K (K (K X))) := by rw [entry_comm,d4]
    have d6 : entryPair (K (K X)) (K (K X)) = entryPair X (K (K (K (K X)))) := by
      rw [entry_dual_self s (K X) (K (K X)),entry_dual_self s X (K (K (K X)))]
    have d7 : entryPair (K X) (K (K (K X))) = entryPair X (K (K (K (K X)))) :=
      entry_dual_self s X _
    have d8 : entryPair (K (K X)) (K (K (K X))) = entryPair X (K (K (K (K (K X))))) := by
      rw [entry_dual_self s (K X) _,entry_dual_self s X _]
    dsimp [Y] at n
    simp only [map_sub,map_smul,entry_sub,entry_sub_right,entry_smul,entry_smul_right,
      d1,d2,d3,d4,d5,d6,d7,d8] at n
    simp only [T,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.comp_apply,map_add,map_sub,map_smul,entry_add_right,entry_sub_right,
      entry_smul_right,one_mul]
    linarith only [n]
  simp only [T,LinearMap.comp_add,LinearMap.comp_sub,LinearMap.comp_smul,LinearMap.comp_id,
    map_add,map_sub,map_smul,smul_eq_mul,one_mul] at t
  exact t

theorem sextic_rank_bound (K : End') (s : dualMap K = K) (a b c : ℚ) :
    2 * a * tr K - (a^2 - 2 * b) * tr (K ∘ₗ K) - (2 * a * b - 2 * c) * tr (K ∘ₗ K ∘ₗ K) -
      (b^2 + 2 * a * c) * tr (K ∘ₗ K ∘ₗ K ∘ₗ K) - 2 * b * c * tr (K ∘ₗ K ∘ₗ K ∘ₗ K ∘ₗ K) -
      c^2 * tr (K ∘ₗ K ∘ₗ K ∘ₗ K ∘ₗ K ∘ₗ K) ≤ Module.finrank ℚ (LinearMap.range K) := by
  let T : End' := (2 * a) • LinearMap.id - (a^2 - 2 * b) • K - (2 * a * b - 2 * c) • (K ∘ₗ K) -
    (b^2 + 2 * a * c) • (K ∘ₗ K ∘ₗ K) - (2 * b * c) • (K ∘ₗ K ∘ₗ K ∘ₗ K) -
    c^2 • (K ∘ₗ K ∘ₗ K ∘ₗ K ∘ₗ K)
  have t := range_trace_bound K T 1 fun X _ => by
    let Y := X - a • K X - b • K (K X) - c • K (K (K X))
    have n := entry_nonneg Y
    have k1 (Z : Matrix V V ℚ) : entryPair (K X) Z = entryPair X (K Z) := entry_dual_self s X Z
    have k2 (Z : Matrix V V ℚ) : entryPair (K (K X)) Z = entryPair X (K (K Z)) := by
      rw [entry_dual_self s (K X) Z,entry_dual_self s X (K Z)]
    have k3 (Z : Matrix V V ℚ) : entryPair (K (K (K X))) Z = entryPair X (K (K (K Z))) := by
      rw [entry_dual_self s (K (K X)) Z,k2 (K Z)]
    dsimp [Y] at n
    simp only [entry_sub,entry_sub_right,entry_smul,entry_smul_right,k1,k2,k3] at n
    simp only [T,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.comp_apply,
      map_sub,map_smul,entry_sub_right,entry_smul_right,one_mul]
    linarith only [n]
  simp only [T,LinearMap.comp_sub,LinearMap.comp_smul,LinearMap.comp_id,map_sub,map_smul,
    smul_eq_mul,one_mul] at t
  exact t

def energyForm (K : End') (U : Submodule ℚ (Matrix V V ℚ)) : LinearMap.BilinForm ℚ U where
  toFun X :=
    { toFun Y := entryPair X.val (K Y.val)
      map_add' Y W := by change entryPair _ (K (Y.val + W.val)) = _; rw [map_add,entry_add_right]
      map_smul' r Y := by
        change entryPair _ (K (r • Y.val)) = _; rw [map_smul,entry_smul_right]; rfl }
  map_add' X Y := LinearMap.ext fun W => entry_add _ _ _
  map_smul' r X := LinearMap.ext fun W => entry_smul r _ _

lemma energyForm_symm {K : End'} (s : dualMap K = K) (U : Submodule ℚ (Matrix V V ℚ)) :
    LinearMap.IsSymm (energyForm K U) :=
  ⟨fun X Y => by
    change entryPair X.val (K Y.val) = entryPair Y.val (K X.val)
    rw [entry_comm,entry_dual_self s]⟩

noncomputable def schurBasis {K : End'} (s : dualMap K = K) (U : Submodule ℚ (Matrix V V ℚ)) :
    Module.Basis (Fin (Module.finrank ℚ U)) ℚ U :=
  letI : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  Classical.choose (LinearMap.BilinForm.exists_orthogonal_basis (energyForm_symm s U))

lemma schurBasis_orth {K : End'} (s : dualMap K = K) (U : Submodule ℚ (Matrix V V ℚ))
    {i j : Fin (Module.finrank ℚ U)} (n : i ≠ j) :
    entryPair (schurBasis s U i).val (K (schurBasis s U j).val) = 0 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact Classical.choose_spec (LinearMap.BilinForm.exists_orthogonal_basis (energyForm_symm s U)) n

noncomputable def schurProj {K : End'} (s : dualMap K = K) (U : Submodule ℚ (Matrix V V ℚ)) : End' where
  toFun X := ∑ i, (entryPair (schurBasis s U i).val (K X) /
    entryPair (schurBasis s U i).val (K (schurBasis s U i).val)) • (schurBasis s U i).val
  map_add' X Y := by
    simp only [map_add,entry_add_right,add_div,add_smul,sum_add_distrib]
  map_smul' r X := by
    simp only [map_smul,entry_smul_right,mul_div_assoc,RingHom.id_apply,smul_sum,smul_smul]

noncomputable def schurComplement {K : End'} (s : dualMap K = K) (U : Submodule ℚ (Matrix V V ℚ)) :
    End' :=
  K - K ∘ₗ schurProj s U

lemma schurProj_mem {K : End'} (s : dualMap K = K) (U : Submodule ℚ (Matrix V V ℚ))
    (X : Matrix V V ℚ) : schurProj s U X ∈ U := by
  change ∑ i, _ • (schurBasis s U i).val ∈ U
  exact U.sum_mem fun i _ => U.smul_mem _ (schurBasis s U i).property

lemma schurProj_id {K : End'} (s : dualMap K = K) (U : Submodule ℚ (Matrix V V ℚ))
    (hU : ∀ X ∈ U, X ≠ 0 → 0 < entryPair X (K X)) {X : Matrix V V ℚ} (m : X ∈ U) :
    schurProj s U X = X := by
  let b := schurBasis s U
  have e : X = ∑ j, b.repr ⟨X,m⟩ j • (b j).val := by
    have r := congrArg Subtype.val (b.sum_repr ⟨X,m⟩).symm
    simpa only [Submodule.coe_sum,SetLike.val_smul] using r
  have c (i : Fin (Module.finrank ℚ U)) :
      entryPair (b i).val (K X) / entryPair (b i).val (K (b i).val) = b.repr ⟨X,m⟩ i := by
    have pos : 0 < entryPair (b i).val (K (b i).val) :=
      hU (b i).val (b i).property (fun z => b.ne_zero i (Subtype.ext z))
    have w : entryPair (b i).val (K X) = b.repr ⟨X,m⟩ i * entryPair (b i).val (K (b i).val) := by
      conv_lhs => rw [e]
      rw [map_sum]
      have ls : entryPair (b i).val (∑ j, K (b.repr ⟨X,m⟩ j • (b j).val)) =
          ∑ j, b.repr ⟨X,m⟩ j * entryPair (b i).val (K (b j).val) := by
        have aux : ∀ (t : Finset (Fin (Module.finrank ℚ U))) (f : Fin (Module.finrank ℚ U) → Matrix V V ℚ),
            entryPair (b i).val (∑ j ∈ t, f j) = ∑ j ∈ t, entryPair (b i).val (f j) := by
          intro t f
          induction t using Finset.induction with
          | empty => simp [entryPair]
          | insert a t ha ih => rw [sum_insert ha,sum_insert ha,entry_add_right,ih]
        rw [aux]
        exact sum_congr rfl fun j _ => by rw [map_smul,entry_smul_right]
      rw [ls,sum_eq_single i]
      · intro j _ n
        rw [schurBasis_orth s U n.symm,mul_zero]
      · simp
    rw [w,mul_div_cancel_right₀ _ pos.ne']
  change ∑ i, (entryPair (b i).val (K X) / entryPair (b i).val (K (b i).val)) • (b i).val = X
  simp only [c]
  exact e.symm

lemma schur_orth {K : End'} (s : dualMap K = K) (U : Submodule ℚ (Matrix V V ℚ))
    (hU : ∀ X ∈ U, X ≠ 0 → 0 < entryPair X (K X)) {Y : Matrix V V ℚ} (m : Y ∈ U)
    (X : Matrix V V ℚ) : entryPair Y (schurComplement s U X) = 0 := by
  let b := schurBasis s U
  have hbi (i : Fin (Module.finrank ℚ U)) : entryPair (b i).val (schurComplement s U X) = 0 := by
    have pos : 0 < entryPair (b i).val (K (b i).val) :=
      hU (b i).val (b i).property (fun z => b.ne_zero i (Subtype.ext z))
    have aux : ∀ (t : Finset (Fin (Module.finrank ℚ U))) (f : Fin (Module.finrank ℚ U) → Matrix V V ℚ),
        entryPair (b i).val (∑ j ∈ t, f j) = ∑ j ∈ t, entryPair (b i).val (f j) := by
      intro t f
      induction t using Finset.induction with
      | empty => simp [entryPair]
      | insert a t ha ih => rw [sum_insert ha,sum_insert ha,entry_add_right,ih]
    change entryPair (b i).val (K X - K (∑ j, (entryPair (b j).val (K X) /
      entryPair (b j).val (K (b j).val)) • (b j).val)) = 0
    rw [entry_sub_right,map_sum,aux]
    have r : (∑ j, entryPair (b i).val (K ((entryPair (b j).val (K X) /
        entryPair (b j).val (K (b j).val)) • (b j).val))) = entryPair (b i).val (K X) := by
      rw [sum_eq_single i]
      · rw [map_smul,entry_smul_right,div_mul_cancel₀ _ pos.ne']
      · intro j _ n
        rw [map_smul,entry_smul_right,schurBasis_orth s U n.symm,mul_zero]
      · simp
    rw [r,sub_self]
  have e : Y = ∑ i, b.repr ⟨Y,m⟩ i • (b i).val := by
    have r := congrArg Subtype.val (b.sum_repr ⟨Y,m⟩).symm
    simpa only [Submodule.coe_sum,SetLike.val_smul] using r
  have aux2 : ∀ (t : Finset (Fin (Module.finrank ℚ U))) (f : Fin (Module.finrank ℚ U) → Matrix V V ℚ),
      entryPair (∑ j ∈ t, f j) (schurComplement s U X) =
      ∑ j ∈ t, entryPair (f j) (schurComplement s U X) := by
    intro t f
    induction t using Finset.induction with
    | empty => simp [entryPair]
    | insert a t ha ih => rw [sum_insert ha,sum_insert ha,entry_add,ih]
  rw [e,aux2]
  exact sum_eq_zero fun i _ => by rw [entry_smul,hbi i,mul_zero]

lemma schur_dual {K : End'} (s : dualMap K = K) (U : Submodule ℚ (Matrix V V ℚ)) :
    dualMap (schurComplement s U) = schurComplement s U := by
  let b := schurBasis s U
  have aux : ∀ (W : Matrix V V ℚ) (t : Finset (Fin (Module.finrank ℚ U)))
      (f : Fin (Module.finrank ℚ U) → Matrix V V ℚ),
      entryPair W (∑ j ∈ t, f j) = ∑ j ∈ t, entryPair W (f j) := by
    intro W t f
    induction t using Finset.induction with
    | empty => simp [entryPair]
    | insert a t ha ih => rw [sum_insert ha,sum_insert ha,entry_add_right,ih]
  have auxl : ∀ (W : Matrix V V ℚ) (t : Finset (Fin (Module.finrank ℚ U)))
      (f : Fin (Module.finrank ℚ U) → Matrix V V ℚ),
      entryPair (∑ j ∈ t, f j) W = ∑ j ∈ t, entryPair (f j) W := by
    intro W t f
    induction t using Finset.induction with
    | empty => simp [entryPair]
    | insert a t ha ih => rw [sum_insert ha,sum_insert ha,entry_add,ih]
  refine dual_unique fun X Y => ?_
  change entryPair (K X - K (∑ i, (entryPair (b i).val (K X) /
      entryPair (b i).val (K (b i).val)) • (b i).val)) Y =
    entryPair X (K Y - K (∑ i, (entryPair (b i).val (K Y) /
      entryPair (b i).val (K (b i).val)) • (b i).val))
  rw [entry_sub,entry_sub_right,entry_dual_self s X Y,map_sum,map_sum,auxl,aux]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,entry_smul,entry_smul_right,entry_dual_self s (b i).val Y,
    entry_comm X (K (b i).val),entry_dual_self s (b i).val X]
  ring

lemma schur_energy {K : End'} (s : dualMap K = K) (U : Submodule ℚ (Matrix V V ℚ))
    (hU : ∀ X ∈ U, X ≠ 0 → 0 < entryPair X (K X)) (X : Matrix V V ℚ) :
    entryPair X (schurComplement s U X) =
      entryPair (X - schurProj s U X) (K (X - schurProj s U X)) := by
  have o := schur_orth s U hU (schurProj_mem s U X) X
  change entryPair X (K X - K (schurProj s U X)) = _
  rw [map_sub,entry_sub]
  have e : entryPair (schurProj s U X) (K X - K (schurProj s U X)) = 0 := o
  linarith only [e]

lemma schur_nonneg {K : End'} (s : dualMap K = K) (p : ∀ X, 0 ≤ entryPair X (K X))
    (U : Submodule ℚ (Matrix V V ℚ)) (hU : ∀ X ∈ U, X ≠ 0 → 0 < entryPair X (K X))
    (X : Matrix V V ℚ) : 0 ≤ entryPair X (schurComplement s U X) := by
  rw [schur_energy s U hU]
  exact p _

lemma schur_le {K : End'} (s : dualMap K = K) (p : ∀ X, 0 ≤ entryPair X (K X))
    (U : Submodule ℚ (Matrix V V ℚ)) (hU : ∀ X ∈ U, X ≠ 0 → 0 < entryPair X (K X))
    (X : Matrix V V ℚ) : entryPair X (schurComplement s U X) ≤ entryPair X (K X) := by
  have a := schur_energy s U hU X
  have o := schur_orth s U hU (schurProj_mem s U X) X
  have d : entryPair (schurProj s U X) (K X) =
      entryPair (schurProj s U X) (K (schurProj s U X)) := by
    have e : entryPair (schurProj s U X) (K X - K (schurProj s U X)) = 0 := o
    rw [entry_sub_right] at e
    linarith only [e]
  have q : entryPair X (K (schurProj s U X)) =
      entryPair (schurProj s U X) (K (schurProj s U X)) := by
    rw [← entry_dual_self s X,entry_comm,d]
  change entryPair X (K X - K (schurProj s U X)) ≤ _
  rw [entry_sub_right,q]
  linarith only [p (schurProj s U X)]

lemma schur_ker {K : End'} (s : dualMap K = K) (p : ∀ X, 0 ≤ entryPair X (K X))
    (U : Submodule ℚ (Matrix V V ℚ)) (hU : ∀ X ∈ U, X ≠ 0 → 0 < entryPair X (K X)) :
    LinearMap.ker (schurComplement s U) = LinearMap.ker K ⊔ U := by
  ext X
  simp only [LinearMap.mem_ker,Submodule.mem_sup]
  constructor
  · intro z
    have e : entryPair (X - schurProj s U X) (K (X - schurProj s U X)) = 0 := by
      rw [← schur_energy s U hU,z]
      simp [entryPair]
    exact ⟨X - schurProj s U X,(psd_ker_iff s p _).mpr e,schurProj s U X,schurProj_mem s U X,
      sub_add_cancel _ _⟩
  · rintro ⟨Y,hY,Z,hZ,rfl⟩
    change K (Y + Z) - K (schurProj s U (Y + Z)) = 0
    have py : schurProj s U Y = 0 := by
      change ∑ i, (entryPair (schurBasis s U i).val (K Y) / _) • _ = 0
      refine sum_eq_zero fun i _ => ?_
      rw [hY]
      have z : entryPair (schurBasis s U i).val 0 = 0 := by simp [entryPair]
      rw [z,zero_div,zero_smul]
    rw [map_add,map_add,py,zero_add,schurProj_id s U hU hZ,hY,zero_add,sub_self]

theorem schur_rank_eq {K : End'} (s : dualMap K = K) (p : ∀ X, 0 ≤ entryPair X (K X))
    (U : Submodule ℚ (Matrix V V ℚ)) (hU : ∀ X ∈ U, X ≠ 0 → 0 < entryPair X (K X)) :
    Module.finrank ℚ (LinearMap.range K) =
      Module.finrank ℚ U + Module.finrank ℚ (LinearMap.range (schurComplement s U)) := by
  have d : LinearMap.ker K ⊓ U = ⊥ := by
    rw [eq_bot_iff]
    intro X ⟨hK,hM⟩
    by_contra n
    have n' : X ≠ 0 := n
    have pos := hU X hM n'
    have hK' : K X = 0 := hK
    rw [hK'] at pos
    have z : entryPair X 0 = 0 := by simp [entryPair]
    linarith only [pos,z]
  have rkK := LinearMap.finrank_range_add_finrank_ker K
  have rkS := LinearMap.finrank_range_add_finrank_ker (schurComplement s U)
  have sup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker K) U
  rw [d,finrank_bot,add_zero,← schur_ker s p U hU] at sup
  omega

theorem schur_quad_bound {K : End'} (s : dualMap K = K) (p : ∀ X, 0 ≤ entryPair X (K X))
    (U : Submodule ℚ (Matrix V V ℚ)) (hU : ∀ X ∈ U, X ≠ 0 → 0 < entryPair X (K X)) (z : ℚ) :
    z^2 * Module.finrank ℚ U + 2 * z * tr (schurComplement s U) -
      tr (schurComplement s U ∘ₗ schurComplement s U) ≤
      z^2 * Module.finrank ℚ (LinearMap.range K) := by
  have q := quad_rank_bound (schurComplement s U) (schur_dual s U) z
  have r : (Module.finrank ℚ (LinearMap.range K) : ℚ) =
      Module.finrank ℚ U + Module.finrank ℚ (LinearMap.range (schurComplement s U)) := by
    exact_mod_cast schur_rank_eq s p U hU
  rw [r]
  linarith only [q]

theorem schur_cubic_bound {K : End'} (s : dualMap K = K) (p : ∀ X, 0 ≤ entryPair X (K X))
    (u : ∀ X, entryPair X (K X) ≤ entryPair X X)
    (U : Submodule ℚ (Matrix V V ℚ)) (hU : ∀ X ∈ U, X ≠ 0 → 0 < entryPair X (K X)) (a : ℚ) :
    Module.finrank ℚ U + (1 + 2 * a) * tr (schurComplement s U) -
      (a^2 + 2 * a) * tr (schurComplement s U ∘ₗ schurComplement s U) +
      a^2 * tr (schurComplement s U ∘ₗ schurComplement s U ∘ₗ schurComplement s U) ≤
      Module.finrank ℚ (LinearMap.range K) := by
  have c := cubic_rank_bound (schurComplement s U) (schur_dual s U)
    (fun X => (schur_le s p U hU X).trans (u X)) a
  have r : (Module.finrank ℚ (LinearMap.range K) : ℚ) =
      Module.finrank ℚ U + Module.finrank ℚ (LinearMap.range (schurComplement s U)) := by
    exact_mod_cast schur_rank_eq s p U hU
  rw [r]
  linarith only [c]

theorem schur_quartic_bound {K : End'} (s : dualMap K = K) (p : ∀ X, 0 ≤ entryPair X (K X))
    (U : Submodule ℚ (Matrix V V ℚ)) (hU : ∀ X ∈ U, X ≠ 0 → 0 < entryPair X (K X)) (a b : ℚ) :
    Module.finrank ℚ U + 2 * a * tr (schurComplement s U) -
      (a^2 - 2 * b) * tr (schurComplement s U ∘ₗ schurComplement s U) -
      2 * a * b * tr (schurComplement s U ∘ₗ schurComplement s U ∘ₗ schurComplement s U) -
      b^2 * tr (schurComplement s U ∘ₗ schurComplement s U ∘ₗ schurComplement s U ∘ₗ
        schurComplement s U) ≤ Module.finrank ℚ (LinearMap.range K) := by
  have c := quartic_rank_bound (schurComplement s U) (schur_dual s U) a b
  have r : (Module.finrank ℚ (LinearMap.range K) : ℚ) =
      Module.finrank ℚ U + Module.finrank ℚ (LinearMap.range (schurComplement s U)) := by
    exact_mod_cast schur_rank_eq s p U hU
  rw [r]
  linarith only [c]

end Conway99.Correspondence
