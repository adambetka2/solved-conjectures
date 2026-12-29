module

public import Conway99.MultiaffineCrossings
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Matrix Equiv

section Definitions

def quarterR (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]

lemma quarterR_transpose (R : Type*) [Ring R] : (quarterR R)ᵀ = -quarterR R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarterR]

lemma quarterR_sq (R : Type*) [Ring R] : quarterR R * quarterR R = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarterR, Matrix.mul_apply, Fin.sum_univ_two]

def evenIdx {m : ℕ} (k : Fin m) : Fin (2 * m) := ⟨2 * k.1, by omega⟩

def oddIdx {m : ℕ} (k : Fin m) : Fin (2 * m) := ⟨2 * k.1 + 1, by omega⟩

@[simp] lemma evenIdx_val {m : ℕ} (k : Fin m) : (evenIdx k).1 = 2 * k.1 := rfl

@[simp] lemma oddIdx_val {m : ℕ} (k : Fin m) : (oddIdx k).1 = 2 * k.1 + 1 := rfl

def fin0 {m : ℕ} : Fin (2 * (m + 1)) := ⟨0, by omega⟩

def fin1 {m : ℕ} : Fin (2 * (m + 1)) := ⟨1, by omega⟩

def shift2 {m : ℕ} (j : Fin (2 * m)) : Fin (2 * (m + 1)) := ⟨j.1 + 2, by omega⟩

@[simp] lemma fin0_val {m : ℕ} : (fin0 (m := m)).1 = 0 := rfl

@[simp] lemma fin1_val {m : ℕ} : (fin1 (m := m)).1 = 1 := rfl

@[simp] lemma shift2_val {m : ℕ} (j : Fin (2 * m)) : (shift2 j).1 = j.1 + 2 := rfl

lemma fin0_ne_fin1 {m : ℕ} : (fin0 (m := m)) ≠ fin1 :=
  Fin.ne_of_val_ne (by simp)

def pfaffianSum {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) : R :=
  ∑ σ : Perm (Fin (2 * m)),
    (Perm.sign σ : ℤ) • ∏ k : Fin m, M (σ (evenIdx k)) (σ (oddIdx k))

def pfaffian {m : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) : R :=
  algebraMap ℚ R (((2 ^ m * m.factorial : ℕ) : ℚ)⁻¹) * pfaffianSum M

lemma pfaffian_map {m : ℕ} {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (hf : ∀ q : ℚ, f (algebraMap ℚ R q) = algebraMap ℚ S q)
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    f (pfaffian M) = pfaffian (M.map f) := by
  unfold pfaffian pfaffianSum
  rw [map_mul, hf, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, map_prod]
  rfl

lemma pfaffian_eval {m : ℕ} {ι : Type*} (t : ι → ℝ)
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) (MvPolynomial ι ℝ)) :
    MvPolynomial.eval t (pfaffian M) = pfaffian (M.map (MvPolynomial.eval t)) := by
  refine pfaffian_map (MvPolynomial.eval t) (fun q => ?_) M
  change MvPolynomial.eval t (MvPolynomial.C (algebraMap ℚ ℝ q)) = algebraMap ℚ ℝ q
  exact MvPolynomial.eval_C _

lemma pfaffian_zero_dim {R : Type*} [CommRing R] [Algebra ℚ R]
    (M : Matrix (Fin (2 * 0)) (Fin (2 * 0)) R) : pfaffian M = 1 := by
  unfold pfaffian pfaffianSum
  have hcard : (Finset.univ : Finset (Perm (Fin (2 * 0)))) = {1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i
    exact Fin.elim0 i
  rw [hcard, Finset.sum_singleton]
  simp

lemma pfaffian_zero_matrix {m : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] :
    pfaffian (0 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) = 0 := by
  unfold pfaffian pfaffianSum
  have hsum : ∑ σ : Perm (Fin (2 * (m + 1))),
      (Perm.sign σ : ℤ) • ∏ k : Fin (m + 1),
        (0 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) (σ (evenIdx k)) (σ (oddIdx k)) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hprod : ∏ k : Fin (m + 1), (0 : R) = 0 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_pow (Nat.succ_ne_zero m)]
    simp [hprod]
  rw [hsum, mul_zero]

end Definitions

section Congruence

def pairingMultilinear {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (Fin (2 * m) → (Fin (2 * m) → R)) →ₘₗ[R] R where
  toFun v := ∏ k : Fin m, dotProduct (v (evenIdx k)) (M *ᵥ v (oddIdx k))
  map_update_add' := by
    intro dec v i x y
    let k₀ : Fin m := ⟨i.1 / 2, by omega⟩
    have hne : ∀ k ∈ Finset.univ.erase k₀,
        evenIdx k ≠ i ∧ oddIdx k ≠ i := by
      intro k hk
      have hkk : k ≠ k₀ := Finset.ne_of_mem_erase hk
      have hval : k.1 ≠ i.1 / 2 := fun h => hkk (Fin.ext h)
      constructor <;> intro heq <;> apply hval <;>
        have hv := congrArg Fin.val heq <;> simp at hv <;> omega
    have hprod_eq : ∀ (w : Fin (2 * m) → R),
        ∏ k ∈ Finset.univ.erase k₀,
          dotProduct (Function.update v i w (evenIdx k))
            (M *ᵥ Function.update v i w (oddIdx k)) =
          ∏ k ∈ Finset.univ.erase k₀,
            dotProduct (v (evenIdx k)) (M *ᵥ v (oddIdx k)) := by
      intro w
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (hne k hk).1, Function.update_of_ne (hne k hk).2]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
      hprod_eq (x + y), hprod_eq x, hprod_eq y, ← add_mul]
    congr 1
    by_cases hpar : i.1 % 2 = 0
    · have hev : evenIdx k₀ = i := Fin.ext (by simp [k₀]; omega)
      have hod : oddIdx k₀ ≠ i := Fin.ne_of_val_ne (by simp [k₀]; omega)
      rw [hev, Function.update_self, Function.update_self, Function.update_self,
        Function.update_of_ne hod, Function.update_of_ne hod, Function.update_of_ne hod,
        add_dotProduct]
    · have hod : oddIdx k₀ = i := Fin.ext (by simp [k₀]; omega)
      have hev : evenIdx k₀ ≠ i := Fin.ne_of_val_ne (by simp [k₀]; omega)
      rw [hod, Function.update_self, Function.update_self, Function.update_self,
        Function.update_of_ne hev, Function.update_of_ne hev, Function.update_of_ne hev,
        Matrix.mulVec_add, dotProduct_add]
  map_update_smul' := by
    intro dec v i c x
    let k₀ : Fin m := ⟨i.1 / 2, by omega⟩
    have hne : ∀ k ∈ Finset.univ.erase k₀,
        evenIdx k ≠ i ∧ oddIdx k ≠ i := by
      intro k hk
      have hkk : k ≠ k₀ := Finset.ne_of_mem_erase hk
      have hval : k.1 ≠ i.1 / 2 := fun h => hkk (Fin.ext h)
      constructor <;> intro heq <;> apply hval <;>
        have hv := congrArg Fin.val heq <;> simp at hv <;> omega
    have hprod_eq : ∀ (w : Fin (2 * m) → R),
        ∏ k ∈ Finset.univ.erase k₀,
          dotProduct (Function.update v i w (evenIdx k))
            (M *ᵥ Function.update v i w (oddIdx k)) =
          ∏ k ∈ Finset.univ.erase k₀,
            dotProduct (v (evenIdx k)) (M *ᵥ v (oddIdx k)) := by
      intro w
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (hne k hk).1, Function.update_of_ne (hne k hk).2]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
      hprod_eq (c • x), hprod_eq x, smul_eq_mul, ← mul_assoc]
    congr 1
    by_cases hpar : i.1 % 2 = 0
    · have hev : evenIdx k₀ = i := Fin.ext (by simp [k₀]; omega)
      have hod : oddIdx k₀ ≠ i := Fin.ne_of_val_ne (by simp [k₀]; omega)
      rw [hev, Function.update_self, Function.update_self,
        Function.update_of_ne hod, Function.update_of_ne hod, smul_dotProduct, smul_eq_mul]
      rfl
    · have hod : oddIdx k₀ = i := Fin.ext (by simp [k₀]; omega)
      have hev : evenIdx k₀ ≠ i := Fin.ne_of_val_ne (by simp [k₀]; omega)
      rw [hod, Function.update_self, Function.update_self,
        Function.update_of_ne hev, Function.update_of_ne hev,
        Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rfl

lemma pfaffianSum_congruence {m : ℕ} {R : Type*} [CommRing R]
    (B M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    pfaffianSum (Bᵀ * M * B) = B.det * pfaffianSum M := by
  let f := (pairingMultilinear M).alternatization
  have hfeq := AlternatingMap.eq_smul_basis_det (Pi.basisFun R (Fin (2 * m))) f
  have hval := congrArg (fun g => g (fun i => Bᵀ i)) hfeq
  simp only [smul_apply, smul_eq_mul, Pi.basisFun_det_apply] at hval
  have hlhs : f (fun i => Bᵀ i) = pfaffianSum (Bᵀ * M * B) := by
    simp only [f, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
      pairingMultilinear, MultilinearMap.coe_mk, Units.smul_def, pfaffianSum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hrhs_f : f (Pi.basisFun R (Fin (2 * m))) = pfaffianSum M := by
    simp only [f, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
      pairingMultilinear, MultilinearMap.coe_mk, Units.smul_def, pfaffianSum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [Pi.basisFun_apply, Matrix.mulVec_single]
  have hrhs_det : (Matrix.of (fun i => Bᵀ i)).det = B.det := by
    change Bᵀ.det = B.det
    exact Matrix.det_transpose B
  rw [hlhs, hrhs_f, hrhs_det] at hval
  exact hval.trans (mul_comm _ _)

theorem pfaffian_congruence {m : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (B M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    pfaffian (Bᵀ * M * B) = B.det * pfaffian M := by
  unfold pfaffian
  rw [pfaffianSum_congruence]
  ring

end Congruence

section BlockReduction

def blockSwap {m : ℕ} (k₀ : Fin (m + 1)) : Perm (Fin (2 * (m + 1))) :=
  if k₀.1 = 0 then (1 : Perm (Fin (2 * (m + 1))))
  else Equiv.swap fin0 (evenIdx k₀) * Equiv.swap fin1 (oddIdx k₀)

lemma blockSwap_sign {m : ℕ} (k₀ : Fin (m + 1)) : Perm.sign (blockSwap k₀) = 1 := by
  unfold blockSwap
  split_ifs with h0
  · simp
  · have h1 : (fin0 (m := m)) ≠ evenIdx k₀ := Fin.ne_of_val_ne (by simp only [fin0_val, evenIdx_val]; omega)
    have h2 : (fin1 (m := m)) ≠ oddIdx k₀ := Fin.ne_of_val_ne (by simp only [fin1_val, oddIdx_val]; omega)
    rw [map_mul, Perm.sign_swap h1, Perm.sign_swap h2]
    decide

lemma blockSwap_even_self {m : ℕ} (k₀ : Fin (m + 1)) :
    blockSwap k₀ (evenIdx k₀) = fin0 := by
  unfold blockSwap
  split_ifs with h0
  · exact Fin.ext (by simp only [Perm.one_apply, evenIdx_val, fin0_val]; omega)
  · have hne1 : evenIdx k₀ ≠ fin1 := Fin.ne_of_val_ne (by simp only [evenIdx_val, fin1_val]; omega)
    have hne2 : evenIdx k₀ ≠ oddIdx k₀ := Fin.ne_of_val_ne (by simp only [evenIdx_val, oddIdx_val]; omega)
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_right]

lemma blockSwap_odd_self {m : ℕ} (k₀ : Fin (m + 1)) :
    blockSwap k₀ (oddIdx k₀) = fin1 := by
  unfold blockSwap
  split_ifs with h0
  · exact Fin.ext (by simp only [Perm.one_apply, oddIdx_val, fin1_val]; omega)
  · have hne1 : (fin1 (m := m)) ≠ fin0 := fin0_ne_fin1.symm
    have hne2 : (fin1 (m := m)) ≠ evenIdx k₀ := Fin.ne_of_val_ne (by simp only [fin1_val, evenIdx_val]; omega)
    rw [Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

lemma blockSwap_inv {m : ℕ} (k₀ : Fin (m + 1)) :
    blockSwap k₀ * blockSwap k₀ = 1 := by
  unfold blockSwap
  split_ifs with h0
  · simp
  · have hdisj : Perm.Disjoint (Equiv.swap (fin0 (m := m)) (evenIdx k₀))
        (Equiv.swap fin1 (oddIdx k₀)) := by
      intro x
      by_cases hx0 : x = fin0
      · right; subst hx0
        exact Equiv.swap_apply_of_ne_of_ne fin0_ne_fin1 (Fin.ne_of_val_ne (by simp only [fin0_val, oddIdx_val]; omega))
      · by_cases hxe : x = evenIdx k₀
        · right; subst hxe
          exact Equiv.swap_apply_of_ne_of_ne
            (Fin.ne_of_val_ne (by simp only [evenIdx_val, fin1_val]; omega))
            (Fin.ne_of_val_ne (by simp only [evenIdx_val, oddIdx_val]; omega))
        · left; exact Equiv.swap_apply_of_ne_of_ne hx0 hxe
    calc (Equiv.swap fin0 (evenIdx k₀) * Equiv.swap fin1 (oddIdx k₀)) *
            (Equiv.swap fin0 (evenIdx k₀) * Equiv.swap fin1 (oddIdx k₀))
        = (Equiv.swap fin0 (evenIdx k₀) * Equiv.swap fin0 (evenIdx k₀)) *
            (Equiv.swap fin1 (oddIdx k₀) * Equiv.swap fin1 (oddIdx k₀)) := by
          rw [mul_assoc, ← mul_assoc (Equiv.swap fin1 (oddIdx k₀)),
            hdisj.commute.symm.eq, mul_assoc, ← mul_assoc]
      _ = 1 := by simp

lemma blockSwap_even_succ {m : ℕ} (k₀ : Fin (m + 1)) (j : Fin m) :
    blockSwap k₀ (evenIdx (Equiv.swap (0 : Fin (m + 1)) k₀ j.succ)) = shift2 (evenIdx j) := by
  unfold blockSwap
  split_ifs with h0
  · have hk0 : k₀ = 0 := Fin.ext h0
    subst hk0
    exact Fin.ext (by simp; omega)
  · by_cases hjk : j.succ = k₀
    · rw [hjk, Equiv.swap_apply_right]
      have h0eq : evenIdx (0 : Fin (m + 1)) = fin0 := Fin.ext (by simp)
      have hne1 : (fin0 (m := m)) ≠ fin1 := fin0_ne_fin1
      have hne2 : (fin0 (m := m)) ≠ oddIdx k₀ := Fin.ne_of_val_ne (by simp only [fin0_val, oddIdx_val]; omega)
      rw [Perm.mul_apply, h0eq, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_left]
      exact Fin.ext (by have := congrArg Fin.val hjk; simp only [evenIdx_val, shift2_val, Fin.val_succ] at *; omega)
    · have hne0 : j.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero j
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hjk]
      have ha : evenIdx j.succ ≠ fin1 := Fin.ne_of_val_ne (by simp only [evenIdx_val, fin1_val, Fin.val_succ]; omega)
      have hb : evenIdx j.succ ≠ oddIdx k₀ := Fin.ne_of_val_ne (by simp only [evenIdx_val, oddIdx_val]; omega)
      have hc : evenIdx j.succ ≠ fin0 := Fin.ne_of_val_ne (by simp only [evenIdx_val, fin0_val, Fin.val_succ]; omega)
      have hd : evenIdx j.succ ≠ evenIdx k₀ := fun h => hjk (Fin.ext (by
        have hv := congrArg Fin.val h; simp only [evenIdx_val] at hv; omega))
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hc hd]
      exact Fin.ext (by simp only [evenIdx_val, shift2_val, Fin.val_succ]; omega)

lemma blockSwap_odd_succ {m : ℕ} (k₀ : Fin (m + 1)) (j : Fin m) :
    blockSwap k₀ (oddIdx (Equiv.swap (0 : Fin (m + 1)) k₀ j.succ)) = shift2 (oddIdx j) := by
  unfold blockSwap
  split_ifs with h0
  · have hk0 : k₀ = 0 := Fin.ext h0
    subst hk0
    exact Fin.ext (by simp; omega)
  · by_cases hjk : j.succ = k₀
    · rw [hjk, Equiv.swap_apply_right]
      have h1eq : oddIdx (0 : Fin (m + 1)) = fin1 := Fin.ext (by simp)
      have hne1 : oddIdx k₀ ≠ fin0 := Fin.ne_of_val_ne (by simp only [oddIdx_val, fin0_val]; omega)
      have hne2 : oddIdx k₀ ≠ evenIdx k₀ := Fin.ne_of_val_ne (by simp only [oddIdx_val, evenIdx_val]; omega)
      rw [Perm.mul_apply, h1eq, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact Fin.ext (by have := congrArg Fin.val hjk; simp only [oddIdx_val, shift2_val, Fin.val_succ] at *; omega)
    · have hne0 : j.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero j
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hjk]
      have ha : oddIdx j.succ ≠ fin1 := Fin.ne_of_val_ne (by simp only [oddIdx_val, fin1_val, Fin.val_succ]; omega)
      have hb : oddIdx j.succ ≠ oddIdx k₀ := fun h => hjk (Fin.ext (by
        have hv := congrArg Fin.val h; simp only [oddIdx_val] at hv; omega))
      have hc : oddIdx j.succ ≠ fin0 := Fin.ne_of_val_ne (by simp only [oddIdx_val, fin0_val]; omega)
      have hd : oddIdx j.succ ≠ evenIdx k₀ := Fin.ne_of_val_ne (by simp only [oddIdx_val, evenIdx_val]; omega)
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hc hd]
      exact Fin.ext (by simp only [oddIdx_val, shift2_val, Fin.val_succ]; omega)

def splitTwoEquiv (m : ℕ) : Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1)) where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => shift2 j
  invFun x :=
    if h : x.1 < 2 then Sum.inl ⟨x.1, h⟩ else Sum.inr ⟨x.1 - 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.2]
    | inr j => simp
  right_inv x := by
    by_cases h : x.1 < 2
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact Fin.ext (by simp; omega)

def extendPerm' {m : ℕ} (τ : Perm (Fin (2 * m))) : Perm (Fin (2 * (m + 1))) :=
  (splitTwoEquiv m).permCongr (Perm.sumCongr (1 : Perm (Fin 2)) τ)

lemma extendPerm'_sign {m : ℕ} (τ : Perm (Fin (2 * m))) :
    Perm.sign (extendPerm' τ) = Perm.sign τ := by
  unfold extendPerm'
  rw [Perm.sign_permCongr, Perm.sign_sumCongr, map_one, one_mul]

lemma extendPerm'_zero {m : ℕ} (τ : Perm (Fin (2 * m))) :
    extendPerm' τ fin0 = fin0 := by
  unfold extendPerm'
  rw [Equiv.permCongr_apply]
  have h1 : (splitTwoEquiv m).symm fin0 = Sum.inl 0 := by
    apply (splitTwoEquiv m).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (by simp [splitTwoEquiv])
  rw [h1]
  exact Fin.ext (by simp [splitTwoEquiv])

lemma extendPerm'_one {m : ℕ} (τ : Perm (Fin (2 * m))) :
    extendPerm' τ fin1 = fin1 := by
  unfold extendPerm'
  rw [Equiv.permCongr_apply]
  have h1 : (splitTwoEquiv m).symm fin1 = Sum.inl 1 := by
    apply (splitTwoEquiv m).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (by simp [splitTwoEquiv, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))])
  rw [h1]
  exact Fin.ext (by simp [splitTwoEquiv, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))])

lemma extendPerm'_shift2 {m : ℕ} (τ : Perm (Fin (2 * m))) (j : Fin (2 * m)) :
    extendPerm' τ (shift2 j) = shift2 (τ j) := by
  unfold extendPerm'
  rw [Equiv.permCongr_apply]
  have h1 : (splitTwoEquiv m).symm (shift2 j) = Sum.inr j := by
    apply (splitTwoEquiv m).injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h1]
  rfl

def swap01 {m : ℕ} (b : Bool) : Perm (Fin (2 * (m + 1))) :=
  if b then Equiv.swap fin0 fin1 else (1 : Perm (Fin (2 * (m + 1))))

lemma swap01_mul_self {m : ℕ} (b : Bool) : swap01 (m := m) b * swap01 b = 1 := by
  cases b <;> simp [swap01]

def liftGoodPerm {m : ℕ} (p : Fin (m + 1) × Bool × Perm (Fin (2 * m))) :
    Perm (Fin (2 * (m + 1))) :=
  swap01 p.2.1 * extendPerm' p.2.2 * blockSwap p.1

lemma liftGoodPerm_sign {m : ℕ} (k₀ : Fin (m + 1)) (b : Bool) (τ : Perm (Fin (2 * m))) :
    Perm.sign (liftGoodPerm (k₀, b, τ)) = (if b then (-1 : ℤˣ) else 1) * Perm.sign τ := by
  unfold liftGoodPerm
  rw [map_mul, map_mul, extendPerm'_sign, blockSwap_sign, mul_one]
  cases b
  · simp [swap01]
  · simp [swap01, Perm.sign_swap fin0_ne_fin1]

lemma liftGoodPerm_pair_self {m : ℕ} (k₀ : Fin (m + 1)) (b : Bool) (τ : Perm (Fin (2 * m))) :
    liftGoodPerm (k₀, b, τ) (evenIdx k₀) = (if b then fin1 else fin0) ∧
    liftGoodPerm (k₀, b, τ) (oddIdx k₀) = (if b then fin0 else fin1) := by
  unfold liftGoodPerm
  simp only [Perm.mul_apply, blockSwap_even_self, blockSwap_odd_self, extendPerm'_zero,
    extendPerm'_one]
  cases b <;> simp [swap01]

lemma liftGoodPerm_pair_succ {m : ℕ} (k₀ : Fin (m + 1)) (b : Bool) (τ : Perm (Fin (2 * m)))
    (j : Fin m) :
    liftGoodPerm (k₀, b, τ) (evenIdx (Equiv.swap (0 : Fin (m + 1)) k₀ j.succ)) =
      shift2 (τ (evenIdx j)) ∧
    liftGoodPerm (k₀, b, τ) (oddIdx (Equiv.swap (0 : Fin (m + 1)) k₀ j.succ)) =
      shift2 (τ (oddIdx j)) := by
  unfold liftGoodPerm
  simp only [Perm.mul_apply, blockSwap_even_succ, blockSwap_odd_succ, extendPerm'_shift2]
  cases b
  · simp [swap01]
  · simp only [swap01, ↓reduceIte]
    constructor
    · exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
    · exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))

lemma liftGoodPerm_injective {m : ℕ} : Function.Injective (@liftGoodPerm m) := by
  rintro ⟨k₁, b₁, τ₁⟩ ⟨k₂, b₂, τ₂⟩ heq
  have h1 := liftGoodPerm_pair_self k₁ b₁ τ₁
  have h2 := liftGoodPerm_pair_self k₂ b₂ τ₂
  have hk : k₁ = k₂ := by
    by_contra hne
    have h0_1 : liftGoodPerm (k₁, b₁, τ₁) (if b₁ then oddIdx k₁ else evenIdx k₁) = fin0 := by
      cases b₁ <;> simp [h1]
    have h0_2 : liftGoodPerm (k₂, b₂, τ₂) (if b₂ then oddIdx k₂ else evenIdx k₂) = fin0 := by
      cases b₂ <;> simp [h2]
    rw [heq] at h0_1
    have hinj := (liftGoodPerm (k₂, b₂, τ₂)).injective (h0_1.trans h0_2.symm)
    have hval := congrArg Fin.val hinj
    cases b₁ <;> cases b₂ <;> simp at hval <;> exact hne (Fin.ext (by omega))
  subst hk
  have hb : b₁ = b₂ := by
    have ha := h1.1
    rw [heq, h2.1] at ha
    cases b₁ <;> cases b₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha; exact (fin0_ne_fin1 ha.symm).elim
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha; exact (fin0_ne_fin1 ha).elim
    · rfl
  subst hb
  have hτ : τ₁ = τ₂ := by
    have hmul : extendPerm' τ₁ = extendPerm' τ₂ := by
      unfold liftGoodPerm at heq
      exact mul_left_cancel (mul_right_cancel heq)
    ext j
    have hj := congrArg (fun σ => (σ (shift2 j)).1) hmul
    simp only [extendPerm'_shift2, shift2_val] at hj
    omega
  subst hτ
  rfl

lemma liftGoodPerm_surj_good {m : ℕ} {σ : Perm (Fin (2 * (m + 1)))}
    (hgood : ∃ k₀ : Fin (m + 1),
      (σ (evenIdx k₀) = fin0 ∧ σ (oddIdx k₀) = fin1) ∨
      (σ (evenIdx k₀) = fin1 ∧ σ (oddIdx k₀) = fin0)) :
    ∃ p, liftGoodPerm p = σ := by
  obtain ⟨k₀, hk₀⟩ := hgood
  let b : Bool := decide (σ (evenIdx k₀) = fin1)
  let ρ : Perm (Fin (2 * (m + 1))) := swap01 b * σ * blockSwap k₀
  have hρ0 : ρ fin0 = fin0 := by
    dsimp only [ρ, b]
    have hbs : blockSwap k₀ fin0 = evenIdx k₀ := by
      have h := congrArg (blockSwap k₀) (blockSwap_even_self k₀)
      rw [← Perm.mul_apply, blockSwap_inv, Perm.one_apply] at h
      exact h.symm
    rcases hk₀ with ⟨he, _⟩ | ⟨he, _⟩
    · simp [he, fin0_ne_fin1, swap01, Perm.mul_apply, hbs]
    · simp [Perm.mul_apply, hbs, he, swap01]
  have hρ1 : ρ fin1 = fin1 := by
    dsimp only [ρ, b]
    have hbs : blockSwap k₀ fin1 = oddIdx k₀ := by
      have h := congrArg (blockSwap k₀) (blockSwap_odd_self k₀)
      rw [← Perm.mul_apply, blockSwap_inv, Perm.one_apply] at h
      exact h.symm
    rcases hk₀ with ⟨he, ho⟩ | ⟨he, ho⟩
    · simp [he, ho, fin0_ne_fin1, swap01, Perm.mul_apply, hbs]
    · simp [Perm.mul_apply, hbs, he, ho, swap01]
  have hρ_ge : ∀ j : Fin (2 * m), 2 ≤ (ρ (shift2 j)).1 := by
    intro j
    by_contra hlt
    have h01 : (ρ (shift2 j)).1 = 0 ∨ (ρ (shift2 j)).1 = 1 := by omega
    rcases h01 with h0 | h1
    · have heq : ρ (shift2 j) = ρ fin0 := by rw [hρ0]; exact Fin.ext h0
      have hinj := congrArg Fin.val (ρ.injective heq)
      simp at hinj
    · have heq : ρ (shift2 j) = ρ fin1 := by rw [hρ1]; exact Fin.ext h1
      have hinj := congrArg Fin.val (ρ.injective heq)
      simp at hinj
  have hρsymm_ge : ∀ j : Fin (2 * m), 2 ≤ (ρ.symm (shift2 j)).1 := by
    intro j
    by_contra hlt
    have h01 : (ρ.symm (shift2 j)).1 = 0 ∨ (ρ.symm (shift2 j)).1 = 1 := by omega
    rcases h01 with h0 | h1
    · have heq : ρ.symm (shift2 j) = fin0 := Fin.ext h0
      have hap := congrArg ρ heq
      rw [Equiv.apply_symm_apply, hρ0] at hap
      have hv := congrArg Fin.val hap
      simp at hv
    · have heq : ρ.symm (shift2 j) = fin1 := Fin.ext h1
      have hap := congrArg ρ heq
      rw [Equiv.apply_symm_apply, hρ1] at hap
      have hv := congrArg Fin.val hap
      simp at hv
  let τ : Perm (Fin (2 * m)) :=
    { toFun := fun j => ⟨(ρ (shift2 j)).1 - 2, by have := (ρ (shift2 j)).2; have := j.2; omega⟩
      invFun := fun j => ⟨(ρ.symm (shift2 j)).1 - 2, by have := (ρ.symm (shift2 j)).2; have := j.2; omega⟩
      left_inv := fun j => by
        have hge := hρ_ge j
        have hmk : shift2 ⟨(ρ (shift2 j)).1 - 2, by have := (ρ (shift2 j)).2; have := j.2; omega⟩ =
            ρ (shift2 j) := Fin.ext (by simp; omega)
        apply Fin.ext
        dsimp only
        rw [hmk, Equiv.symm_apply_apply]
        simp
      right_inv := fun j => by
        have hge := hρsymm_ge j
        have hmk : shift2 ⟨(ρ.symm (shift2 j)).1 - 2, by have := (ρ.symm (shift2 j)).2; have := j.2; omega⟩ =
            ρ.symm (shift2 j) := Fin.ext (by simp; omega)
        apply Fin.ext
        dsimp only
        rw [hmk, Equiv.apply_symm_apply]
        simp }
  have hρ_eq : extendPerm' τ = ρ := by
    ext x
    by_cases hx0 : x = fin0
    · rw [hx0, extendPerm'_zero, hρ0]
    · by_cases hx1 : x = fin1
      · rw [hx1, extendPerm'_one, hρ1]
      · have hxge : 2 ≤ x.1 := by
          have h0 : x.1 ≠ 0 := fun h => hx0 (Fin.ext h)
          have h1 : x.1 ≠ 1 := fun h => hx1 (Fin.ext h)
          omega
        let j : Fin (2 * m) := ⟨x.1 - 2, by omega⟩
        have hx : x = shift2 j := Fin.ext (by simp [j]; omega)
        rw [hx, extendPerm'_shift2]
        have hge := hρ_ge j
        simp [τ]
        omega
  refine ⟨(k₀, b, τ), ?_⟩
  unfold liftGoodPerm
  rw [hρ_eq]
  dsimp only [ρ]
  calc swap01 b * (swap01 b * σ * blockSwap k₀) * blockSwap k₀
      = (swap01 b * swap01 b) * σ * (blockSwap k₀ * blockSwap k₀) := by group
    _ = σ := by rw [swap01_mul_self, blockSwap_inv, one_mul, mul_one]

theorem pfaffian_blockDiag_quarter {m : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (h01 : M fin0 fin1 = 1)
    (h10 : M fin1 fin0 = -1)
    (hrow0 : ∀ j : Fin (2 * (m + 1)), 2 ≤ j.1 → M fin0 j = 0)
    (hcol0 : ∀ i : Fin (2 * (m + 1)), 2 ≤ i.1 → M i fin0 = 0)
    (hblock : ∀ i j : Fin (2 * m), M (shift2 i) (shift2 j) = A i j) :
    pfaffian M = pfaffian A := by
  let S : Finset (Perm (Fin (2 * (m + 1)))) :=
    Finset.univ.image (@liftGoodPerm m)
  have hzero_off : ∀ σ : Perm (Fin (2 * (m + 1))), σ ∉ S →
      (Perm.sign σ : ℤ) • ∏ k : Fin (m + 1), M (σ (evenIdx k)) (σ (oddIdx k)) = 0 := by
    intro σ hnot
    let pos0 := σ.symm fin0
    let k₀ : Fin (m + 1) := ⟨pos0.1 / 2, by omega⟩
    have hfactor0 : M (σ (evenIdx k₀)) (σ (oddIdx k₀)) = 0 := by
      by_cases hpar : pos0.1 % 2 = 0
      · have hev : evenIdx k₀ = pos0 := Fin.ext (by simp [k₀]; omega)
        have hs0 : σ (evenIdx k₀) = fin0 := by rw [hev]; exact σ.apply_symm_apply _
        have hne0 : σ (oddIdx k₀) ≠ fin0 := by
          rw [← hs0]
          intro h
          have hv := congrArg Fin.val (σ.injective h)
          simp at hv
        have hne1 : σ (oddIdx k₀) ≠ fin1 := by
          intro h1
          apply hnot
          obtain ⟨p, hp⟩ := liftGoodPerm_surj_good ⟨k₀, Or.inl ⟨hs0, h1⟩⟩
          exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩
        rw [hs0]
        exact hrow0 _ (by
          have hv0 : (σ (oddIdx k₀)).1 ≠ 0 := fun h => hne0 (Fin.ext h)
          have hv1 : (σ (oddIdx k₀)).1 ≠ 1 := fun h => hne1 (Fin.ext h)
          omega)
      · have hod : oddIdx k₀ = pos0 := Fin.ext (by simp [k₀]; omega)
        have hs0 : σ (oddIdx k₀) = fin0 := by rw [hod]; exact σ.apply_symm_apply _
        have hne0 : σ (evenIdx k₀) ≠ fin0 := by
          rw [← hs0]
          intro h
          have hv := congrArg Fin.val (σ.injective h)
          simp at hv
        have hne1 : σ (evenIdx k₀) ≠ fin1 := by
          intro h1
          apply hnot
          obtain ⟨p, hp⟩ := liftGoodPerm_surj_good ⟨k₀, Or.inr ⟨h1, hs0⟩⟩
          exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩
        rw [hs0]
        exact hcol0 _ (by
          have hv0 : (σ (evenIdx k₀)).1 ≠ 0 := fun h => hne0 (Fin.ext h)
          have hv1 : (σ (evenIdx k₀)).1 ≠ 1 := fun h => hne1 (Fin.ext h)
          omega)
    have hprod0 : ∏ k : Fin (m + 1), M (σ (evenIdx k)) (σ (oddIdx k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀) hfactor0
    rw [hprod0, smul_zero]
  have hsum_eq : pfaffianSum M = ((2 * (m + 1) : ℕ) : R) * pfaffianSum A := by
    unfold pfaffianSum
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun σ _ hnot => hzero_off σ hnot)]
    rw [Finset.sum_image (fun a _ b _ h => liftGoodPerm_injective h)]
    have hterm : ∀ p : Fin (m + 1) × Bool × Perm (Fin (2 * m)),
        (Perm.sign (liftGoodPerm p) : ℤ) •
          ∏ k : Fin (m + 1), M (liftGoodPerm p (evenIdx k)) (liftGoodPerm p (oddIdx k)) =
        (Perm.sign p.2.2 : ℤ) •
          ∏ j : Fin m, A (p.2.2 (evenIdx j)) (p.2.2 (oddIdx j)) := by
      rintro ⟨k₀, b, τ⟩
      have hprod :
          ∏ k : Fin (m + 1),
            M (liftGoodPerm (k₀, b, τ) (evenIdx k)) (liftGoodPerm (k₀, b, τ) (oddIdx k)) =
          (if b then (-1 : R) else 1) *
            ∏ j : Fin m, A (τ (evenIdx j)) (τ (oddIdx j)) := by
        have hreidx := Equiv.prod_comp (Equiv.swap (0 : Fin (m + 1)) k₀)
          (fun k => M (liftGoodPerm (k₀, b, τ) (evenIdx k)) (liftGoodPerm (k₀, b, τ) (oddIdx k)))
        rw [← hreidx, Fin.prod_univ_succ]
        congr 1
        · rw [Equiv.swap_apply_left]
          have hpair := liftGoodPerm_pair_self k₀ b τ
          rw [hpair.1, hpair.2]
          cases b <;> simp [h01, h10]
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hpair := liftGoodPerm_pair_succ k₀ b τ j
          rw [hpair.1, hpair.2, hblock]
      rw [liftGoodPerm_sign, hprod]
      cases b
      · simp
      · simp [neg_smul]
    rw [Finset.sum_congr rfl fun p _ => hterm p]
    rw [Fintype.sum_prod_type]
    dsimp only
    have hinner : ∀ k₀ : Fin (m + 1),
        ∑ y : Bool × Perm (Fin (2 * m)),
          (Perm.sign y.2 : ℤ) • ∏ j : Fin m, A (y.2 (evenIdx j)) (y.2 (oddIdx j)) =
        2 * ∑ σ : Perm (Fin (2 * m)),
          (Perm.sign σ : ℤ) • ∏ k : Fin m, A (σ (evenIdx k)) (σ (oddIdx k)) := by
      intro _
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      dsimp only
      exact (two_mul _).symm
    rw [Finset.sum_congr rfl fun k₀ _ => hinner k₀]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  unfold pfaffian
  rw [hsum_eq, ← mul_assoc]
  congr 1
  have hrat :
      (((2 ^ (m + 1) * (m + 1).factorial : ℕ) : ℚ)⁻¹) * ((2 * (m + 1) : ℕ) : ℚ) =
        (((2 ^ m * m.factorial : ℕ) : ℚ)⁻¹) := by
    have hfac : (2 ^ (m + 1) * (m + 1).factorial : ℕ) =
        (2 * (m + 1)) * (2 ^ m * m.factorial) := by
      rw [pow_succ, Nat.factorial_succ]
      ring
    have hne1 : ((2 * (m + 1) : ℕ) : ℚ) ≠ 0 := by positivity
    have hne2 : ((2 ^ m * m.factorial : ℕ) : ℚ) ≠ 0 := by positivity
    rw [hfac, Nat.cast_mul, mul_inv]
    field_simp
  rw [← map_natCast (algebraMap ℚ R) (2 * (m + 1)), ← map_mul, hrat]

end BlockReduction

section CayleyIdentity

lemma skew_diag_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {M : Matrix (Fin n) (Fin n) K} (hM : Mᵀ = -M) (i : Fin n) : M i i = 0 := by
  have h := congrFun (congrFun hM i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  have h2 : (2 : K) * M i i = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma exists_perm_zero_one {m : ℕ} {p q : Fin (2 * (m + 1))} (hpq : p ≠ q) :
    ∃ π : Perm (Fin (2 * (m + 1))), π fin0 = p ∧ π fin1 = q := by
  let π₁ : Perm (Fin (2 * (m + 1))) := Equiv.swap fin0 p
  let q' : Fin (2 * (m + 1)) := π₁.symm q
  have hq'0 : q' ≠ fin0 := by
    intro h
    apply hpq
    have h1 := congrArg π₁ h
    simp only [q', Equiv.apply_symm_apply, π₁, Equiv.swap_apply_left] at h1
    exact h1.symm
  let π₂ : Perm (Fin (2 * (m + 1))) := Equiv.swap fin1 q'
  refine ⟨π₁ * π₂, ?_, ?_⟩
  · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne fin0_ne_fin1 hq'0.symm]
    exact Equiv.swap_apply_left _ _
  · rw [Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.apply_symm_apply π₁ q

lemma det_blockDiag_quarter {m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (h00 : M fin0 fin0 = 0)
    (h01 : M fin0 fin1 = 1)
    (h10 : M fin1 fin0 = -1)
    (h11 : M fin1 fin1 = 0)
    (hrow0 : ∀ j : Fin (2 * (m + 1)), 2 ≤ j.1 → M fin0 j = 0)
    (hrow1 : ∀ j : Fin (2 * (m + 1)), 2 ≤ j.1 → M fin1 j = 0)
    (hcol0 : ∀ i : Fin (2 * (m + 1)), 2 ≤ i.1 → M i fin0 = 0)
    (hcol1 : ∀ i : Fin (2 * (m + 1)), 2 ≤ i.1 → M i fin1 = 0)
    (hblock : ∀ i j : Fin (2 * m), M (shift2 i) (shift2 j) = A i j) :
    M.det = A.det := by
  let e := (splitTwoEquiv m).symm
  have he_inl0 : e.symm (Sum.inl 0) = fin0 := Fin.ext (by simp [e, splitTwoEquiv])
  have he_inl1 : e.symm (Sum.inl 1) = fin1 :=
    Fin.ext (by simp [e, splitTwoEquiv, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))])
  have he_inr : ∀ j : Fin (2 * m), e.symm (Sum.inr j) = shift2 j := fun _ => rfl
  have hreidx : Matrix.reindex e e M = Matrix.fromBlocks (quarterR K) 0 0 A := by
    ext x y
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        fin_cases i <;> fin_cases j <;>
          simp [he_inl0, he_inl1, quarterR, h00, h01, h10, h11]
      | inr j =>
        fin_cases i
        · simp [he_inl0, he_inr, hrow0 (shift2 j) (by simp)]
        · simp [he_inl1, he_inr, hrow1 (shift2 j) (by simp)]
    | inr i =>
      cases y with
      | inl j =>
        fin_cases j
        · simp [he_inl0, he_inr, hcol0 (shift2 i) (by simp)]
        · simp [he_inl1, he_inr, hcol1 (shift2 i) (by simp)]
      | inr j =>
        simp [he_inr, hblock i j]
  have hdet : (Matrix.reindex e e M).det = M.det := Matrix.det_reindex_self e M
  rw [← hdet, hreidx, Matrix.det_fromBlocks_zero₁₂]
  have hq : (quarterR K).det = 1 := by
    simp [quarterR, Matrix.det_fin_two]
  rw [hq, one_mul]

theorem pfaffian_sq_eq_det {m : ℕ} {K : Type*} [Field K] [CharZero K]
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hM : Mᵀ = -M) :
    (pfaffian M) ^ 2 = M.det := by
  induction m with
  | zero =>
    rw [pfaffian_zero_dim, one_pow, Matrix.det_eq_one_of_card_eq_zero (by simp)]
  | succ m ih =>
    by_cases hzero : M = 0
    · subst hzero
      rw [pfaffian_zero_matrix, zero_pow two_ne_zero]
      symm
      exact Matrix.det_zero
    · have hex : ∃ p q : Fin (2 * (m + 1)), M p q ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hzero
        ext p q
        exact hall p q
      obtain ⟨p, q, hpq_nz⟩ := hex
      have hpq : p ≠ q := by
        rintro rfl
        exact hpq_nz (skew_diag_zero hM p)
      obtain ⟨π, hπ0, hπ1⟩ := exists_perm_zero_one (m := m) hpq
      let P : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
        Matrix.of fun i j => if i = π j then 1 else 0
      have hP_eq : P = (Matrix.submatrix (1 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K) id π) := by
        ext i j; simp [P, Matrix.one_apply]
      have hP_det : P.det ≠ 0 := by
        rw [hP_eq, Matrix.det_permute', Matrix.det_one, mul_one]
        cases Int.units_eq_one_or (Perm.sign π) with
        | inl h => simp [h]
        | inr h => simp [h]
      let M₁ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K := Pᵀ * M * P
      have hM₁_skew : M₁ᵀ = -M₁ := by
        simp [M₁, Matrix.transpose_mul, hM, Matrix.mul_assoc]
      have hM₁_apply : ∀ i j, M₁ i j = M (π i) (π j) := by
        intro i j
        dsimp only [M₁]
        rw [Matrix.mul_apply]
        have h1 : ∀ k, (Pᵀ * M) i k = M (π i) k := by
          intro k
          rw [Matrix.mul_apply]
          simp [P]
        simp_rw [h1]
        simp [P]
      have hM₁_01 : M₁ fin0 fin1 ≠ 0 := by
        rw [hM₁_apply, hπ0, hπ1]
        exact hpq_nz
      let α : K := (M₁ fin0 fin1)⁻¹
      let D : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
        Matrix.diagonal fun i => if i = fin1 then α else 1
      have hD_det : D.det ≠ 0 := by
        rw [Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
        split_ifs
        · exact inv_ne_zero hM₁_01
        · exact one_ne_zero
      let M₂ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K := Dᵀ * M₁ * D
      have hM₂_skew : M₂ᵀ = -M₂ := by
        simp [M₂, Matrix.transpose_mul, hM₁_skew, Matrix.mul_assoc]
      have hM₂_apply : ∀ i j, M₂ i j =
          (if i = fin1 then α else 1) * M₁ i j * (if j = fin1 then α else 1) := by
        intro i j
        simp [M₂, D, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hM₂_00 : M₂ fin0 fin0 = 0 := skew_diag_zero hM₂_skew _
      have hM₂_11 : M₂ fin1 fin1 = 0 := skew_diag_zero hM₂_skew _
      have hM₂_01 : M₂ fin0 fin1 = 1 := by
        rw [hM₂_apply]
        simp [fin0_ne_fin1, α, mul_inv_cancel₀ hM₁_01]
      have hM₂_10 : M₂ fin1 fin0 = -1 := by
        have h := congrFun (congrFun hM₂_skew fin0) fin1
        simp only [Matrix.transpose_apply, Matrix.neg_apply, hM₂_01] at h
        exact h
      let E : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
        Matrix.of fun i j =>
          if i = j then 1
          else if i = fin0 ∧ 2 ≤ j.1 then M₂ fin1 j
          else if i = fin1 ∧ 2 ≤ j.1 then -M₂ fin0 j
          else 0
      have hE_tri : E.IsUpperTriangular := by
        intro i j hij
        have hne : i ≠ j := ne_of_gt hij
        have hlt : j.1 < i.1 := hij
        dsimp only [E, Matrix.of_apply]
        have hc1 : ¬ (i = fin0 ∧ 2 ≤ j.1) := by
          rintro ⟨rfl, _⟩; rw [fin0_val] at hlt; omega
        have hc2 : ¬ (i = fin1 ∧ 2 ≤ j.1) := by
          rintro ⟨rfl, hj⟩; rw [fin1_val] at hlt; omega
        simp [hne, hc1, hc2]
      have hE_det : E.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular hE_tri]
        refine Finset.prod_eq_one fun i _ => ?_
        simp [E]
      let M₃ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K := Eᵀ * M₂ * E
      have hM₃_skew : M₃ᵀ = -M₃ := by
        simp [M₃, Matrix.transpose_mul, hM₂_skew, Matrix.mul_assoc]
      have hET_row : ∀ i : Fin (2 * (m + 1)), i.1 < 2 → ∀ k : Fin (2 * (m + 1)),
          E k i = if k = i then 1 else 0 := by
        intro i hi k
        dsimp only [E, Matrix.of_apply]
        by_cases hki : k = i
        · simp [hki]
        · have hnot : ¬ (2 ≤ i.1) := by omega
          simp [hki, hnot]
      have hM₃_top : ∀ i : Fin (2 * (m + 1)), i.1 < 2 → ∀ j : Fin (2 * (m + 1)),
          M₃ i j = ∑ k : Fin (2 * (m + 1)), M₂ i k * E k j := by
        intro i hi j
        dsimp only [M₃]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [Matrix.mul_apply]
        simp_rw [Matrix.transpose_apply, hET_row i hi]
        simp
      have hM₃_00 : M₃ fin0 fin0 = 0 := skew_diag_zero hM₃_skew _
      have hM₃_11 : M₃ fin1 fin1 = 0 := skew_diag_zero hM₃_skew _
      have hM₃_01 : M₃ fin0 fin1 = 1 := by
        rw [hM₃_top fin0 (by simp)]
        simp_rw [hET_row fin1 (by simp)]
        simp [hM₂_01]
      have hM₃_10 : M₃ fin1 fin0 = -1 := by
        rw [hM₃_top fin1 (by simp)]
        simp_rw [hET_row fin0 (by simp)]
        simp [hM₂_10]
      have hM₃_row_ge : ∀ i : Fin (2 * (m + 1)), i.1 < 2 →
          ∀ j : Fin (2 * (m + 1)), 2 ≤ j.1 →
            M₃ i j = M₂ i fin0 * M₂ fin1 j + M₂ i fin1 * (-M₂ fin0 j) + M₂ i j := by
        intro i hi j hj
        rw [hM₃_top i hi]
        have h0j : fin0 ≠ j := Fin.ne_of_val_ne (by simp; omega)
        have h1j : fin1 ≠ j := Fin.ne_of_val_ne (by simp; omega)
        have hsum : ∀ k : Fin (2 * (m + 1)),
            M₂ i k * E k j =
              if k = fin0 then M₂ i fin0 * M₂ fin1 j
              else if k = fin1 then M₂ i fin1 * (-M₂ fin0 j)
              else if k = j then M₂ i j
              else 0 := by
          intro k
          dsimp only [E, Matrix.of_apply]
          by_cases hk0 : k = fin0
          · subst hk0; simp [h0j, hj]
          · by_cases hk1 : k = fin1
            · subst hk1; simp [hk0, h1j, hj]
            · by_cases hkj : k = j
              · subst hkj; simp [hk0, hk1]
              · simp [hk0, hk1, hkj]
        simp_rw [hsum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fin0 (m := m)))]
        simp only [↓reduceIte]
        have h1mem : (fin1 (m := m)) ∈ Finset.univ.erase fin0 :=
          Finset.mem_erase.mpr ⟨fin0_ne_fin1.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ h1mem]
        simp only [fin0_ne_fin1.symm, ↓reduceIte]
        have hjmem : j ∈ (Finset.univ.erase fin0).erase fin1 :=
          Finset.mem_erase.mpr ⟨h1j.symm, Finset.mem_erase.mpr ⟨h0j.symm, Finset.mem_univ _⟩⟩
        rw [Finset.sum_eq_single j]
        · simp [h0j.symm, h1j.symm, add_assoc]
        · intro k hk hkj
          have hk1 : k ≠ fin1 := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ fin0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hk0, hk1, hkj]
        · intro h; exact (h hjmem).elim
      have hM₃_row0 : ∀ j : Fin (2 * (m + 1)), 2 ≤ j.1 → M₃ fin0 j = 0 := by
        intro j hj
        rw [hM₃_row_ge fin0 (by simp) j hj, hM₂_00, hM₂_01]
        ring
      have hM₃_row1 : ∀ j : Fin (2 * (m + 1)), 2 ≤ j.1 → M₃ fin1 j = 0 := by
        intro j hj
        rw [hM₃_row_ge fin1 (by simp) j hj, hM₂_10, hM₂_11]
        ring
      have hM₃_col0 : ∀ i : Fin (2 * (m + 1)), 2 ≤ i.1 → M₃ i fin0 = 0 := by
        intro i hi
        have h := congrFun (congrFun hM₃_skew fin0) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply, hM₃_row0 i hi, neg_zero] at h
        exact h
      have hM₃_col1 : ∀ i : Fin (2 * (m + 1)), 2 ≤ i.1 → M₃ i fin1 = 0 := by
        intro i hi
        have h := congrFun (congrFun hM₃_skew fin1) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply, hM₃_row1 i hi, neg_zero] at h
        exact h
      let A : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
        Matrix.of fun i j => M₃ (shift2 i) (shift2 j)
      have hA_skew : Aᵀ = -A := by
        ext i j
        have h := congrFun (congrFun hM₃_skew (shift2 i)) (shift2 j)
        simpa [A] using h
      let B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K := P * D * E
      have hB_eq : Bᵀ * M * B = M₃ := by
        simp [B, M₃, M₂, M₁, Matrix.transpose_mul, Matrix.mul_assoc]
      have hB_det : B.det ≠ 0 := by
        simp [B, Matrix.det_mul, hP_det, hD_det, hE_det]
      have hpf_eq : pfaffian M₃ = pfaffian A :=
        pfaffian_blockDiag_quarter M₃ A hM₃_01 hM₃_10 hM₃_row0 hM₃_col0 (fun _ _ => rfl)
      have hdet_eq : M₃.det = A.det :=
        det_blockDiag_quarter M₃ A hM₃_00 hM₃_01 hM₃_10 hM₃_11
          hM₃_row0 hM₃_row1 hM₃_col0 hM₃_col1 (fun _ _ => rfl)
      have hcong_pf : pfaffian M₃ = B.det * pfaffian M := by
        rw [← hB_eq, pfaffian_congruence]
      have hcong_det : M₃.det = B.det ^ 2 * M.det := by
        rw [← hB_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        ring
      have hkey : B.det ^ 2 * (pfaffian M) ^ 2 = B.det ^ 2 * M.det := by
        calc B.det ^ 2 * (pfaffian M) ^ 2
            = (B.det * pfaffian M) ^ 2 := by ring
          _ = (pfaffian M₃) ^ 2 := by rw [← hcong_pf]
          _ = (pfaffian A) ^ 2 := by rw [hpf_eq]
          _ = A.det := ih hA_skew
          _ = M₃.det := hdet_eq.symm
          _ = B.det ^ 2 * M.det := hcong_det
      exact mul_left_cancel₀ (pow_ne_zero 2 hB_det) hkey

end CayleyIdentity

section RankTwoMultiaffine

lemma plucker_vanish {m : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (H : Fin m → Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    {k₁ k₂ : Fin m} (hk : k₁ ≠ k₂)
    (u : Matrix (Fin (2 * m)) (Fin 2) R)
    (h1 : H k₁ = u * quarterR R * uᵀ) (h2 : H k₂ = u * quarterR R * uᵀ) :
    ∑ σ : Perm (Fin (2 * m)),
      (Perm.sign σ : ℤ) • ∏ k : Fin m, H k (σ (evenIdx k)) (σ (oddIdx k)) = 0 := by
  let a : Fin (2 * m) := evenIdx k₁
  let b : Fin (2 * m) := oddIdx k₁
  let c : Fin (2 * m) := evenIdx k₂
  let d : Fin (2 * m) := oddIdx k₂
  have hkval : k₁.1 ≠ k₂.1 := fun h => hk (Fin.ext h)
  have hbc : b ≠ c := Fin.ne_of_val_ne (by simp [b, c]; omega)
  have hbd : b ≠ d := Fin.ne_of_val_ne (by simp [b, d]; omega)
  have hcd : c ≠ d := Fin.ne_of_val_ne (by simp [c, d])
  let γ : Perm (Fin (2 * m)) := Equiv.swap b c * Equiv.swap c d
  have hγ_sign : Perm.sign γ = 1 := by
    rw [map_mul, Perm.sign_swap hbc, Perm.sign_swap hcd]
    decide
  have hγ_b : γ b = c := by
    simp [γ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hbc hbd]
  have hγ_c : γ c = d := by
    simp [γ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm]
  have hγ_d : γ d = b := by
    simp [γ, Perm.mul_apply]
  have hγ_fix : ∀ x : Fin (2 * m), x ≠ b → x ≠ c → x ≠ d → γ x = x := by
    intro x hxb hxc hxd
    simp [γ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxc hxd,
      Equiv.swap_apply_of_ne_of_ne hxb hxc]
  have hγ_a : γ a = a :=
    hγ_fix a (Fin.ne_of_val_ne (by simp [a, b]))
      (Fin.ne_of_val_ne (by simp [a, c]; omega))
      (Fin.ne_of_val_ne (by simp [a, d]; omega))
  have hγ2_b : (γ * γ) b = d := by rw [Perm.mul_apply, hγ_b, hγ_c]
  have hγ2_c : (γ * γ) c = b := by rw [Perm.mul_apply, hγ_c, hγ_d]
  have hγ2_d : (γ * γ) d = c := by rw [Perm.mul_apply, hγ_d, hγ_b]
  have hγ2_a : (γ * γ) a = a := by rw [Perm.mul_apply, hγ_a, hγ_a]
  have hγ2_fix : ∀ x : Fin (2 * m), x ≠ b → x ≠ c → x ≠ d → (γ * γ) x = x := by
    intro x hxb hxc hxd
    rw [Perm.mul_apply, hγ_fix x hxb hxc hxd, hγ_fix x hxb hxc hxd]
  let S : R := ∑ σ : Perm (Fin (2 * m)),
    (Perm.sign σ : ℤ) • ∏ k : Fin m, H k (σ (evenIdx k)) (σ (oddIdx k))
  have hshift1 : S = ∑ σ : Perm (Fin (2 * m)),
      (Perm.sign σ : ℤ) • ∏ k : Fin m, H k ((σ * γ) (evenIdx k)) ((σ * γ) (oddIdx k)) := by
    have h := Equiv.sum_comp (Equiv.mulRight γ)
      (fun σ : Perm (Fin (2 * m)) =>
        (Perm.sign σ : ℤ) • ∏ k : Fin m, H k (σ (evenIdx k)) (σ (oddIdx k)))
    refine h.symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [map_mul, hγ_sign]
  have hshift2 : S = ∑ σ : Perm (Fin (2 * m)),
      (Perm.sign σ : ℤ) • ∏ k : Fin m, H k ((σ * (γ * γ)) (evenIdx k)) ((σ * (γ * γ)) (oddIdx k)) := by
    have h := Equiv.sum_comp (Equiv.mulRight (γ * γ))
      (fun σ : Perm (Fin (2 * m)) =>
        (Perm.sign σ : ℤ) • ∏ k : Fin m, H k (σ (evenIdx k)) (σ (oddIdx k)))
    refine h.symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [map_mul, hγ_sign]
  have h3S : (3 : R) * S = 0 := by
    have hadd : (3 : R) * S =
        ∑ σ : Perm (Fin (2 * m)),
          (Perm.sign σ : ℤ) •
            (∏ k : Fin m, H k (σ (evenIdx k)) (σ (oddIdx k)) +
             ∏ k : Fin m, H k ((σ * γ) (evenIdx k)) ((σ * γ) (oddIdx k)) +
             ∏ k : Fin m, H k ((σ * (γ * γ)) (evenIdx k)) ((σ * (γ * γ)) (oddIdx k))) := by
      have h3 : (3 : R) * S = S + S + S := by ring
      rw [h3]
      conv_lhs => arg 1; arg 2; rw [hshift1]
      conv_lhs => arg 2; rw [hshift2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [smul_add, smul_add]
    rw [hadd]
    refine Finset.sum_eq_zero fun σ _ => ?_
    let rest : Finset (Fin m) := (Finset.univ.erase k₁).erase k₂
    have hk₂_mem : k₂ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ k₂⟩
    have hsplit : ∀ τ : Perm (Fin (2 * m)),
        ∏ k : Fin m, H k (τ (evenIdx k)) (τ (oddIdx k)) =
          H k₁ (τ a) (τ b) * (H k₂ (τ c) (τ d) *
            ∏ k ∈ rest, H k (τ (evenIdx k)) (τ (oddIdx k))) := by
      intro τ
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₁),
        ← Finset.mul_prod_erase _ _ hk₂_mem]
    have hrest_eq1 :
        ∏ k ∈ rest, H k ((σ * γ) (evenIdx k)) ((σ * γ) (oddIdx k)) =
          ∏ k ∈ rest, H k (σ (evenIdx k)) (σ (oddIdx k)) := by
      refine Finset.prod_congr rfl fun k hk_mem => ?_
      have hk_ne2 : k ≠ k₂ := (Finset.mem_erase.mp hk_mem).1
      have hk_ne1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk_mem).2).1
      have hv1 : k.1 ≠ k₁.1 := fun h => hk_ne1 (Fin.ext h)
      have hv2 : k.1 ≠ k₂.1 := fun h => hk_ne2 (Fin.ext h)
      have hev : γ (evenIdx k) = evenIdx k :=
        hγ_fix (evenIdx k)
          (Fin.ne_of_val_ne (by simp [b]; omega))
          (Fin.ne_of_val_ne (by simp [c]; omega))
          (Fin.ne_of_val_ne (by simp [d]; omega))
      have hod : γ (oddIdx k) = oddIdx k :=
        hγ_fix (oddIdx k)
          (Fin.ne_of_val_ne (by simp [b]; omega))
          (Fin.ne_of_val_ne (by simp [c]; omega))
          (Fin.ne_of_val_ne (by simp [d]; omega))
      change H k (σ (γ (evenIdx k))) (σ (γ (oddIdx k))) = _
      rw [hev, hod]
    have hrest_eq2 :
        ∏ k ∈ rest, H k ((σ * (γ * γ)) (evenIdx k)) ((σ * (γ * γ)) (oddIdx k)) =
          ∏ k ∈ rest, H k (σ (evenIdx k)) (σ (oddIdx k)) := by
      refine Finset.prod_congr rfl fun k hk_mem => ?_
      have hk_ne2 : k ≠ k₂ := (Finset.mem_erase.mp hk_mem).1
      have hk_ne1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk_mem).2).1
      have hv1 : k.1 ≠ k₁.1 := fun h => hk_ne1 (Fin.ext h)
      have hv2 : k.1 ≠ k₂.1 := fun h => hk_ne2 (Fin.ext h)
      have hev : (γ * γ) (evenIdx k) = evenIdx k :=
        hγ2_fix (evenIdx k)
          (Fin.ne_of_val_ne (by simp [b]; omega))
          (Fin.ne_of_val_ne (by simp [c]; omega))
          (Fin.ne_of_val_ne (by simp [d]; omega))
      have hod : (γ * γ) (oddIdx k) = oddIdx k :=
        hγ2_fix (oddIdx k)
          (Fin.ne_of_val_ne (by simp [b]; omega))
          (Fin.ne_of_val_ne (by simp [c]; omega))
          (Fin.ne_of_val_ne (by simp [d]; omega))
      change H k (σ ((γ * γ) (evenIdx k))) (σ ((γ * γ) (oddIdx k))) = _
      rw [hev, hod]
    have hEntry : ∀ x y : Fin (2 * m),
        (u * quarterR R * uᵀ) x y = u x 0 * u y 1 - u x 1 * u y 0 := by
      intro x y
      simp [quarterR, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hplucker :
        H k₁ (σ a) (σ b) * H k₂ (σ c) (σ d) +
          H k₁ (σ a) (σ c) * H k₂ (σ d) (σ b) +
          H k₁ (σ a) (σ d) * H k₂ (σ b) (σ c) = 0 := by
      rw [h1, h2]
      simp only [hEntry]
      ring
    rw [hsplit σ, hsplit (σ * γ), hsplit (σ * (γ * γ)), hrest_eq1, hrest_eq2]
    have ha1 : (σ * γ) a = σ a := by change σ (γ a) = σ a; rw [hγ_a]
    have hb1 : (σ * γ) b = σ c := by change σ (γ b) = σ c; rw [hγ_b]
    have hc1 : (σ * γ) c = σ d := by change σ (γ c) = σ d; rw [hγ_c]
    have hd1 : (σ * γ) d = σ b := by change σ (γ d) = σ b; rw [hγ_d]
    have ha2 : (σ * (γ * γ)) a = σ a := by change σ ((γ * γ) a) = σ a; rw [hγ2_a]
    have hb2 : (σ * (γ * γ)) b = σ d := by change σ ((γ * γ) b) = σ d; rw [hγ2_b]
    have hc2 : (σ * (γ * γ)) c = σ b := by change σ ((γ * γ) c) = σ b; rw [hγ2_c]
    have hd2 : (σ * (γ * γ)) d = σ c := by change σ ((γ * γ) d) = σ c; rw [hγ2_d]
    rw [ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2]
    have hfactor :
        H k₁ (σ a) (σ b) * (H k₂ (σ c) (σ d) * ∏ k ∈ rest, H k (σ (evenIdx k)) (σ (oddIdx k))) +
          H k₁ (σ a) (σ c) * (H k₂ (σ d) (σ b) * ∏ k ∈ rest, H k (σ (evenIdx k)) (σ (oddIdx k))) +
          H k₁ (σ a) (σ d) * (H k₂ (σ b) (σ c) * ∏ k ∈ rest, H k (σ (evenIdx k)) (σ (oddIdx k))) =
        (H k₁ (σ a) (σ b) * H k₂ (σ c) (σ d) +
          H k₁ (σ a) (σ c) * H k₂ (σ d) (σ b) +
          H k₁ (σ a) (σ d) * H k₂ (σ b) (σ c)) *
          ∏ k ∈ rest, H k (σ (evenIdx k)) (σ (oddIdx k)) := by ring
    rw [hfactor, hplucker, zero_mul, smul_zero]
  have hinv := congrArg (fun x => algebraMap ℚ R (3⁻¹ : ℚ) * x) h3S
  have h3inv : algebraMap ℚ R (3⁻¹ : ℚ) * (3 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  rw [← mul_assoc, h3inv, one_mul, mul_zero] at hinv
  exact hinv

lemma pfaffian_rankTwo_sum_expand {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → Matrix (Fin (2 * m)) (Fin 2) ℝ) :
    pfaffian (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι ℝ) •
      ((u i * quarterR ℝ * (u i)ᵀ).map (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ))) =
    ∑ f : Fin m → ι,
      if Function.Injective f then
        MvPolynomial.C
          (((2 ^ m * m.factorial : ℕ) : ℝ)⁻¹ *
            ∑ σ : Perm (Fin (2 * m)),
              (Perm.sign σ : ℤ) •
                ∏ k : Fin m, (u (f k) * quarterR ℝ * (u (f k))ᵀ) (σ (evenIdx k)) (σ (oddIdx k))) *
          ∏ k : Fin m, MvPolynomial.X (f k)
      else 0 := by
  let w : ι → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := fun i => u i * quarterR ℝ * (u i)ᵀ
  let M : Matrix (Fin (2 * m)) (Fin (2 * m)) (MvPolynomial ι ℝ) :=
    ∑ i : ι, (MvPolynomial.X i : MvPolynomial ι ℝ) • (w i).map MvPolynomial.C
  have hM_apply : ∀ r c, M r c = ∑ i : ι, MvPolynomial.X i * MvPolynomial.C (w i r c) := by
    intro r c
    simp [M, Matrix.sum_apply]
  have hprod : ∀ σ : Perm (Fin (2 * m)),
      ∏ k : Fin m, M (σ (evenIdx k)) (σ (oddIdx k)) =
        ∑ f : Fin m → ι,
          MvPolynomial.C (∏ k : Fin m, w (f k) (σ (evenIdx k)) (σ (oddIdx k))) *
            ∏ k : Fin m, MvPolynomial.X (f k) := by
    intro σ
    simp_rw [hM_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, map_prod, mul_comm]
  have hexpand : pfaffian M =
      ∑ f : Fin m → ι,
        MvPolynomial.C
          (((2 ^ m * m.factorial : ℕ) : ℝ)⁻¹ *
            ∑ σ : Perm (Fin (2 * m)),
              (Perm.sign σ : ℤ) • ∏ k : Fin m, w (f k) (σ (evenIdx k)) (σ (oddIdx k))) *
          ∏ k : Fin m, MvPolynomial.X (f k) := by
    unfold pfaffian pfaffianSum
    simp_rw [hprod, Finset.smul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp_rw [← smul_mul_assoc]
    rw [← Finset.sum_mul, map_mul, map_sum, mul_assoc]
    congr 1
    · change MvPolynomial.C (algebraMap ℚ ℝ (((2 ^ m * m.factorial : ℕ) : ℚ)⁻¹)) = _
      congr 1
      simp
    · congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact (map_zsmul (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ) (Perm.sign σ : ℤ) _).symm
  rw [hexpand]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs with hfinj
  · rfl
  · have hnot : ∃ k₁ k₂ : Fin m, k₁ ≠ k₂ ∧ f k₁ = f k₂ := by
      unfold Function.Injective at hfinj
      push Not at hfinj
      obtain ⟨k₁, k₂, heq, hne⟩ := hfinj
      exact ⟨k₁, k₂, hne, heq⟩
    obtain ⟨k₁, k₂, hne, heq⟩ := hnot
    have hvan : ∑ σ : Perm (Fin (2 * m)),
        (Perm.sign σ : ℤ) • ∏ k : Fin m, w (f k) (σ (evenIdx k)) (σ (oddIdx k)) = 0 :=
      plucker_vanish (fun k => w (f k)) hne (u (f k₁)) rfl (by rw [heq])
    rw [hvan, mul_zero, map_zero, zero_mul]

lemma prod_X_eq_monomial {m : ℕ} {ι : Type*} [DecidableEq ι] (f : Fin m → ι) :
    (∏ k : Fin m, MvPolynomial.X (f k) : MvPolynomial ι ℝ) =
      MvPolynomial.monomial (∑ k : Fin m, Finsupp.single (f k) 1) 1 := by
  have h : ∀ s : Finset (Fin m),
      (∏ k ∈ s, MvPolynomial.X (f k) : MvPolynomial ι ℝ) =
        MvPolynomial.monomial (∑ k ∈ s, Finsupp.single (f k) 1) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  exact h Finset.univ

theorem pfaffian_rankTwo_sum_isHomogeneous {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → Matrix (Fin (2 * m)) (Fin 2) ℝ) :
    (pfaffian (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι ℝ) •
      ((u i * quarterR ℝ * (u i)ᵀ).map (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ)))).IsHomogeneous m := by
  rw [pfaffian_rankTwo_sum_expand]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun f _ => ?_
  split_ifs
  · refine MvPolynomial.IsHomogeneous.C_mul ?_ _
    rw [prod_X_eq_monomial]
    refine MvPolynomial.isHomogeneous_monomial 1 ?_
    rw [map_sum]
    simp
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem pfaffian_rankTwo_sum_isMultiaffine {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → Matrix (Fin (2 * m)) (Fin 2) ℝ) :
    IsMultiaffine (pfaffian (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι ℝ) •
      ((u i * quarterR ℝ * (u i)ᵀ).map (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ)))) := by
  rw [pfaffian_rankTwo_sum_expand]
  refine isMultiaffine_sum _ _ fun f _ => ?_
  split_ifs with hfinj
  · refine isMultiaffine_C_mul _ ?_
    rw [prod_X_eq_monomial]
    refine isMultiaffine_monomial 1 fun i => ?_
    have hsum_apply : ∀ s : Finset (Fin m),
        (∑ k ∈ s, Finsupp.single (f k) 1) i = ∑ k ∈ s, (Finsupp.single (f k) 1) i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_apply]
    have hle : ∑ k : Fin m, (Finsupp.single (f k) 1) i =
        (Finset.univ.filter fun k : Fin m => f k = i).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : f k = i
      · simp [h]
      · simp [h, Finsupp.single_eq_of_ne (Ne.symm h)]
    rw [hle]
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    exact hfinj (hk₁.trans hk₂.symm)
  · exact isMultiaffine_zero

lemma pfaffian_rankTwo_affine {m : ℕ}
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (u : Matrix (Fin (2 * m)) (Fin 2) ℝ) :
    ∃ c : ℝ, ∀ t : ℝ, pfaffian (M + t • (u * quarterR ℝ * uᵀ)) = pfaffian M + t * c := by
  let w : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := u * quarterR ℝ * uᵀ
  have hexp : ∀ t : ℝ,
      pfaffian (M + t • w) =
        ∑ f : Fin m → Bool,
          (t ^ (Finset.univ.filter fun k : Fin m => f k = true).card) *
            (((2 ^ m * m.factorial : ℕ) : ℝ)⁻¹ *
              ∑ σ : Perm (Fin (2 * m)),
                (Perm.sign σ : ℤ) •
                  ∏ k : Fin m, (if f k then w else M) (σ (evenIdx k)) (σ (oddIdx k))) := by
    intro t
    unfold pfaffian pfaffianSum
    have hprod : ∀ σ : Perm (Fin (2 * m)),
        ∏ k : Fin m, (M + t • w) (σ (evenIdx k)) (σ (oddIdx k)) =
          ∑ f : Fin m → Bool,
            t ^ (Finset.univ.filter fun k : Fin m => f k = true).card *
              ∏ k : Fin m, (if f k then w else M) (σ (evenIdx k)) (σ (oddIdx k)) := by
      intro σ
      have hterm : ∀ k : Fin m,
          (M + t • w) (σ (evenIdx k)) (σ (oddIdx k)) =
            ∑ b : Bool, (if b then t else 1) *
              (if b then w else M) (σ (evenIdx k)) (σ (oddIdx k)) := by
        intro k
        simp [add_comm]
      simp_rw [hterm]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin m => f k = true)]
      have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin m => f k = true), (if f k then t else 1) =
          t ^ (Finset.univ.filter fun k : Fin m => f k = true).card := by
        trans (∏ _k ∈ Finset.univ.filter (fun k : Fin m => f k = true), t)
        · refine Finset.prod_congr rfl fun k hk => ?_
          simp [(Finset.mem_filter.mp hk).2]
        · exact Finset.prod_const t
      have h2 : ∏ k ∈ Finset.univ.filter (fun k : Fin m => ¬ f k = true), (if f k then t else 1) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        simp [(Finset.mem_filter.mp hk).2]
      rw [h1, h2, mul_one]
    simp_rw [hprod, Finset.smul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hcoeff : algebraMap ℚ ℝ (((2 ^ m * m.factorial : ℕ) : ℚ)⁻¹) =
        (((2 ^ m * m.factorial : ℕ) : ℝ)⁻¹) := by simp
    rw [hcoeff]
    have hpull : ∑ σ : Perm (Fin (2 * m)),
        (Perm.sign σ : ℤ) • (t ^ (Finset.univ.filter fun k : Fin m => f k = true).card *
          ∏ k : Fin m, (if f k then w else M) (σ (evenIdx k)) (σ (oddIdx k))) =
        t ^ (Finset.univ.filter fun k : Fin m => f k = true).card *
          ∑ σ : Perm (Fin (2 * m)),
            (Perm.sign σ : ℤ) •
              ∏ k : Fin m, (if f k then w else M) (σ (evenIdx k)) (σ (oddIdx k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mul_smul_comm]
    rw [hpull]
    ring
  let coeff : (Fin m → Bool) → ℝ := fun f =>
    (((2 ^ m * m.factorial : ℕ) : ℝ)⁻¹) *
      ∑ σ : Perm (Fin (2 * m)),
        (Perm.sign σ : ℤ) •
          ∏ k : Fin m, (if f k then w else M) (σ (evenIdx k)) (σ (oddIdx k))
  have hvan : ∀ f : Fin m → Bool,
      2 ≤ (Finset.univ.filter fun k : Fin m => f k = true).card → coeff f = 0 := by
    intro f hcard
    have hlt : 1 < (Finset.univ.filter fun k : Fin m => f k = true).card :=
      Nat.lt_of_lt_of_le (by decide) hcard
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp hlt
    have hf1 : f k₁ = true := (Finset.mem_filter.mp hk₁).2
    have hf2 : f k₂ = true := (Finset.mem_filter.mp hk₂).2
    dsimp only [coeff]
    have h0 := plucker_vanish (fun k => if f k then w else M) hne u
      (by simp [hf1, w]) (by simp [hf2, w])
    rw [h0, mul_zero]
  let c : ℝ := ∑ f : Fin m → Bool,
    if (Finset.univ.filter fun k : Fin m => f k = true).card = 1 then coeff f else 0
  refine ⟨c, fun t => ?_⟩
  rw [hexp t]
  have h0_eq : pfaffian M = coeff (fun _ => false) := by
    have h := hexp 0
    simp only [zero_smul, add_zero] at h
    rw [h]
    rw [Finset.sum_eq_single (fun _ : Fin m => false)]
    · simp [coeff]
    · intro f _ hne
      have hpos : 0 < (Finset.univ.filter fun k : Fin m => f k = true).card := by
        refine Finset.card_pos.mpr ?_
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hne
        funext k
        cases hfk : f k
        · rfl
        · have : k ∈ Finset.univ.filter (fun k : Fin m => f k = true) := by simp [hfk]
          rw [hempty] at this
          exact (Finset.notMem_empty k this).elim
      rw [zero_pow (by omega), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsplit :
      ∑ f : Fin m → Bool, t ^ (Finset.univ.filter fun k : Fin m => f k = true).card * coeff f =
        coeff (fun _ => false) +
          ∑ f : Fin m → Bool,
            if (Finset.univ.filter fun k : Fin m => f k = true).card = 1 then t * coeff f else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin m => false))]
    have hfalse : t ^ (Finset.univ.filter fun k : Fin m => (false : Bool) = true).card *
        coeff (fun _ => false) = coeff (fun _ => false) := by simp
    rw [hfalse]
    congr 1
    rw [← Finset.sum_subset (Finset.erase_subset (fun _ : Fin m => false) Finset.univ)]
    · refine Finset.sum_congr rfl fun f hf => ?_
      have hne : f ≠ fun _ => false := Finset.ne_of_mem_erase hf
      have hpos : 1 ≤ (Finset.univ.filter fun k : Fin m => f k = true).card := by
        by_contra hlt
        have hzero : (Finset.univ.filter fun k : Fin m => f k = true) = ∅ :=
          Finset.card_eq_zero.mp (by omega)
        apply hne
        funext k
        cases hfk : f k
        · rfl
        · have : k ∈ Finset.univ.filter (fun k : Fin m => f k = true) := by simp [hfk]
          rw [hzero] at this
          exact (Finset.notMem_empty k this).elim
      by_cases h1 : (Finset.univ.filter fun k : Fin m => f k = true).card = 1
      · simp [h1]
      · simp [h1, hvan f (by omega)]
    · intro f _ hf
      have heq : f = fun _ => false := by
        by_contra hne
        exact hf (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ f⟩)
      subst heq
      simp
  rw [hsplit, ← h0_eq]
  congr 1
  dsimp only [c]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> ring

lemma det_rankTwo_update {m : ℕ} {C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hskew : Cᵀ = -C) (hdet : C.det ≠ 0)
    (u : Matrix (Fin (2 * m)) (Fin 2) ℝ) (t : ℝ) :
    (C + t • (u * quarterR ℝ * uᵀ)).det = C.det * (1 + t * (uᵀ * C⁻¹ * u) 1 0) ^ 2 := by
  have hinv_skew : C⁻¹ᵀ = -C⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hskew]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
  have hblock_skew : (uᵀ * C⁻¹ * u)ᵀ = -(uᵀ * C⁻¹ * u) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hinv_skew,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  set α : ℝ := (uᵀ * C⁻¹ * u) 1 0
  have hblock : uᵀ * C⁻¹ * u = (-α) • quarterR ℝ := by
    have h00 : (uᵀ * C⁻¹ * u) 0 0 = 0 := by
      have h := congrFun (congrFun hblock_skew 0) 0
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    have h11 : (uᵀ * C⁻¹ * u) 1 1 = 0 := by
      have h := congrFun (congrFun hblock_skew 1) 1
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    have h01 : (uᵀ * C⁻¹ * u) 0 1 = -α := by
      have h := congrFun (congrFun hblock_skew 0) 1
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quarterR, h00, h11, h01, α]
  have hV : C + t • (u * quarterR ℝ * uᵀ) = C + u * (t • (quarterR ℝ * uᵀ)) := by
    rw [Matrix.mul_smul, Matrix.mul_assoc]
  rw [hV, Matrix.det_add_mul u (t • (quarterR ℝ * uᵀ)) (isUnit_iff_ne_zero.mpr hdet)]
  congr 1
  have hprod : (t • (quarterR ℝ * uᵀ)) * C⁻¹ * u = (t * α) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (quarterR ℝ),
      Matrix.mul_assoc (quarterR ℝ), hblock, Matrix.mul_smul,
      quarterR_sq ℝ, smul_neg, neg_smul, neg_neg, smul_smul]
  rw [hprod]
  have hmat : (1 : Matrix (Fin 2) (Fin 2) ℝ) + (t * α) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 + t * α) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [add_smul, one_smul]
  rw [hmat, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

theorem pfaffian_rankTwo_update {m : ℕ} {C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hskew : Cᵀ = -C) (hdet : C.det ≠ 0)
    (u : Matrix (Fin (2 * m)) (Fin 2) ℝ) (t : ℝ) :
    pfaffian (C + t • (u * quarterR ℝ * uᵀ)) =
      pfaffian C * (1 + t * (uᵀ * C⁻¹ * u) 1 0) := by
  obtain ⟨b, hb⟩ := pfaffian_rankTwo_affine C u
  set a : ℝ := pfaffian C
  set α : ℝ := (uᵀ * C⁻¹ * u) 1 0
  have ha : a ≠ 0 := by
    intro h0
    have hsq := pfaffian_sq_eq_det hskew
    rw [show pfaffian C = a from rfl, h0, zero_pow two_ne_zero] at hsq
    exact hdet hsq.symm
  have hsq_all : ∀ x : ℝ, (a + x * b) ^ 2 = (a * (1 + x * α)) ^ 2 := by
    intro x
    have hskew_x : (C + x • (u * quarterR ℝ * uᵀ))ᵀ = -(C + x • (u * quarterR ℝ * uᵀ)) := by
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, quarterR_transpose ℝ, hskew, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc, smul_neg, neg_add]
    have h1 := pfaffian_sq_eq_det hskew_x
    rw [hb x, det_rankTwo_update hskew hdet u x, ← pfaffian_sq_eq_det hskew] at h1
    change (a + x * b) ^ 2 = a ^ 2 * (1 + x * α) ^ 2 at h1
    linarith [h1]
  have h1 := hsq_all 1
  have h2 := hsq_all 2
  have hb_eq : b = a * α := by
    by_contra hne
    have hf1 : (b - a * α) * (2 * a + b + a * α) = 0 := by nlinarith [h1]
    have hf2 : (b - a * α) * (a + b + a * α) = 0 := by nlinarith [h2]
    have hne' : b - a * α ≠ 0 := sub_ne_zero.mpr hne
    have e1 := (mul_eq_zero.mp hf1).resolve_left hne'
    have e2 := (mul_eq_zero.mp hf2).resolve_left hne'
    exact ha (by linarith)
  rw [hb t, hb_eq]
  ring

end RankTwoMultiaffine

end Conway99.Transport
