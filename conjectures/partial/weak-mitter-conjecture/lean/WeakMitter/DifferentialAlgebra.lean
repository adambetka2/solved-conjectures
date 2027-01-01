module

public import WeakMitter.Statement
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finsupp.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

def unitIdx {n : ℕ} (i : Fin n) : Fin n → ℕ := Pi.single i 1

def unitVec {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1

lemma unitIdx_same {n : ℕ} (i : Fin n) : unitIdx i i = 1 := by
  simp [unitIdx]

lemma unitIdx_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : unitIdx i j = 0 := by
  simp [unitIdx, Pi.single_eq_of_ne h]

lemma unitVec_same {n : ℕ} (i : Fin n) : unitVec i i = 1 := by
  simp [unitVec]

lemma unitVec_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : unitVec i j = 0 := by
  simp [unitVec, Pi.single_eq_of_ne h]

lemma contDiff_coord {n : ℕ} (j : Fin n) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Fin n → ℝ => x j) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff

lemma contDiff_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin n → ℝ) → ℝ) (hF : ∀ a ∈ s, ContDiff ℝ (∞ : WithTop ℕ∞) (F a)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => ∏ a ∈ s, F a x) := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using (contDiff_const : ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : Fin n → ℝ => (1 : ℝ)))
  | cons a s ha ih =>
    have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (F a) := hF a (Finset.mem_cons_self a s)
    have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => ∏ b ∈ s, F b x) :=
      ih fun b hb => hF b (Finset.mem_cons_of_mem hb)
    simpa [Finset.prod_cons] using h1.mul h2

lemma partialDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun _ => c) x = 0 := by
  unfold partialDeriv
  rw [fderiv_const_apply]
  rfl

lemma partialDeriv_neg {n : ℕ} (i : Fin n) (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun y => -φ y) x = -partialDeriv i φ x := by
  unfold partialDeriv
  change (fderiv ℝ (-φ) x) (Pi.single i 1) = _
  rw [fderiv_neg]
  rfl

lemma partialDeriv_sub {n : ℕ} (i : Fin n) {φ ψ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (x : Fin n → ℝ) :
    partialDeriv i (fun y => φ y - ψ y) x = partialDeriv i φ x - partialDeriv i ψ x := by
  unfold partialDeriv
  change (fderiv ℝ (φ - ψ) x) (Pi.single i 1) = _
  rw [fderiv_sub (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
  rfl

lemma partialDeriv_mul {n : ℕ} (i : Fin n) {φ ψ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (x : Fin n → ℝ) :
    partialDeriv i (fun y => φ y * ψ y) x =
      partialDeriv i φ x * ψ x + φ x * partialDeriv i ψ x := by
  unfold partialDeriv
  have hf : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable (by simp) x).hasFDerivAt
  have hg : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hψ.differentiable (by simp) x).hasFDerivAt
  have hmul : HasFDerivAt (fun y => φ y * ψ y) (φ x • fderiv ℝ ψ x + ψ x • fderiv ℝ φ x) x :=
    hf.mul hg
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma partialDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n)
    (F : ι → (Fin n → ℝ) → ℝ) (hF : ∀ a ∈ s, ContDiff ℝ (∞ : WithTop ℕ∞) (F a))
    (x : Fin n → ℝ) :
    partialDeriv i (fun y => ∑ a ∈ s, F a y) x = ∑ a ∈ s, partialDeriv i (F a) x := by
  unfold partialDeriv
  have hdiff : ∀ a ∈ s, DifferentiableAt ℝ (F a) x :=
    fun a ha => (hF a ha).differentiable (by simp) x
  have hsum : HasFDerivAt (fun y => ∑ a ∈ s, F a y) (∑ a ∈ s, fderiv ℝ (F a) x) x :=
    HasFDerivAt.fun_sum fun a ha => (hdiff a ha).hasFDerivAt
  rw [hsum.fderiv]
  clear hF hdiff hsum
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    simp only [add_apply, ih]

lemma partialDeriv_coord {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ => y j) x = if j = i then 1 else 0 := by
  unfold partialDeriv
  have h : HasFDerivAt (fun y : Fin n → ℝ => y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt
  rw [h.fderiv]
  simp [Pi.single_apply]

lemma partialDeriv_linear {n : ℕ} (i : Fin n) (ξ : Fin n → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ => t * ∑ j : Fin n, ξ j * y j) x = t * ξ i := by
  have hlin : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Fin n → ℝ => ∑ j : Fin n, ξ j * y j) :=
    ContDiff.sum fun j _ => contDiff_const.mul (contDiff_coord j)
  have h1 : (fun y : Fin n → ℝ => t * ∑ j : Fin n, ξ j * y j) =
      t • (fun y : Fin n → ℝ => ∑ j : Fin n, ξ j * y j) := rfl
  rw [h1, partialDeriv_smul i t hlin x]
  rw [partialDeriv_sum Finset.univ i (fun j y => ξ j * y j)
    (fun j _ => contDiff_const.mul (contDiff_coord j)) x]
  have hterm : ∀ j : Fin n, partialDeriv i (fun y : Fin n → ℝ => ξ j * y j) x =
      if j = i then ξ i else 0 := by
    intro j
    rw [partialDeriv_mul i contDiff_const (contDiff_coord j) x,
      partialDeriv_const, zero_mul, zero_add, partialDeriv_coord]
    split_ifs with hji
    · subst hji; ring
    · ring
  simp [hterm]

lemma partialDeriv_comp_exp {n : ℕ} (i : Fin n) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (x : Fin n → ℝ) :
    partialDeriv i (fun y => Real.exp (φ y)) x = Real.exp (φ x) * partialDeriv i φ x := by
  unfold partialDeriv
  have hf : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable (by simp) x).hasFDerivAt
  have he : HasDerivAt Real.exp (Real.exp (φ x)) (φ x) := Real.hasDerivAt_exp (φ x)
  have hcomp : HasFDerivAt (fun y => Real.exp (φ y)) (Real.exp (φ x) • fderiv ℝ φ x) x :=
    he.comp_hasFDerivAt x hf
  rw [hcomp.fderiv]
  simp [smul_apply, smul_eq_mul]

lemma partialDeriv_comm {n : ℕ} (i j : Fin n) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (x : Fin n → ℝ) :
    partialDeriv i (partialDeriv j φ) x = partialDeriv j (partialDeriv i φ) x := by
  have hsymm : fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ φ) x (Pi.single j 1) (Pi.single i 1) := by
    have h2 : ContDiffAt ℝ (∞ : WithTop ℕ∞) φ x := hφ.contDiffAt
    have hmin : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by simp
    exact h2.isSymmSndFDerivAt hmin (Pi.single i 1) (Pi.single j 1)
  have hclm : ∀ k l : Fin n,
      partialDeriv k (partialDeriv l φ) x =
        fderiv ℝ (fderiv ℝ φ) x (Pi.single k 1) (Pi.single l 1) := by
    intro k l
    unfold partialDeriv
    have hfd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
      ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
    let hev : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single l (1 : ℝ))
    have hcomp : HasFDerivAt (fun y => fderiv ℝ φ y (Pi.single l 1))
        (hev.comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
      hev.hasFDerivAt.comp x hfd
    rw [hcomp.fderiv]
    rfl
  rw [hclm i j, hclm j i, hsymm]

lemma contDiff_iterCoord {n : ℕ} (i : Fin n) (k : ℕ) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) ((partialDeriv i)^[k] φ) := by
  induction k with
  | zero => exact hφ
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact contDiff_partialDeriv i ih

lemma partialDeriv_iter_comm {n : ℕ} (i j : Fin n) (k : ℕ) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    partialDeriv i ((partialDeriv j)^[k] φ) = (partialDeriv j)^[k] (partialDeriv i φ) := by
  induction k generalizing φ with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hk := contDiff_iterCoord j k hφ
    have h1 : partialDeriv i (partialDeriv j ((partialDeriv j)^[k] φ)) =
        partialDeriv j (partialDeriv i ((partialDeriv j)^[k] φ)) := by
      ext x
      exact partialDeriv_comm i j hk x
    rw [h1, ih hφ]

def iterPartialAux {n : ℕ} : List (Fin n) → (Fin n → ℕ) → ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → ℝ)
  | [], _, φ => φ
  | i :: tl, α, φ => (partialDeriv i)^[α i] (iterPartialAux tl α φ)

def iterPartial {n : ℕ} (α : Fin n → ℕ) (φ : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  iterPartialAux (List.finRange n) α φ

lemma contDiff_iterPartialAux {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (iterPartialAux l α φ) := by
  induction l with
  | nil => exact hφ
  | cons i tl ih =>
    exact contDiff_iterCoord i (α i) ih

lemma contDiff_iterPartial {n : ℕ} (α : Fin n → ℕ) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (iterPartial α φ) :=
  contDiff_iterPartialAux (List.finRange n) α hφ

lemma iterPartialAux_congr_alpha {n : ℕ} (l : List (Fin n)) (α β : Fin n → ℕ)
    (h : ∀ k ∈ l, α k = β k) (φ : (Fin n → ℝ) → ℝ) :
    iterPartialAux l α φ = iterPartialAux l β φ := by
  induction l with
  | nil => rfl
  | cons i tl ih =>
    simp only [iterPartialAux]
    rw [h i (by simp), ih (fun k hk => h k (by simp [hk]))]

lemma iterPartialAux_single_add {n : ℕ} (i : Fin n) (l : List (Fin n)) (hl : l.Nodup)
    (hi : i ∈ l) (α : Fin n → ℕ) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    iterPartialAux l (α + unitIdx i) φ = partialDeriv i (iterPartialAux l α φ) := by
  induction l with
  | nil => cases hi
  | cons j tl ih =>
    rw [List.nodup_cons] at hl
    simp only [iterPartialAux]
    by_cases hji : j = i
    · subst hji
      have htl : iterPartialAux tl (α + unitIdx j) φ = iterPartialAux tl α φ :=
        iterPartialAux_congr_alpha tl _ _ (fun k hk => by
          have hkj : k ≠ j := fun h => hl.1 (h ▸ hk)
          change α k + unitIdx j k = α k
          rw [unitIdx_ne hkj, add_zero]) φ
      rw [htl]
      have hαj : (α + unitIdx j) j = α j + 1 := by
        change α j + unitIdx j j = α j + 1
        rw [unitIdx_same]
      rw [hαj, Function.iterate_succ_apply']
    · have hi' : i ∈ tl := by
        cases hi with
        | head => exact absurd rfl hji
        | tail _ h => exact h
      have hαj : (α + unitIdx i) j = α j := by
        change α j + unitIdx i j = α j
        rw [unitIdx_ne hji, add_zero]
      rw [hαj, ih hl.2 hi', ← partialDeriv_iter_comm i j (α j) (contDiff_iterPartialAux tl α hφ)]

lemma iterPartial_add_unitIdx {n : ℕ} (i : Fin n) (α : Fin n → ℕ) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    iterPartial (α + unitIdx i) φ = partialDeriv i (iterPartial α φ) :=
  iterPartialAux_single_add i (List.finRange n) (List.nodup_finRange n)
    (List.mem_finRange i) α hφ

lemma iterPartial_zero {n : ℕ} (φ : (Fin n → ℝ) → ℝ) :
    iterPartial (0 : Fin n → ℕ) φ = φ := by
  unfold iterPartial
  have aux : ∀ l : List (Fin n), iterPartialAux l 0 φ = φ := by
    intro l
    induction l with
    | nil => rfl
    | cons i tl ih => simp [iterPartialAux, ih]
  exact aux (List.finRange n)

lemma iterPartial_add_fn {n : ℕ} (α : Fin n → ℕ) {φ ψ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) :
    iterPartial α (φ + ψ) = iterPartial α φ + iterPartial α ψ := by
  unfold iterPartial
  have aux : ∀ l : List (Fin n),
      iterPartialAux l α (φ + ψ) = iterPartialAux l α φ + iterPartialAux l α ψ := by
    intro l
    induction l with
    | nil => rfl
    | cons i tl ih =>
      simp only [iterPartialAux]
      rw [ih]
      have ha := contDiff_iterPartialAux tl α hφ
      have hb := contDiff_iterPartialAux tl α hψ
      generalize iterPartialAux tl α φ = u at ha ⊢
      generalize iterPartialAux tl α ψ = v at hb ⊢
      induction α i with
      | zero => rfl
      | succ k ihk =>
        simp only [Function.iterate_succ_apply']
        rw [ihk]
        ext x
        exact partialDeriv_add i (contDiff_iterCoord i k ha) (contDiff_iterCoord i k hb) x
  exact aux (List.finRange n)

lemma iterPartial_smul_fn {n : ℕ} (α : Fin n → ℕ) (c : ℝ) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    iterPartial α (c • φ) = c • iterPartial α φ := by
  unfold iterPartial
  have aux : ∀ l : List (Fin n),
      iterPartialAux l α (c • φ) = c • iterPartialAux l α φ := by
    intro l
    induction l with
    | nil => rfl
    | cons i tl ih =>
      simp only [iterPartialAux]
      rw [ih]
      have ha := contDiff_iterPartialAux tl α hφ
      generalize iterPartialAux tl α φ = u at ha ⊢
      induction α i with
      | zero => rfl
      | succ k ihk =>
        simp only [Function.iterate_succ_apply']
        rw [ihk]
        ext x
        exact partialDeriv_smul i c (contDiff_iterCoord i k ha) x
  exact aux (List.finRange n)

def expLin {n : ℕ} (ξ : Fin n → ℝ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (t * ∑ j : Fin n, ξ j * x j)

lemma contDiff_expLin {n : ℕ} (ξ : Fin n → ℝ) (t : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (expLin ξ t) := by
  unfold expLin
  exact Real.contDiff_exp.comp
    (contDiff_const.mul (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_coord j)))

lemma partialDeriv_expLin {n : ℕ} (i : Fin n) (ξ : Fin n → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    partialDeriv i (expLin ξ t) x = t * ξ i * expLin ξ t x := by
  unfold expLin
  have hlin : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Fin n → ℝ => t * ∑ j : Fin n, ξ j * y j) :=
    contDiff_const.mul (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_coord j))
  rw [partialDeriv_comp_exp i hlin x, partialDeriv_linear i ξ t x]
  ring

def multiDeg {n : ℕ} (α : Fin n → ℕ) : ℕ := ∑ i : Fin n, α i

def monomEval {n : ℕ} (α : Fin n → ℕ) (ξ : Fin n → ℝ) : ℝ := ∏ i : Fin n, ξ i ^ α i

def monomDeriv {n : ℕ} (i : Fin n) (α : Fin n → ℕ) (ξ : Fin n → ℝ) : ℝ :=
  if α i = 0 then 0 else (α i : ℝ) * ∏ j : Fin n, ξ j ^ (if j = i then α j - 1 else α j)

lemma contDiff_monomEval {n : ℕ} (α : Fin n → ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (monomEval α) :=
  contDiff_finset_prod Finset.univ (fun j η => η j ^ α j)
    fun j _ => (contDiff_coord j).pow (α j)

lemma multiDeg_add_unitIdx {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    multiDeg (α + unitIdx i) = multiDeg α + 1 := by
  unfold multiDeg
  rw [← Finset.add_sum_erase Finset.univ (fun j => (α + unitIdx i) j) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)]
  have hi : (α + unitIdx i) i = α i + 1 := by
    change α i + unitIdx i i = α i + 1; rw [unitIdx_same]
  have hrest : ∑ j ∈ Finset.univ.erase i, (α + unitIdx i) j =
      ∑ j ∈ Finset.univ.erase i, α j :=
    Finset.sum_congr rfl fun j hj => by
      change α j + unitIdx i j = α j
      rw [unitIdx_ne (Finset.ne_of_mem_erase hj), add_zero]
  rw [hi, hrest]
  omega

lemma monomEval_add_unitIdx {n : ℕ} (α : Fin n → ℕ) (i : Fin n) (ξ : Fin n → ℝ) :
    monomEval (α + unitIdx i) ξ = ξ i * monomEval α ξ := by
  unfold monomEval
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ξ j ^ (α + unitIdx i) j) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => ξ j ^ α j) (Finset.mem_univ i)]
  have hi : ξ i ^ (α + unitIdx i) i = ξ i * ξ i ^ α i := by
    have : (α + unitIdx i) i = α i + 1 := by change α i + unitIdx i i = α i + 1; rw [unitIdx_same]
    rw [this, pow_succ']
  have hrest : ∏ j ∈ Finset.univ.erase i, ξ j ^ (α + unitIdx i) j =
      ∏ j ∈ Finset.univ.erase i, ξ j ^ α j :=
    Finset.prod_congr rfl fun j hj => by
      have : (α + unitIdx i) j = α j := by
        change α j + unitIdx i j = α j; rw [unitIdx_ne (Finset.ne_of_mem_erase hj), add_zero]
      rw [this]
  rw [hi, hrest, mul_assoc]

lemma partialDeriv_monomEval {n : ℕ} (i : Fin n) (α : Fin n → ℕ) (ξ : Fin n → ℝ) :
    partialDeriv i (monomEval α) ξ = monomDeriv i α ξ := by
  unfold monomEval monomDeriv
  have hsplit : (fun η : Fin n → ℝ => ∏ j : Fin n, η j ^ α j) =
      fun η => η i ^ α i * ∏ j ∈ Finset.univ.erase i, η j ^ α j := by
    ext η
    rw [← Finset.mul_prod_erase Finset.univ (fun j => η j ^ α j) (Finset.mem_univ i)]
  rw [hsplit]
  have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun η : Fin n → ℝ => η i ^ α i) :=
    (contDiff_coord i).pow (α i)
  have h2 : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun η : Fin n → ℝ => ∏ j ∈ Finset.univ.erase i, η j ^ α j) :=
    contDiff_finset_prod (Finset.univ.erase i) (fun j η => η j ^ α j)
      fun j _ => (contDiff_coord j).pow (α j)
  rw [partialDeriv_mul i h1 h2 ξ]
  have hd2 : partialDeriv i (fun η : Fin n → ℝ => ∏ j ∈ Finset.univ.erase i, η j ^ α j) ξ = 0 := by
    unfold partialDeriv
    have hconst : ∀ s : ℝ,
        (∏ j ∈ Finset.univ.erase i, (ξ + s • unitVec i) j ^ α j) =
        ∏ j ∈ Finset.univ.erase i, ξ j ^ α j := by
      intro s
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hjv : (ξ + s • unitVec i) j = ξ j := by
        change ξ j + s * unitVec i j = ξ j
        rw [unitVec_ne hji, mul_zero, add_zero]
      rw [hjv]
    have hpath : HasDerivAt (fun s : ℝ => ξ + s • unitVec i) (unitVec i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVec i)).const_add ξ
    have hfd : HasFDerivAt (fun η : Fin n → ℝ => ∏ j ∈ Finset.univ.erase i, η j ^ α j)
        (fderiv ℝ (fun η : Fin n → ℝ => ∏ j ∈ Finset.univ.erase i, η j ^ α j) ξ)
        (ξ + (0 : ℝ) • unitVec i) := by
      simpa using (h2.differentiable (by simp) ξ).hasFDerivAt
    have hline := hfd.comp_hasDerivAt 0 hpath
    have hline0 : HasDerivAt (fun s : ℝ => ∏ j ∈ Finset.univ.erase i,
        (ξ + s • unitVec i) j ^ α j) 0 0 := by
      have heq : (fun s : ℝ => ∏ j ∈ Finset.univ.erase i,
          (ξ + s • unitVec i) j ^ α j) =
          fun _ => ∏ j ∈ Finset.univ.erase i, ξ j ^ α j := funext hconst
      rw [heq]
      exact hasDerivAt_const 0 _
    exact hline.unique hline0
  rw [hd2, mul_zero, add_zero]
  have hd1 : partialDeriv i (fun η : Fin n → ℝ => η i ^ α i) ξ =
      if α i = 0 then 0 else (α i : ℝ) * ξ i ^ (α i - 1) := by
    cases hk : α i with
    | zero =>
      simp only [pow_zero, ↓reduceIte]
      exact partialDeriv_const i 1 ξ
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      unfold partialDeriv
      have hpow : HasDerivAt (fun r : ℝ => r ^ (k + 1)) ((k + 1 : ℕ) * ξ i ^ k) (ξ i) :=
        hasDerivAt_pow (k + 1) (ξ i)
      have hproj : HasFDerivAt (fun η : Fin n → ℝ => η i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) ξ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
      have hcomp : HasFDerivAt ((fun r : ℝ => r ^ (k + 1)) ∘ (fun η : Fin n → ℝ => η i))
          (((k + 1 : ℕ) * ξ i ^ k) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) ξ :=
        hpow.comp_hasFDerivAt ξ hproj
      rw [show (fun η : Fin n → ℝ => η i ^ (k + 1)) =
          ((fun r : ℝ => r ^ (k + 1)) ∘ (fun η : Fin n → ℝ => η i)) from rfl, hcomp.fderiv]
      simp [smul_apply, smul_eq_mul, Pi.single_eq_same]
  rw [hd1]
  split_ifs with h0
  · simp
  · rw [mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => ξ j ^ (if j = i then α j - 1 else α j)) (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]

lemma monomDeriv_add_unitIdx {n : ℕ} (i j : Fin n) (α : Fin n → ℕ) (ξ : Fin n → ℝ) :
    monomDeriv j (α + unitIdx i) ξ =
      (if j = i then monomEval α ξ else 0) + ξ i * monomDeriv j α ξ := by
  have h1 : monomEval (α + unitIdx i) = fun η => η i * monomEval α η :=
    funext fun η => monomEval_add_unitIdx α i η
  rw [← partialDeriv_monomEval, h1]
  rw [partialDeriv_mul j (contDiff_coord i) (contDiff_monomEval α) ξ,
    partialDeriv_coord, partialDeriv_monomEval]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

lemma conj_iterPartial_poly {n : ℕ} (α : Fin n → ℕ) (ξ : Fin n → ℝ)
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u) :
    ∃ c : ℕ → (Fin n → ℝ) → ℝ,
      (∀ k, ContDiff ℝ (∞ : WithTop ℕ∞) (c k)) ∧
      (∀ k > multiDeg α, ∀ x, c k x = 0) ∧
      (∀ x, c (multiDeg α) x = monomEval α ξ * u x) ∧
      (multiDeg α ≥ 1 → ∀ x, c (multiDeg α - 1) x =
        ∑ j : Fin n, monomDeriv j α ξ * partialDeriv j u x) ∧
      (∀ t x, iterPartial α (fun y => u y * expLin ξ t y) x =
        (∑ k ∈ Finset.range (multiDeg α + 1), t ^ k * c k x) * expLin ξ t x) := by
  have hind : ∀ m : ℕ, ∀ α : Fin n → ℕ, multiDeg α = m →
      ∃ c : ℕ → (Fin n → ℝ) → ℝ,
        (∀ k, ContDiff ℝ (∞ : WithTop ℕ∞) (c k)) ∧
        (∀ k > m, ∀ x, c k x = 0) ∧
        (∀ x, c m x = monomEval α ξ * u x) ∧
        (m ≥ 1 → ∀ x, c (m - 1) x = ∑ j : Fin n, monomDeriv j α ξ * partialDeriv j u x) ∧
        (∀ t x, iterPartial α (fun y => u y * expLin ξ t y) x =
          (∑ k ∈ Finset.range (m + 1), t ^ k * c k x) * expLin ξ t x) := by
    intro m
    induction m with
    | zero =>
      intro α hα
      have hα0 : α = 0 := by
        ext i
        have hle : α i ≤ ∑ j : Fin n, α j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
        have : α i ≤ 0 := hα ▸ hle
        exact Nat.eq_zero_of_le_zero this
      subst hα0
      refine ⟨fun k => if k = 0 then u else fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        by_cases hk : k = 0
        · simp only [hk, ↓reduceIte]; exact hu
        · simp only [hk, ↓reduceIte]; exact contDiff_const
      · intro k hk x; simp [Nat.ne_of_gt hk]
      · intro x; simp [monomEval]
      · intro h; omega
      · intro t x; simp [iterPartial_zero]
    | succ m ih =>
      intro α hα
      have hex : ∃ i : Fin n, 0 < α i := by
        by_contra h
        push Not at h
        have h0 : multiDeg α = 0 := by
          unfold multiDeg
          exact Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
        omega
      rcases hex with ⟨i, hi⟩
      let β : Fin n → ℕ := Function.update α i (α i - 1)
      have hαβ : α = β + unitIdx i := by
        ext j
        change α j = β j + unitIdx i j
        by_cases hji : j = i
        · subst hji; rw [unitIdx_same]; simp [β, Nat.sub_add_cancel hi]
        · rw [unitIdx_ne hji, add_zero]; simp [β, hji]
      have hdegβ : multiDeg β = m := by
        have hsum := multiDeg_add_unitIdx β i
        rw [← hαβ, hα] at hsum
        omega
      rcases ih β hdegβ with ⟨c, hc_smooth, hc_zero, hc_top, hc_sub, hc_eq⟩
      let c' : ℕ → (Fin n → ℝ) → ℝ := fun k x =>
        partialDeriv i (c k) x + (if k = 0 then 0 else ξ i * c (k - 1) x)
      refine ⟨c', ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        refine (contDiff_partialDeriv i (hc_smooth k)).add ?_
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte]; exact contDiff_const
        · simp only [hk0, ↓reduceIte]; exact contDiff_const.mul (hc_smooth (k - 1))
      · intro k hk x
        have hk1 : k > m := by omega
        have hk2 : k - 1 > m := by omega
        have hck : c k = fun _ => 0 := funext (hc_zero k hk1)
        simp only [c', hck, partialDeriv_const, hc_zero (k - 1) hk2 x, mul_zero, ite_self, add_zero]
      · intro x
        have hcm1 : c (m + 1) = fun _ => 0 := funext (hc_zero (m + 1) (by omega))
        simp only [c', hcm1, partialDeriv_const, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel, zero_add, hc_top x]
        rw [hαβ, monomEval_add_unitIdx]
        ring
      · intro _ x
        simp only [Nat.add_sub_cancel, c']
        have hdtop : partialDeriv i (c m) x = monomEval β ξ * partialDeriv i u x := by
          have heq : c m = fun y => monomEval β ξ * u y := funext hc_top
          rw [heq, partialDeriv_mul i contDiff_const hu x, partialDeriv_const, zero_mul, zero_add]
        rw [hdtop, hαβ]
        have hmd : ∑ j : Fin n, monomDeriv j (β + unitIdx i) ξ * partialDeriv j u x =
            monomEval β ξ * partialDeriv i u x +
              ξ i * ∑ j : Fin n, monomDeriv j β ξ * partialDeriv j u x := by
          have hterm : ∀ j : Fin n,
              monomDeriv j (β + unitIdx i) ξ * partialDeriv j u x =
              (if j = i then monomEval β ξ * partialDeriv i u x else 0) +
                ξ i * (monomDeriv j β ξ * partialDeriv j u x) := by
            intro j
            rw [monomDeriv_add_unitIdx i j β ξ]
            split_ifs with hji
            · subst hji; ring
            · ring
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            ← Finset.mul_sum]
        rw [hmd]
        cases m with
        | zero =>
          simp only [↓reduceIte, add_zero]
          have hβ0 : β = 0 := by
            ext j
            have hle : β j ≤ ∑ k : Fin n, β k :=
              Finset.single_le_sum (fun k _ => Nat.zero_le (β k)) (Finset.mem_univ j)
            have : β j ≤ 0 := hdegβ ▸ hle
            exact Nat.eq_zero_of_le_zero this
          rw [hβ0]
          simp [monomDeriv]
        | succ m' =>
          have hne0 : ¬(m' + 1 = 0) := by omega
          simp only [hne0, ↓reduceIte, hc_sub (by omega) x]
      · intro t x
        rw [hαβ, iterPartial_add_unitIdx i β (hu.mul (contDiff_expLin ξ t))]
        have heq : iterPartial β (fun y => u y * expLin ξ t y) =
            fun y => (∑ k ∈ Finset.range (m + 1), t ^ k * c k y) * expLin ξ t y :=
          funext (hc_eq t)
        rw [heq]
        have hpoly : ContDiff ℝ (∞ : WithTop ℕ∞)
            (fun y => ∑ k ∈ Finset.range (m + 1), t ^ k * c k y) :=
          ContDiff.sum fun k _ => contDiff_const.mul (hc_smooth k)
        rw [partialDeriv_mul i hpoly (contDiff_expLin ξ t) x, partialDeriv_expLin i ξ t x]
        rw [partialDeriv_sum (Finset.range (m + 1)) i (fun k y => t ^ k * c k y)
          (fun k _ => contDiff_const.mul (hc_smooth k)) x]
        have hterm1 : ∀ k ∈ Finset.range (m + 1),
            partialDeriv i (fun y => t ^ k * c k y) x = t ^ k * partialDeriv i (c k) x := by
          intro k _
          rw [partialDeriv_mul i contDiff_const (hc_smooth k) x,
            partialDeriv_const, zero_mul, zero_add]
        rw [Finset.sum_congr rfl hterm1]
        have hsum_eq :
            (∑ k ∈ Finset.range (m + 1), t ^ k * partialDeriv i (c k) x) +
              (∑ k ∈ Finset.range (m + 1), t ^ k * c k x) * (t * ξ i) =
            ∑ k ∈ Finset.range (m + 2), t ^ k * c' k x := by
          rw [Finset.sum_mul]
          have hshift :
              ∑ k ∈ Finset.range (m + 1), t ^ k * c k x * (t * ξ i) =
              ∑ k ∈ Finset.range (m + 2), t ^ k * (if k = 0 then 0 else ξ i * c (k - 1) x) := by
            symm
            rw [Finset.sum_range_succ']
            simp only [↓reduceIte, mul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, Nat.add_sub_cancel]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [pow_succ]; ring
          have hcm1 : partialDeriv i (c (m + 1)) x = 0 := by
            have h0 : c (m + 1) = fun _ => 0 := funext (hc_zero (m + 1) (by omega))
            rw [h0, partialDeriv_const]
          have hext :
              ∑ k ∈ Finset.range (m + 1), t ^ k * partialDeriv i (c k) x =
              ∑ k ∈ Finset.range (m + 2), t ^ k * partialDeriv i (c k) x := by
            symm
            rw [Finset.sum_range_succ, hcm1, mul_zero, add_zero]
          rw [hext, hshift, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [c']; ring
        rw [← hsum_eq]
        ring
  exact hind (multiDeg α) α rfl

abbrev DiffOp (n : ℕ) := (Fin n → ℕ) →₀ SmoothFn n

def smoothFnMul {n : ℕ} (a b : SmoothFn n) : SmoothFn n :=
  ⟨fun x => a.1 x * b.1 x, mem_smoothFn.mpr ((mem_smoothFn.mp a.2).mul (mem_smoothFn.mp b.2))⟩

def smoothFnPartial {n : ℕ} (i : Fin n) (a : SmoothFn n) : SmoothFn n :=
  ⟨partialDeriv i a.1, mem_smoothFn.mpr (contDiff_partialDeriv i (mem_smoothFn.mp a.2))⟩

def smoothFnIterPartial {n : ℕ} (α : Fin n → ℕ) (a : SmoothFn n) : SmoothFn n :=
  ⟨iterPartial α a.1, mem_smoothFn.mpr (contDiff_iterPartial α (mem_smoothFn.mp a.2))⟩

lemma coe_sum_smoothFn {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → SmoothFn n) (x : Fin n → ℝ) :
    (∑ a ∈ s, F a).1 x = ∑ a ∈ s, (F a).1 x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    change (F a).1 x + (∑ b ∈ s, F b).1 x = _
    rw [ih]

def evalDiffOp {n : ℕ} (P : DiffOp n) : Module.End ℝ (SmoothFn n) where
  toFun φ := P.sum (fun α c => smoothFnMul c (smoothFnIterPartial α φ))
  map_add' φ ψ := by
    ext x
    simp only [Finsupp.sum]
    rw [coe_sum_smoothFn]
    change ∑ α ∈ P.support, (P α).1 x * iterPartial α (φ.1 + ψ.1) x =
      (∑ α ∈ P.support, smoothFnMul (P α) (smoothFnIterPartial α φ)).1 x +
      (∑ α ∈ P.support, smoothFnMul (P α) (smoothFnIterPartial α ψ)).1 x
    rw [coe_sum_smoothFn, coe_sum_smoothFn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [iterPartial_add_fn α (mem_smoothFn.mp φ.2) (mem_smoothFn.mp ψ.2)]
    change (P α).1 x * (iterPartial α φ.1 x + iterPartial α ψ.1 x) =
      (P α).1 x * iterPartial α φ.1 x + (P α).1 x * iterPartial α ψ.1 x
    ring
  map_smul' r φ := by
    ext x
    simp only [Finsupp.sum, RingHom.id_apply]
    rw [coe_sum_smoothFn]
    change ∑ α ∈ P.support, (P α).1 x * iterPartial α (r • φ.1) x =
      r * (∑ α ∈ P.support, smoothFnMul (P α) (smoothFnIterPartial α φ)).1 x
    rw [coe_sum_smoothFn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [iterPartial_smul_fn α r (mem_smoothFn.mp φ.2)]
    change (P α).1 x * (r * iterPartial α φ.1 x) = r * ((P α).1 x * iterPartial α φ.1 x)
    ring

lemma evalDiffOp_apply_val {n : ℕ} (P : DiffOp n) (φ : SmoothFn n) (x : Fin n → ℝ) :
    (evalDiffOp P φ).1 x = ∑ α ∈ P.support, (P α).1 x * iterPartial α φ.1 x := by
  change (P.sum (fun α c => smoothFnMul c (smoothFnIterPartial α φ))).1 x = _
  simp only [Finsupp.sum]
  rw [coe_sum_smoothFn]
  rfl

def evalDiffOpLinear {n : ℕ} : DiffOp n →ₗ[ℝ] Module.End ℝ (SmoothFn n) where
  toFun := evalDiffOp
  map_add' P Q := by
    ext φ x
    change (evalDiffOp (P + Q) φ).1 x = (evalDiffOp P φ).1 x + (evalDiffOp Q φ).1 x
    have h : (P + Q).sum (fun α c => smoothFnMul c (smoothFnIterPartial α φ)) =
        P.sum (fun α c => smoothFnMul c (smoothFnIterPartial α φ)) +
        Q.sum (fun α c => smoothFnMul c (smoothFnIterPartial α φ)) := by
      refine Finsupp.sum_add_index' (fun α => ?_) (fun α c₁ c₂ => ?_)
      · ext y; change (0 : ℝ) * iterPartial α φ.1 y = 0; ring
      · ext y; change (c₁.1 y + c₂.1 y) * iterPartial α φ.1 y =
          c₁.1 y * iterPartial α φ.1 y + c₂.1 y * iterPartial α φ.1 y; ring
    exact congr_fun (congr_arg Subtype.val h) x
  map_smul' r P := by
    ext φ x
    change (evalDiffOp (r • P) φ).1 x = r * (evalDiffOp P φ).1 x
    have h : (r • P).sum (fun α c => smoothFnMul c (smoothFnIterPartial α φ)) =
        r • P.sum (fun α c => smoothFnMul c (smoothFnIterPartial α φ)) := by
      rw [Finsupp.sum_smul_index' (fun α => by
        ext y; change (0 : ℝ) * iterPartial α φ.1 y = 0; ring)]
      simp only [Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      ext y
      change (r * (P α).1 y) * iterPartial α φ.1 y = r * ((P α).1 y * iterPartial α φ.1 y)
      ring
    exact congr_fun (congr_arg Subtype.val h) x

lemma evalDiffOp_add {n : ℕ} (P Q : DiffOp n) :
    evalDiffOp (P + Q) = evalDiffOp P + evalDiffOp Q :=
  evalDiffOpLinear.map_add P Q

lemma evalDiffOp_sub {n : ℕ} (P Q : DiffOp n) :
    evalDiffOp (P - Q) = evalDiffOp P - evalDiffOp Q :=
  evalDiffOpLinear.map_sub P Q

lemma evalDiffOp_smul {n : ℕ} (r : ℝ) (P : DiffOp n) :
    evalDiffOp (r • P) = r • evalDiffOp P :=
  evalDiffOpLinear.map_smul r P

lemma evalDiffOp_zero {n : ℕ} : evalDiffOp (0 : DiffOp n) = 0 :=
  evalDiffOpLinear.map_zero

lemma evalDiffOp_single_val {n : ℕ} (α : Fin n → ℕ) (c φ : SmoothFn n) (x : Fin n → ℝ) :
    (evalDiffOp (Finsupp.single α c) φ).1 x = c.1 x * iterPartial α φ.1 x := by
  change ((Finsupp.single α c).sum (fun β d => smoothFnMul d (smoothFnIterPartial β φ))).1 x = _
  rw [Finsupp.sum_single_index]
  · rfl
  · ext y; change (0 : ℝ) * iterPartial α φ.1 y = 0; ring

lemma evalDiffOp_sum_val {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → DiffOp n)
    (φ : SmoothFn n) (x : Fin n → ℝ) :
    (evalDiffOp (∑ a ∈ s, F a) φ).1 x = ∑ a ∈ s, (evalDiffOp (F a) φ).1 x := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty, evalDiffOp_zero]
    rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, evalDiffOp_add]
    change (evalDiffOp (F a) φ).1 x + (evalDiffOp (∑ b ∈ s, F b) φ).1 x = _
    rw [ih]

def diffOpOrder {n : ℕ} (P : DiffOp n) : ℕ :=
  P.support.sup multiDeg

def symbol {n : ℕ} (P : DiffOp n) (k : ℕ) (x ξ : Fin n → ℝ) : ℝ :=
  ∑ α ∈ P.support.filter (fun α => multiDeg α = k), (P α).1 x * monomEval α ξ

lemma symbol_eq_zero_of_lt {n : ℕ} (P : DiffOp n) {k : ℕ} (hk : diffOpOrder P < k)
    (x ξ : Fin n → ℝ) : symbol P k x ξ = 0 := by
  unfold symbol
  refine Finset.sum_eq_zero fun α hα => ?_
  rw [Finset.mem_filter] at hα
  have hle : multiDeg α ≤ diffOpOrder P := Finset.le_sup hα.1
  omega

lemma symbol_smooth_x {n : ℕ} (P : DiffOp n) (k : ℕ) (ξ : Fin n → ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => symbol P k x ξ) := by
  unfold symbol
  exact ContDiff.sum fun α _ => (mem_smoothFn.mp (P α).2).mul contDiff_const

lemma symbol_smooth_xi {n : ℕ} (P : DiffOp n) (k : ℕ) (x : Fin n → ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ => symbol P k x ξ) := by
  unfold symbol
  exact ContDiff.sum fun α _ => contDiff_const.mul (contDiff_monomEval α)

lemma iterPartial_expLin {n : ℕ} (α : Fin n → ℕ) (ξ : Fin n → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    iterPartial α (expLin ξ t) x = t ^ multiDeg α * monomEval α ξ * expLin ξ t x := by
  have hnodup : ∀ l : List (Fin n), l.Nodup → ∀ y : Fin n → ℝ,
      iterPartialAux l α (expLin ξ t) y =
        (∏ j ∈ l.toFinset, (t * ξ j) ^ α j) * expLin ξ t y := by
    intro l hl
    induction l with
    | nil => intro y; simp [iterPartialAux]
    | cons i tl ih =>
      rw [List.nodup_cons] at hl
      intro y
      simp only [iterPartialAux, List.toFinset_cons]
      have htl : iterPartialAux tl α (expLin ξ t) =
          fun z => (∏ j ∈ tl.toFinset, (t * ξ j) ^ α j) * expLin ξ t z :=
        funext (ih hl.2)
      rw [htl]
      have hit : ∀ m : ℕ, ∀ C : ℝ, ∀ z : Fin n → ℝ,
          (partialDeriv i)^[m] (fun w => C * expLin ξ t w) z =
            (t * ξ i) ^ m * C * expLin ξ t z := by
        intro m
        induction m with
        | zero => intro C z; simp
        | succ m ihm =>
          intro C z
          simp only [Function.iterate_succ_apply']
          have heq : (partialDeriv i)^[m] (fun w => C * expLin ξ t w) =
              fun w => ((t * ξ i) ^ m * C) * expLin ξ t w := funext (ihm C)
          rw [heq, partialDeriv_mul i contDiff_const (contDiff_expLin ξ t) z,
            partialDeriv_const, zero_mul, zero_add, partialDeriv_expLin]
          rw [pow_succ]; ring
      rw [hit (α i) _ y, Finset.prod_insert (by simpa using hl.1)]
  unfold iterPartial
  rw [hnodup (List.finRange n) (List.nodup_finRange n) x]
  have hfin : (List.finRange n).toFinset = Finset.univ := by
    ext j; simp
  rw [hfin]
  have hprod : ∏ j : Fin n, (t * ξ j) ^ α j = t ^ multiDeg α * monomEval α ξ := by
    unfold multiDeg monomEval
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod]

lemma evalDiffOp_expLin {n : ℕ} (P : DiffOp n) (d : ℕ) (hd : diffOpOrder P ≤ d)
    (ξ : Fin n → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    (evalDiffOp P ⟨expLin ξ t, mem_smoothFn.mpr (contDiff_expLin ξ t)⟩).1 x =
      (∑ k ∈ Finset.range (d + 1), t ^ k * symbol P k x ξ) * expLin ξ t x := by
  rw [evalDiffOp_apply_val]
  simp_rw [iterPartial_expLin]
  have hpull : ∑ α ∈ P.support, (P α).1 x * (t ^ multiDeg α * monomEval α ξ * expLin ξ t x) =
      (∑ α ∈ P.support, t ^ multiDeg α * ((P α).1 x * monomEval α ξ)) * expLin ξ t x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  rw [hpull]
  congr 1
  have hmaps : ∀ α ∈ P.support, multiDeg α ∈ Finset.range (d + 1) := by
    intro α hα
    rw [Finset.mem_range]
    have hle : multiDeg α ≤ diffOpOrder P := Finset.le_sup hα
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold symbol
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [Finset.mem_filter] at hα
  rw [hα.2]

lemma polynomial_sum_range_eq_zero {d : ℕ} {c : ℕ → ℝ}
    (h : ∀ t : ℝ, ∑ k ∈ Finset.range (d + 1), t ^ k * c k = 0) :
    ∀ k ≤ d, c k = 0 := by
  let p : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * Polynomial.X ^ k
  have hp : ∀ t : ℝ, p.eval t = 0 := by
    intro t
    have hev : p.eval t =
        ∑ k ∈ Finset.range (d + 1), (Polynomial.C (c k) * Polynomial.X ^ k).eval t :=
      map_sum (Polynomial.evalRingHom t) _ _
    rw [hev]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hcomm : ∑ k ∈ Finset.range (d + 1), c k * t ^ k =
        ∑ k ∈ Finset.range (d + 1), t ^ k * c k :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hcomm, h t]
  have hp0 : p = 0 := Polynomial.funext fun t => by simp [hp t]
  intro k hk
  have hcoeff : p.coeff k = 0 := by rw [hp0, Polynomial.coeff_zero]
  have hsum : p.coeff k =
      ∑ b ∈ Finset.range (d + 1), (Polynomial.C (c b) * Polynomial.X ^ b).coeff k :=
    map_sum (Polynomial.lcoeff ℝ k) _ _
  rw [hsum] at hcoeff
  simp_rw [Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simpa using hcoeff
  · intro b _ hbk; simp [Ne.symm hbk]
  · intro hk'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk'

lemma polynomial_sum_range_congr {d : ℕ} {c₁ c₂ : ℕ → ℝ}
    (h : ∀ t : ℝ, ∑ k ∈ Finset.range (d + 1), t ^ k * c₁ k =
      ∑ k ∈ Finset.range (d + 1), t ^ k * c₂ k) :
    ∀ k ≤ d, c₁ k = c₂ k := by
  have h0 : ∀ t : ℝ, ∑ k ∈ Finset.range (d + 1), t ^ k * (c₁ k - c₂ k) = 0 := by
    intro t
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    exact h t
  intro k hk
  exact sub_eq_zero.mp (polynomial_sum_range_eq_zero h0 k hk)

lemma mvPolynomial_sum_eq_zero {n : ℕ} (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℝ)
    (h : ∀ ξ : Fin n → ℝ, ∑ α ∈ s, c α * monomEval α ξ = 0) :
    ∀ α ∈ s, c α = 0 := by
  let p : MvPolynomial (Fin n) ℝ :=
    ∑ α ∈ s, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (c α)
  have hp : ∀ ξ : Fin n → ℝ, MvPolynomial.eval ξ p = 0 := by
    intro ξ
    simp only [p, map_sum, MvPolynomial.eval_monomial]
    have hterm : ∀ α ∈ s,
        c α * (Finsupp.equivFunOnFinite.symm α).prod (fun i k => ξ i ^ k) =
          c α * monomEval α ξ := by
      intro α _
      congr 1
      unfold monomEval
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
      · rfl
      · intro i _; simp
    rw [Finset.sum_congr rfl hterm]
    exact h ξ
  have hp0 : p = 0 := MvPolynomial.funext fun ξ => by simp [hp ξ]
  intro α hα
  have hcoeff : p.coeff (Finsupp.equivFunOnFinite.symm α) = 0 := by
    rw [hp0]; simp
  simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single α] at hcoeff
  · simpa using hcoeff
  · intro β _ hβα
    have hne : Finsupp.equivFunOnFinite.symm α ≠ Finsupp.equivFunOnFinite.symm β :=
      fun heq => hβα (Finsupp.equivFunOnFinite.symm.injective heq).symm
    exact ite_eq_right (fun h => absurd h hne)
  · intro hα'; exact absurd hα hα'

lemma evalDiffOp_injective {n : ℕ} : Function.Injective (@evalDiffOp n) := by
  intro P Q hPQ
  have hsub : evalDiffOp (P - Q) = 0 := by
    rw [evalDiffOp_sub, hPQ, sub_self]
  suffices hzero : P - Q = 0 from sub_eq_zero.mp hzero
  set R := P - Q
  have hsym : ∀ x ξ k, k ≤ diffOpOrder R → symbol R k x ξ = 0 := by
    intro x ξ
    refine polynomial_sum_range_eq_zero fun t => ?_
    have hev := evalDiffOp_expLin R (diffOpOrder R) le_rfl ξ t x
    have h0 : (evalDiffOp R ⟨expLin ξ t, mem_smoothFn.mpr (contDiff_expLin ξ t)⟩).1 x = 0 := by
      rw [hsub]; rfl
    rw [h0] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_right (Real.exp_ne_zero _)
  ext α x
  by_cases hα : α ∈ R.support
  · have hk : multiDeg α ≤ diffOpOrder R := Finset.le_sup hα
    have hzero_k : ∀ ξ : Fin n → ℝ,
        ∑ β ∈ R.support.filter (fun β => multiDeg β = multiDeg α),
          (R β).1 x * monomEval β ξ = 0 :=
      fun ξ => hsym x ξ (multiDeg α) hk
    have hmem : α ∈ R.support.filter (fun β => multiDeg β = multiDeg α) :=
      Finset.mem_filter.mpr ⟨hα, rfl⟩
    exact mvPolynomial_sum_eq_zero _ (fun β => (R β).1 x) hzero_k α hmem
  · rw [Finsupp.notMem_support_iff.mp hα]; rfl

def smulDiffOp {n : ℕ} (a : SmoothFn n) (P : DiffOp n) : DiffOp n :=
  P.sum (fun α c => Finsupp.single α (smoothFnMul a c))

lemma evalDiffOp_smulDiffOp {n : ℕ} (a : SmoothFn n) (P : DiffOp n) (φ : SmoothFn n) :
    evalDiffOp (smulDiffOp a P) φ = smoothFnMul a (evalDiffOp P φ) := by
  ext x
  unfold smulDiffOp
  simp only [Finsupp.sum]
  rw [evalDiffOp_sum_val]
  simp_rw [evalDiffOp_single_val]
  change ∑ α ∈ P.support, (a.1 x * (P α).1 x) * iterPartial α φ.1 x =
    a.1 x * (evalDiffOp P φ).1 x
  rw [evalDiffOp_apply_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

def partialDerivDiffOp {n : ℕ} (i : Fin n) (Q : DiffOp n) : DiffOp n :=
  Q.sum (fun β c =>
    Finsupp.single β (smoothFnPartial i c) + Finsupp.single (β + unitIdx i) c)

lemma evalDiffOp_partialDerivDiffOp {n : ℕ} (i : Fin n) (Q : DiffOp n) (φ : SmoothFn n) :
    evalDiffOp (partialDerivDiffOp i Q) φ = smoothFnPartial i (evalDiffOp Q φ) := by
  ext x
  unfold partialDerivDiffOp
  simp only [Finsupp.sum]
  rw [evalDiffOp_sum_val]
  change ∑ β ∈ Q.support,
      (evalDiffOp (Finsupp.single β (smoothFnPartial i (Q β)) +
        Finsupp.single (β + unitIdx i) (Q β)) φ).1 x =
    partialDeriv i (fun y => (evalDiffOp Q φ).1 y) x
  have heq : (fun y => (evalDiffOp Q φ).1 y) =
      fun y => ∑ β ∈ Q.support, (Q β).1 y * iterPartial β φ.1 y :=
    funext (evalDiffOp_apply_val Q φ)
  rw [heq, partialDeriv_sum Q.support i (fun β y => (Q β).1 y * iterPartial β φ.1 y)
    (fun β _ => (mem_smoothFn.mp (Q β).2).mul (contDiff_iterPartial β (mem_smoothFn.mp φ.2))) x]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [evalDiffOp_add]
  change (evalDiffOp (Finsupp.single β (smoothFnPartial i (Q β))) φ).1 x +
      (evalDiffOp (Finsupp.single (β + unitIdx i) (Q β)) φ).1 x = _
  rw [evalDiffOp_single_val, evalDiffOp_single_val,
    partialDeriv_mul i (mem_smoothFn.mp (Q β).2) (contDiff_iterPartial β (mem_smoothFn.mp φ.2)) x,
    iterPartial_add_unitIdx i β (mem_smoothFn.mp φ.2)]
  rfl

def iterPartialDiffOpAux {n : ℕ} : List (Fin n) → (Fin n → ℕ) → DiffOp n → DiffOp n
  | [], _, Q => Q
  | i :: tl, α, Q => (partialDerivDiffOp i)^[α i] (iterPartialDiffOpAux tl α Q)

def iterPartialDiffOp {n : ℕ} (α : Fin n → ℕ) (Q : DiffOp n) : DiffOp n :=
  iterPartialDiffOpAux (List.finRange n) α Q

lemma evalDiffOp_iterPartialDiffOp {n : ℕ} (α : Fin n → ℕ) (Q : DiffOp n) (φ : SmoothFn n) :
    evalDiffOp (iterPartialDiffOp α Q) φ = smoothFnIterPartial α (evalDiffOp Q φ) := by
  have aux : ∀ l : List (Fin n),
      (evalDiffOp (iterPartialDiffOpAux l α Q) φ).1 = iterPartialAux l α (evalDiffOp Q φ).1 := by
    intro l
    induction l with
    | nil => rfl
    | cons i tl ih =>
      simp only [iterPartialDiffOpAux, iterPartialAux]
      have hit : ∀ m : ℕ, ∀ R : DiffOp n,
          (evalDiffOp ((partialDerivDiffOp i)^[m] R) φ).1 =
            (partialDeriv i)^[m] (evalDiffOp R φ).1 := by
        intro m
        induction m with
        | zero => intro R; rfl
        | succ m ihm =>
          intro R
          simp only [Function.iterate_succ_apply']
          rw [evalDiffOp_partialDerivDiffOp]
          change partialDeriv i (evalDiffOp ((partialDerivDiffOp i)^[m] R) φ).1 = _
          rw [ihm R]
      rw [hit (α i) _, ih]
  exact Subtype.ext (aux (List.finRange n))

def mulDiffOp {n : ℕ} (P Q : DiffOp n) : DiffOp n :=
  P.sum (fun α c => smulDiffOp c (iterPartialDiffOp α Q))

lemma evalDiffOp_mulDiffOp {n : ℕ} (P Q : DiffOp n) :
    evalDiffOp (mulDiffOp P Q) = evalDiffOp P * evalDiffOp Q := by
  ext φ x
  unfold mulDiffOp
  simp only [Finsupp.sum]
  rw [evalDiffOp_sum_val]
  change ∑ α ∈ P.support, (evalDiffOp (smulDiffOp (P α) (iterPartialDiffOp α Q)) φ).1 x =
    (evalDiffOp P (evalDiffOp Q φ)).1 x
  rw [evalDiffOp_apply_val]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [evalDiffOp_smulDiffOp, evalDiffOp_iterPartialDiffOp]
  rfl

def bracketDiffOp {n : ℕ} (P Q : DiffOp n) : DiffOp n :=
  mulDiffOp P Q - mulDiffOp Q P

lemma evalDiffOp_bracketDiffOp {n : ℕ} (P Q : DiffOp n) :
    evalDiffOp (bracketDiffOp P Q) = ⁅evalDiffOp P, evalDiffOp Q⁆ := by
  unfold bracketDiffOp
  rw [evalDiffOp_sub, evalDiffOp_mulDiffOp, evalDiffOp_mulDiffOp]
  rfl

lemma finsupp_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → DiffOp n) (α : Fin n → ℕ) :
    (∑ a ∈ s, F a) α = ∑ a ∈ s, F a α := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

lemma diffOpOrder_smulDiffOp_le {n : ℕ} (a : SmoothFn n) (P : DiffOp n) :
    diffOpOrder (smulDiffOp a P) ≤ diffOpOrder P := by
  unfold diffOpOrder smulDiffOp
  rw [Finset.sup_le_iff]
  intro α hα
  have hmem : α ∈ P.support := by
    by_contra hnot
    have h0 : (P.sum (fun β c => Finsupp.single β (smoothFnMul a c))) α = 0 := by
      simp only [Finsupp.sum]
      rw [finsupp_sum_apply]
      refine Finset.sum_eq_zero fun β hβ => ?_
      have hne : β ≠ α := fun h => hnot (h ▸ hβ)
      exact Finsupp.single_eq_of_ne hne.symm
    exact Finsupp.mem_support_iff.mp hα h0
  exact Finset.le_sup hmem

lemma diffOpOrder_partialDerivDiffOp_le {n : ℕ} (i : Fin n) (Q : DiffOp n) :
    diffOpOrder (partialDerivDiffOp i Q) ≤ diffOpOrder Q + 1 := by
  unfold diffOpOrder partialDerivDiffOp
  rw [Finset.sup_le_iff]
  intro α hα
  have hne := Finsupp.mem_support_iff.mp hα
  simp only [Finsupp.sum] at hne
  rw [finsupp_sum_apply] at hne
  have hex : ∃ β ∈ Q.support, β = α ∨ β + unitIdx i = α := by
    by_contra hall
    push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun β hβ => ?_
    rcases hall β hβ with ⟨h1, h2⟩
    rw [add_apply, Finsupp.single_eq_of_ne (Ne.symm h1), Finsupp.single_eq_of_ne (Ne.symm h2),
      add_zero]
  rcases hex with ⟨β, hβ, hcase⟩
  have hle : multiDeg β ≤ Q.support.sup multiDeg := Finset.le_sup hβ
  rcases hcase with rfl | rfl
  · omega
  · rw [multiDeg_add_unitIdx]; omega

lemma diffOpOrder_iterPartialDiffOp_le {n : ℕ} (α : Fin n → ℕ) (Q : DiffOp n) :
    diffOpOrder (iterPartialDiffOp α Q) ≤ multiDeg α + diffOpOrder Q := by
  have aux : ∀ l : List (Fin n), l.Nodup →
      diffOpOrder (iterPartialDiffOpAux l α Q) ≤
        (∑ i ∈ l.toFinset, α i) + diffOpOrder Q := by
    intro l hl
    induction l with
    | nil => simp [iterPartialDiffOpAux]
    | cons i tl ih =>
      rw [List.nodup_cons] at hl
      simp only [iterPartialDiffOpAux, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using hl.1)]
      have hit : ∀ m : ℕ, ∀ R : DiffOp n,
          diffOpOrder ((partialDerivDiffOp i)^[m] R) ≤ m + diffOpOrder R := by
        intro m
        induction m with
        | zero => intro R; simp
        | succ m ihm =>
          intro R
          simp only [Function.iterate_succ_apply']
          have h1 := diffOpOrder_partialDerivDiffOp_le i ((partialDerivDiffOp i)^[m] R)
          have h2 := ihm R
          omega
      have h1 := hit (α i) (iterPartialDiffOpAux tl α Q)
      have h2 := ih hl.2
      omega
  have h := aux (List.finRange n) (List.nodup_finRange n)
  have hfin : (List.finRange n).toFinset = Finset.univ := by ext j; simp
  simpa [iterPartialDiffOp, multiDeg, hfin] using h

lemma diffOpOrder_mulDiffOp_le {n : ℕ} (P Q : DiffOp n) :
    diffOpOrder (mulDiffOp P Q) ≤ diffOpOrder P + diffOpOrder Q := by
  change (mulDiffOp P Q).support.sup multiDeg ≤ diffOpOrder P + diffOpOrder Q
  rw [Finset.sup_le_iff]
  intro γ hγ
  have hne := Finsupp.mem_support_iff.mp hγ
  unfold mulDiffOp at hne
  simp only [Finsupp.sum] at hne
  rw [finsupp_sum_apply] at hne
  have hex : ∃ α ∈ P.support, smulDiffOp (P α) (iterPartialDiffOp α Q) γ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero hall)
  rcases hex with ⟨α, hα, hγ_ne⟩
  have h1 : multiDeg γ ≤ diffOpOrder (smulDiffOp (P α) (iterPartialDiffOp α Q)) :=
    Finset.le_sup (Finsupp.mem_support_iff.mpr hγ_ne)
  have h2 := diffOpOrder_smulDiffOp_le (P α) (iterPartialDiffOp α Q)
  have h3 := diffOpOrder_iterPartialDiffOp_le α Q
  have h4 : multiDeg α ≤ diffOpOrder P := Finset.le_sup hα
  omega

def poisson {n : ℕ} (F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (x ξ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n,
    (partialDeriv i (fun η => F x η) ξ * partialDeriv i (fun y => G y ξ) x -
     partialDeriv i (fun y => F y ξ) x * partialDeriv i (fun η => G x η) ξ)

lemma sum_shift_range (a b d : ℕ) (f : ℕ → ℝ) (h : a + b ≤ d) :
    ∑ m ∈ Finset.range (d + 1), (if a ≤ m ∧ m - a ≤ b then f m else 0) =
    ∑ k ∈ Finset.range (b + 1), f (a + k) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun m _ => m - a) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    exact Finset.mem_range.mpr (by omega)
  · intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_filter] at hm₁ hm₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨a + k, ?_, Nat.add_sub_cancel_left a k⟩
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  · intro m hm
    rw [Finset.mem_filter] at hm
    rw [Nat.add_sub_cancel' hm.2.1]

lemma symbol_mulDiffOp_top_and_sub {n : ℕ} (P Q : DiffOp n) (d₁ d₂ : ℕ)
    (hP : diffOpOrder P ≤ d₁) (hQ : diffOpOrder Q ≤ d₂) (x ξ : Fin n → ℝ) :
    symbol (mulDiffOp P Q) (d₁ + d₂) x ξ = symbol P d₁ x ξ * symbol Q d₂ x ξ ∧
    (1 ≤ d₁ + d₂ →
      symbol (mulDiffOp P Q) (d₁ + d₂ - 1) x ξ =
        (if d₁ ≥ 1 then symbol P (d₁ - 1) x ξ * symbol Q d₂ x ξ else 0) +
        (if d₂ ≥ 1 then symbol P d₁ x ξ * symbol Q (d₂ - 1) x ξ else 0) +
        ∑ i : Fin n,
          partialDeriv i (fun η => symbol P d₁ x η) ξ *
          partialDeriv i (fun y => symbol Q d₂ y ξ) x) := by
  have hmul_ord : diffOpOrder (mulDiffOp P Q) ≤ d₁ + d₂ :=
    le_trans (diffOpOrder_mulDiffOp_le P Q) (Nat.add_le_add hP hQ)
  have hchoose : ∀ α : Fin n → ℕ, ∀ j : ℕ,
      ∃ c : ℕ → (Fin n → ℝ) → ℝ,
        (∀ k > multiDeg α, ∀ y, c k y = 0) ∧
        (∀ y, c (multiDeg α) y = monomEval α ξ * symbol Q j y ξ) ∧
        (multiDeg α ≥ 1 → ∀ y, c (multiDeg α - 1) y =
          ∑ i : Fin n, monomDeriv i α ξ * partialDeriv i (fun z => symbol Q j z ξ) y) ∧
        (∀ t y, iterPartial α (fun z => symbol Q j z ξ * expLin ξ t z) y =
          (∑ k ∈ Finset.range (multiDeg α + 1), t ^ k * c k y) * expLin ξ t y) := by
    intro α j
    rcases conj_iterPartial_poly α ξ (symbol_smooth_x Q j ξ) with ⟨c, _, h0, ht, hs, heq⟩
    exact ⟨c, h0, ht, hs, heq⟩
  choose c hc0 hct hcs hceq using hchoose
  let coeffRHS : ℕ → ℝ := fun m =>
    ∑ α ∈ P.support, ∑ j ∈ Finset.range (d₂ + 1),
      if j ≤ m ∧ m - j ≤ multiDeg α then (P α).1 x * c α j (m - j) x else 0
  have hpoly : ∀ t : ℝ,
      ∑ m ∈ Finset.range (d₁ + d₂ + 1), t ^ m * symbol (mulDiffOp P Q) m x ξ =
      ∑ m ∈ Finset.range (d₁ + d₂ + 1), t ^ m * coeffRHS m := by
    intro t
    have hexp_pos : expLin ξ t x ≠ 0 := Real.exp_ne_zero _
    apply mul_right_cancel₀ hexp_pos
    rw [← evalDiffOp_expLin (mulDiffOp P Q) (d₁ + d₂) hmul_ord ξ t x]
    rw [evalDiffOp_mulDiffOp]
    change (evalDiffOp P (evalDiffOp Q ⟨expLin ξ t, mem_smoothFn.mpr (contDiff_expLin ξ t)⟩)).1 x = _
    rw [evalDiffOp_apply_val]
    have hQexp : (evalDiffOp Q ⟨expLin ξ t, mem_smoothFn.mpr (contDiff_expLin ξ t)⟩).1 =
        fun y => ∑ j ∈ Finset.range (d₂ + 1), t ^ j * (symbol Q j y ξ * expLin ξ t y) := by
      ext y
      rw [evalDiffOp_expLin Q d₂ hQ ξ t y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hQexp]
    have hiter_sum : ∀ α ∈ P.support,
        iterPartial α (fun y => ∑ j ∈ Finset.range (d₂ + 1), t ^ j * (symbol Q j y ξ * expLin ξ t y)) x =
        ∑ j ∈ Finset.range (d₂ + 1), t ^ j *
          iterPartial α (fun y => symbol Q j y ξ * expLin ξ t y) x := by
      intro α _
      have aux : ∀ s : Finset ℕ,
          iterPartial α (fun y => ∑ j ∈ s, t ^ j * (symbol Q j y ξ * expLin ξ t y)) x =
          ∑ j ∈ s, t ^ j * iterPartial α (fun y => symbol Q j y ξ * expLin ξ t y) x := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          simp only [Finset.sum_empty]
          have h0 : (fun _ : Fin n → ℝ => (0 : ℝ)) = (0 : ℝ) • (fun _ : Fin n → ℝ => (1 : ℝ)) := by
            ext _; simp
          rw [h0, iterPartial_smul_fn α 0 contDiff_const]
          simp
        | cons j s hj ih =>
          simp_rw [Finset.sum_cons]
          have hf1 : ContDiff ℝ (∞ : WithTop ℕ∞)
              (fun y => t ^ j * (symbol Q j y ξ * expLin ξ t y)) :=
            contDiff_const.mul ((symbol_smooth_x Q j ξ).mul (contDiff_expLin ξ t))
          have hf2 : ContDiff ℝ (∞ : WithTop ℕ∞)
              (fun y => ∑ k ∈ s, t ^ k * (symbol Q k y ξ * expLin ξ t y)) :=
            ContDiff.sum fun k _ =>
              contDiff_const.mul ((symbol_smooth_x Q k ξ).mul (contDiff_expLin ξ t))
          have hsplit : (fun y => t ^ j * (symbol Q j y ξ * expLin ξ t y) +
              ∑ k ∈ s, t ^ k * (symbol Q k y ξ * expLin ξ t y)) =
              (fun y => t ^ j * (symbol Q j y ξ * expLin ξ t y)) +
              (fun y => ∑ k ∈ s, t ^ k * (symbol Q k y ξ * expLin ξ t y)) := rfl
          rw [hsplit, iterPartial_add_fn α hf1 hf2]
          change iterPartial α (fun y => t ^ j * (symbol Q j y ξ * expLin ξ t y)) x +
            iterPartial α (fun y => ∑ k ∈ s, t ^ k * (symbol Q k y ξ * expLin ξ t y)) x = _
          rw [ih]
          congr 1
          have hsm : (fun y => t ^ j * (symbol Q j y ξ * expLin ξ t y)) =
              (t ^ j) • (fun y => symbol Q j y ξ * expLin ξ t y) := rfl
          rw [hsm, iterPartial_smul_fn α (t ^ j) ((symbol_smooth_x Q j ξ).mul (contDiff_expLin ξ t))]
          rfl
      exact aux (Finset.range (d₂ + 1))
    have hstep1 :
        ∑ α ∈ P.support, (P α).1 x *
          iterPartial α (fun y => ∑ j ∈ Finset.range (d₂ + 1), t ^ j * (symbol Q j y ξ * expLin ξ t y)) x =
        (∑ α ∈ P.support, ∑ j ∈ Finset.range (d₂ + 1), ∑ k ∈ Finset.range (multiDeg α + 1),
          t ^ (j + k) * ((P α).1 x * c α j k x)) * expLin ξ t x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [hiter_sum α hα, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hceq α j t x, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add]; ring
    rw [hstep1]
    congr 1
    simp only [coeffRHS]
    have hswap :
        ∑ m ∈ Finset.range (d₁ + d₂ + 1), t ^ m *
          ∑ α ∈ P.support, ∑ j ∈ Finset.range (d₂ + 1),
            (if j ≤ m ∧ m - j ≤ multiDeg α then (P α).1 x * c α j (m - j) x else 0) =
        ∑ α ∈ P.support, ∑ j ∈ Finset.range (d₂ + 1),
          ∑ m ∈ Finset.range (d₁ + d₂ + 1),
            (if j ≤ m ∧ m - j ≤ multiDeg α then t ^ m * ((P α).1 x * c α j (m - j) x) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    rw [hswap]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hα_le : multiDeg α ≤ d₁ := le_trans (Finset.le_sup hα) hP
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    symm
    rw [sum_shift_range j (multiDeg α) (d₁ + d₂)
      (fun m => t ^ m * ((P α).1 x * c α j (m - j) x)) (by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_cancel_left]
  have hmatch := polynomial_sum_range_congr hpoly
  constructor
  · rw [hmatch (d₁ + d₂) le_rfl]
    simp only [coeffRHS]
    unfold symbol
    rw [Finset.sum_mul]
    rw [← Finset.sum_filter_add_sum_filter_not P.support (fun α => multiDeg α = d₁)]
    have hrest0 : ∑ α ∈ P.support.filter (fun α => ¬multiDeg α = d₁),
        ∑ j ∈ Finset.range (d₂ + 1),
          (if j ≤ d₁ + d₂ ∧ d₁ + d₂ - j ≤ multiDeg α then
            (P α).1 x * c α j (d₁ + d₂ - j) x else 0) = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      rw [Finset.mem_filter] at hα
      have hlt : multiDeg α < d₁ := lt_of_le_of_ne (le_trans (Finset.le_sup hα.1) hP) hα.2
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hnot : ¬(j ≤ d₁ + d₂ ∧ d₁ + d₂ - j ≤ multiDeg α) := by omega
      exact ite_eq_right hnot
    rw [hrest0, add_zero]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Finset.mem_filter] at hα
    rw [Finset.sum_eq_single d₂]
    · have hcond : d₂ ≤ d₁ + d₂ ∧ d₁ + d₂ - d₂ ≤ multiDeg α := by omega
      rw [ite_eq_left hcond, Nat.add_sub_cancel, ← hα.2, hct α d₂ x]
      unfold symbol
      ring
    · intro j hj hne
      rw [Finset.mem_range] at hj
      have hnot : ¬(j ≤ d₁ + d₂ ∧ d₁ + d₂ - j ≤ multiDeg α) := by omega
      exact ite_eq_right hnot
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d₂)) hnot
  · intro h12
    rw [hmatch (d₁ + d₂ - 1) (by omega)]
    simp only [coeffRHS]
    have hsplit_inner : ∀ α ∈ P.support,
        (∑ j ∈ Finset.range (d₂ + 1),
          if j ≤ d₁ + d₂ - 1 ∧ d₁ + d₂ - 1 - j ≤ multiDeg α then
            (P α).1 x * c α j (d₁ + d₂ - 1 - j) x else 0) =
        (if multiDeg α = d₁ - 1 ∧ d₁ ≥ 1 then (P α).1 x * monomEval α ξ * symbol Q d₂ x ξ else 0) +
        (if multiDeg α = d₁ ∧ d₂ ≥ 1 then (P α).1 x * monomEval α ξ * symbol Q (d₂ - 1) x ξ else 0) +
        (if multiDeg α = d₁ ∧ d₁ ≥ 1 then
          (P α).1 x * ∑ i : Fin n, monomDeriv i α ξ * partialDeriv i (fun z => symbol Q d₂ z ξ) x else 0) := by
      intro α hα
      have hα_le : multiDeg α ≤ d₁ := le_trans (Finset.le_sup hα) hP
      by_cases hαd1 : multiDeg α = d₁
      · have hne1 : ¬(multiDeg α = d₁ - 1 ∧ d₁ ≥ 1) := by omega
        rw [ite_eq_right hne1, zero_add]
        have honly : ∑ j ∈ Finset.range (d₂ + 1),
            (if j ≤ d₁ + d₂ - 1 ∧ d₁ + d₂ - 1 - j ≤ d₁ then
              (P α).1 x * c α j (d₁ + d₂ - 1 - j) x else 0) =
            (if d₂ ≥ 1 then (P α).1 x * c α (d₂ - 1) d₁ x else 0) +
            (if d₁ ≥ 1 then (P α).1 x * c α d₂ (d₁ - 1) x else 0) := by
          cases hd₂ : d₂ with
          | zero =>
            rw [Finset.range_one, Finset.sum_singleton]
            rw [ite_eq_right (by omega : ¬(0 ≥ 1)), zero_add]
            have hcond : (0 ≤ d₁ + 0 - 1 ∧ d₁ + 0 - 1 - 0 ≤ d₁) ↔ d₁ ≥ 1 := by omega
            by_cases hd1 : d₁ ≥ 1
            · rw [ite_eq_left (hcond.mpr hd1), ite_eq_left hd1]
              have hsub : d₁ + 0 - 1 - 0 = d₁ - 1 := by omega
              rw [hsub]
            · rw [ite_eq_right (fun h => hd1 (hcond.mp h)), ite_eq_right hd1]
          | succ d₂' =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            have hlow : ∑ j ∈ Finset.range d₂',
                (if j ≤ d₁ + (d₂' + 1) - 1 ∧ d₁ + (d₂' + 1) - 1 - j ≤ d₁ then
                  (P α).1 x * c α j (d₁ + (d₂' + 1) - 1 - j) x else 0) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              rw [Finset.mem_range] at hj
              have hnot : ¬(j ≤ d₁ + (d₂' + 1) - 1 ∧ d₁ + (d₂' + 1) - 1 - j ≤ d₁) := by omega
              exact ite_eq_right hnot
            rw [hlow, zero_add]
            congr 1
            · have hc1 : d₂' ≤ d₁ + (d₂' + 1) - 1 ∧ d₁ + (d₂' + 1) - 1 - d₂' ≤ d₁ := by omega
              rw [ite_eq_left hc1, ite_eq_left (by omega : d₂' + 1 ≥ 1)]
              have hsub1 : d₁ + (d₂' + 1) - 1 - d₂' = d₁ := by omega
              rw [hsub1, Nat.add_sub_cancel]
            · by_cases hd1 : d₁ ≥ 1
              · have hc2 : d₂' + 1 ≤ d₁ + (d₂' + 1) - 1 ∧ d₁ + (d₂' + 1) - 1 - (d₂' + 1) ≤ d₁ := by omega
                rw [ite_eq_left hc2, ite_eq_left hd1]
                have hsub2 : d₁ + (d₂' + 1) - 1 - (d₂' + 1) = d₁ - 1 := by omega
                rw [hsub2]
              · have hc2 : ¬(d₂' + 1 ≤ d₁ + (d₂' + 1) - 1 ∧ d₁ + (d₂' + 1) - 1 - (d₂' + 1) ≤ d₁) := by omega
                rw [ite_eq_right hc2, ite_eq_right hd1]
        rw [hαd1, honly]
        congr 1
        · by_cases hd2 : d₂ ≥ 1
          · rw [ite_eq_left hd2, ite_eq_left ⟨rfl, hd2⟩, ← hαd1, hct α (d₂ - 1) x]; ring
          · rw [ite_eq_right hd2, ite_eq_right (fun h => hd2 h.2)]
        · by_cases hd1 : d₁ ≥ 1
          · rw [ite_eq_left hd1, ite_eq_left ⟨rfl, hd1⟩, ← hαd1, hcs α d₂ (by omega) x]
          · rw [ite_eq_right hd1, ite_eq_right (fun h => hd1 h.2)]
      · by_cases hαd1m : multiDeg α = d₁ - 1 ∧ d₁ ≥ 1
        · have hne2 : ¬(multiDeg α = d₁ ∧ d₂ ≥ 1) := fun h => hαd1 h.1
          have hne3 : ¬(multiDeg α = d₁ ∧ d₁ ≥ 1) := fun h => hαd1 h.1
          rw [ite_eq_left hαd1m, ite_eq_right hne2, ite_eq_right hne3, add_zero, add_zero]
          rw [Finset.sum_eq_single d₂]
          · have hc : d₂ ≤ d₁ + d₂ - 1 ∧ d₁ + d₂ - 1 - d₂ ≤ multiDeg α := by omega
            rw [ite_eq_left hc]
            have hsub : d₁ + d₂ - 1 - d₂ = multiDeg α := by omega
            rw [hsub, hct α d₂ x]; ring
          · intro j hj hne
            rw [Finset.mem_range] at hj
            have hnot : ¬(j ≤ d₁ + d₂ - 1 ∧ d₁ + d₂ - 1 - j ≤ multiDeg α) := by omega
            exact ite_eq_right hnot
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d₂)) hnot
        · have hne2 : ¬(multiDeg α = d₁ ∧ d₂ ≥ 1) := fun h => hαd1 h.1
          have hne3 : ¬(multiDeg α = d₁ ∧ d₁ ≥ 1) := fun h => hαd1 h.1
          rw [ite_eq_right hαd1m, ite_eq_right hne2, ite_eq_right hne3, add_zero, add_zero]
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hnot : ¬(j ≤ d₁ + d₂ - 1 ∧ d₁ + d₂ - 1 - j ≤ multiDeg α) := by omega
          exact ite_eq_right hnot
    rw [Finset.sum_congr rfl hsplit_inner]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · congr 1
      · by_cases hd1 : d₁ ≥ 1
        · simp only [hd1, and_true, ↓reduceIte]
          rw [← Finset.sum_filter, ← Finset.sum_mul]
          rfl
        · simp [hd1]
      · by_cases hd2 : d₂ ≥ 1
        · simp only [hd2, and_true, ↓reduceIte]
          rw [← Finset.sum_filter, ← Finset.sum_mul]
          rfl
        · simp [hd2]
    · have hdP : ∀ i : Fin n,
          partialDeriv i (fun η => symbol P d₁ x η) ξ =
          ∑ α ∈ P.support.filter (fun α => multiDeg α = d₁), (P α).1 x * monomDeriv i α ξ := by
        intro i
        unfold symbol
        rw [partialDeriv_sum _ i (fun α η => (P α).1 x * monomEval α η)
          (fun α _ => contDiff_const.mul (contDiff_monomEval α)) ξ]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [partialDeriv_mul i contDiff_const (contDiff_monomEval α) ξ,
          partialDeriv_const, zero_mul, zero_add, partialDeriv_monomEval]
      simp_rw [hdP, Finset.sum_mul]
      rw [Finset.sum_comm]
      by_cases hd1 : d₁ ≥ 1
      · simp only [hd1, and_true, Finset.sum_filter]
        refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        · rfl
      · have hd10 : d₁ = 0 := by omega
        simp only [hd1, and_false, ↓reduceIte, Finset.sum_const_zero]
        symm
        refine Finset.sum_eq_zero fun α hα => ?_
        rw [Finset.mem_filter] at hα
        have hαdeg0 : multiDeg α = 0 := hα.2.trans hd10
        have hα0 : α = 0 := by
          ext j
          have hle : α j ≤ multiDeg α :=
            Finset.single_le_sum (fun k _ => Nat.zero_le (α k)) (Finset.mem_univ j)
          have h0 : α j ≤ 0 := hαdeg0 ▸ hle
          exact Nat.eq_zero_of_le_zero h0
        subst hα0
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [monomDeriv]

lemma symbol_sub {n : ℕ} (P Q : DiffOp n) (k : ℕ) (x ξ : Fin n → ℝ) :
    symbol (P - Q) k x ξ = symbol P k x ξ - symbol Q k x ξ := by
  set d := max (diffOpOrder (P - Q)) (max (diffOpOrder P) (diffOpOrder Q))
  have h1 : ∀ t : ℝ,
      ∑ j ∈ Finset.range (d + 1), t ^ j * symbol (P - Q) j x ξ =
      ∑ j ∈ Finset.range (d + 1), t ^ j * (symbol P j x ξ - symbol Q j x ξ) := by
    intro t
    have hexp_pos : expLin ξ t x ≠ 0 := Real.exp_ne_zero _
    apply mul_right_cancel₀ hexp_pos
    rw [← evalDiffOp_expLin (P - Q) d (le_max_left _ _) ξ t x]
    rw [evalDiffOp_sub]
    change (evalDiffOp P ⟨expLin ξ t, mem_smoothFn.mpr (contDiff_expLin ξ t)⟩).1 x -
        (evalDiffOp Q ⟨expLin ξ t, mem_smoothFn.mpr (contDiff_expLin ξ t)⟩).1 x = _
    rw [evalDiffOp_expLin P d (le_trans (le_max_left _ _) (le_max_right _ _)) ξ t x,
      evalDiffOp_expLin Q d (le_trans (le_max_right _ _) (le_max_right _ _)) ξ t x,
      ← sub_mul, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  by_cases hk : k ≤ d
  · exact polynomial_sum_range_congr h1 k hk
  · rw [symbol_eq_zero_of_lt (P - Q) (by omega), symbol_eq_zero_of_lt P (by omega),
      symbol_eq_zero_of_lt Q (by omega), sub_zero]

lemma symbol_add {n : ℕ} (P Q : DiffOp n) (k : ℕ) (x ξ : Fin n → ℝ) :
    symbol (P + Q) k x ξ = symbol P k x ξ + symbol Q k x ξ := by
  have h := symbol_sub (P + Q) Q k x ξ
  have hcancel : (P + Q) - Q = P := add_sub_cancel_right P Q
  rw [hcancel] at h
  linarith

lemma symbol_smul {n : ℕ} (r : ℝ) (P : DiffOp n) (k : ℕ) (x ξ : Fin n → ℝ) :
    symbol (r • P) k x ξ = r * symbol P k x ξ := by
  set d := max (diffOpOrder (r • P)) (diffOpOrder P)
  have h1 : ∀ t : ℝ,
      ∑ j ∈ Finset.range (d + 1), t ^ j * symbol (r • P) j x ξ =
      ∑ j ∈ Finset.range (d + 1), t ^ j * (r * symbol P j x ξ) := by
    intro t
    have hexp_pos : expLin ξ t x ≠ 0 := Real.exp_ne_zero _
    apply mul_right_cancel₀ hexp_pos
    rw [← evalDiffOp_expLin (r • P) d (le_max_left _ _) ξ t x, evalDiffOp_smul]
    change r * (evalDiffOp P ⟨expLin ξ t, mem_smoothFn.mpr (contDiff_expLin ξ t)⟩).1 x = _
    rw [evalDiffOp_expLin P d (le_max_right _ _) ξ t x, ← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  by_cases hk : k ≤ d
  · exact polynomial_sum_range_congr h1 k hk
  · rw [symbol_eq_zero_of_lt (r • P) (by omega), symbol_eq_zero_of_lt P (by omega), mul_zero]

lemma diffOpOrder_bracketDiffOp_le {n : ℕ} (P Q : DiffOp n) (d₁ d₂ : ℕ)
    (hP : diffOpOrder P ≤ d₁) (hQ : diffOpOrder Q ≤ d₂) :
    diffOpOrder (bracketDiffOp P Q) ≤ d₁ + d₂ - 1 := by
  unfold diffOpOrder
  rw [Finset.sup_le_iff]
  intro α hα
  have hle_sum : multiDeg α ≤ d₁ + d₂ := by
    have h1 : diffOpOrder (mulDiffOp P Q) ≤ d₁ + d₂ :=
      le_trans (diffOpOrder_mulDiffOp_le P Q) (Nat.add_le_add hP hQ)
    have h2 : diffOpOrder (mulDiffOp Q P) ≤ d₁ + d₂ := by
      have := le_trans (diffOpOrder_mulDiffOp_le Q P) (Nat.add_le_add hQ hP)
      omega
    have hne := Finsupp.mem_support_iff.mp hα
    by_cases h1m : α ∈ (mulDiffOp P Q).support
    · exact le_trans (Finset.le_sup h1m) h1
    · have h2m : α ∈ (mulDiffOp Q P).support := by
        by_contra h2n
        apply hne
        simp [bracketDiffOp, Finsupp.notMem_support_iff.mp h1m, Finsupp.notMem_support_iff.mp h2n]
      exact le_trans (Finset.le_sup h2m) h2
  by_cases heq : multiDeg α = d₁ + d₂
  · by_cases h0 : d₁ + d₂ = 0
    · omega
    · exfalso
      have hsym0 : ∀ x ξ, symbol (bracketDiffOp P Q) (d₁ + d₂) x ξ = 0 := by
        intro x ξ
        unfold bracketDiffOp
        rw [symbol_sub]
        have ht1 := (symbol_mulDiffOp_top_and_sub P Q d₁ d₂ hP hQ x ξ).1
        have ht2 := (symbol_mulDiffOp_top_and_sub Q P d₂ d₁ hQ hP x ξ).1
        rw [Nat.add_comm] at ht2
        rw [ht1, ht2]; ring
      have hne := Finsupp.mem_support_iff.mp hα
      have hex : ∃ x, (bracketDiffOp P Q α).1 x ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        ext x; exact hall x
      rcases hex with ⟨x, hx⟩
      have hmem : α ∈ (bracketDiffOp P Q).support.filter (fun β => multiDeg β = d₁ + d₂) :=
        Finset.mem_filter.mpr ⟨hα, heq⟩
      have hzero := mvPolynomial_sum_eq_zero _ (fun β => (bracketDiffOp P Q β).1 x)
        (fun ξ => hsym0 x ξ) α hmem
      exact hx hzero
  · omega

lemma symbol_bracketDiffOp {n : ℕ} (P Q : DiffOp n) (d₁ d₂ : ℕ)
    (hP : diffOpOrder P ≤ d₁) (hQ : diffOpOrder Q ≤ d₂) (h12 : 1 ≤ d₁ + d₂)
    (x ξ : Fin n → ℝ) :
    symbol (bracketDiffOp P Q) (d₁ + d₂ - 1) x ξ =
      poisson (symbol P d₁) (symbol Q d₂) x ξ := by
  unfold bracketDiffOp
  rw [symbol_sub]
  have hs1 := (symbol_mulDiffOp_top_and_sub P Q d₁ d₂ hP hQ x ξ).2 h12
  have hs2 := (symbol_mulDiffOp_top_and_sub Q P d₂ d₁ hQ hP x ξ).2 (by omega)
  rw [Nat.add_comm d₂ d₁] at hs2
  rw [hs1, hs2]
  unfold poisson
  rw [Finset.sum_sub_distrib]
  have hc1 : (if d₁ ≥ 1 then symbol P (d₁ - 1) x ξ * symbol Q d₂ x ξ else 0) =
      (if d₁ ≥ 1 then symbol Q d₂ x ξ * symbol P (d₁ - 1) x ξ else 0) := by
    split_ifs <;> ring
  have hc2 : (if d₂ ≥ 1 then symbol P d₁ x ξ * symbol Q (d₂ - 1) x ξ else 0) =
      (if d₂ ≥ 1 then symbol Q (d₂ - 1) x ξ * symbol P d₁ x ξ else 0) := by
    split_ifs <;> ring
  have hc3 : ∑ i : Fin n,
      partialDeriv i (fun η => symbol Q d₂ x η) ξ * partialDeriv i (fun y => symbol P d₁ y ξ) x =
      ∑ i : Fin n,
      partialDeriv i (fun y => symbol P d₁ y ξ) x * partialDeriv i (fun η => symbol Q d₂ x η) ξ :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hc1, hc2, hc3]
  ring

def mulDiffOp0 {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) : DiffOp n :=
  Finsupp.single 0 ⟨g, mem_smoothFn.mpr hg⟩

lemma evalDiffOp_mulDiffOp0 {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
    evalDiffOp (mulDiffOp0 g hg) = mulOp g hg := by
  ext φ x
  unfold mulDiffOp0
  rw [evalDiffOp_single_val, iterPartial_zero]
  rfl

lemma diffOpOrder_mulDiffOp0 {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
    diffOpOrder (mulDiffOp0 g hg) = 0 := by
  unfold diffOpOrder mulDiffOp0
  refine Nat.eq_zero_of_le_zero ?_
  rw [Finset.sup_le_iff]
  intro α hα
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset hα)
  subst this
  simp [multiDeg]

lemma symbol_mulDiffOp0 {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (x ξ : Fin n → ℝ) :
    symbol (mulDiffOp0 g hg) 0 x ξ = g x := by
  have h1 := evalDiffOp_expLin (mulDiffOp0 g hg) 0 (by rw [diffOpOrder_mulDiffOp0]) ξ 0 x
  rw [evalDiffOp_mulDiffOp0] at h1
  simpa [mulOp, expLin] using h1.symm

def zakaiDiffOp {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j)) :
    DiffOp n :=
  (∑ i : Fin n, Finsupp.single (unitIdx i + unitIdx i)
    ⟨fun _ => (1 / 2 : ℝ), mem_smoothFn.mpr contDiff_const⟩)
  - (∑ i : Fin n, Finsupp.single (unitIdx i)
    ⟨fun x => f x i, mem_smoothFn.mpr ((contDiff_pi.mp hf) i)⟩)
  - Finsupp.single (0 : Fin n → ℕ)
    ⟨fun x => divergence f x + (1 / 2 : ℝ) * ∑ j : Fin m, (h j x) ^ 2,
      mem_smoothFn.mpr ((contDiff_divergence hf).add
        (contDiff_const.mul (ContDiff.sum fun j _ => (hh j).pow 2)))⟩

lemma evalDiffOp_zakaiDiffOp {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j)) :
    evalDiffOp (zakaiDiffOp f hf h hh) = zakaiOp f hf h hh := by
  ext φ x
  have hiter1 : ∀ (i : Fin n) (y : Fin n → ℝ), iterPartial (unitIdx i) φ.1 y = partialDeriv i φ.1 y := by
    intro i y
    have h0 : unitIdx i = (0 : Fin n → ℕ) + unitIdx i := by simp
    rw [h0, iterPartial_add_unitIdx i 0 (mem_smoothFn.mp φ.2), iterPartial_zero]
  have hiter2 : ∀ i : Fin n,
      iterPartial (unitIdx i + unitIdx i) φ.1 x = partialDeriv i (partialDeriv i φ.1) x := by
    intro i
    rw [iterPartial_add_unitIdx i (unitIdx i) (mem_smoothFn.mp φ.2)]
    have heq : iterPartial (unitIdx i) φ.1 = partialDeriv i φ.1 := funext (hiter1 i)
    rw [heq]
  unfold zakaiDiffOp
  rw [evalDiffOp_sub, evalDiffOp_sub]
  change (evalDiffOp (∑ i : Fin n, Finsupp.single (unitIdx i + unitIdx i)
      ⟨fun _ => (1 / 2 : ℝ), mem_smoothFn.mpr contDiff_const⟩) φ).1 x -
    (evalDiffOp (∑ i : Fin n, Finsupp.single (unitIdx i)
      ⟨fun y => f y i, mem_smoothFn.mpr ((contDiff_pi.mp hf) i)⟩) φ).1 x -
    (evalDiffOp (Finsupp.single (0 : Fin n → ℕ)
      ⟨fun y => divergence f y + (1 / 2 : ℝ) * ∑ j : Fin m, (h j y) ^ 2,
        mem_smoothFn.mpr ((contDiff_divergence hf).add
          (contDiff_const.mul (ContDiff.sum fun j _ => (hh j).pow 2)))⟩) φ).1 x = _
  rw [evalDiffOp_sum_val, evalDiffOp_sum_val, evalDiffOp_single_val]
  simp_rw [evalDiffOp_single_val, hiter1, hiter2, iterPartial_zero]
  change (∑ i : Fin n, (1 / 2 : ℝ) * partialDeriv i (partialDeriv i φ.1) x) -
      (∑ i : Fin n, f x i * partialDeriv i φ.1 x) -
      (divergence f x + (1 / 2 : ℝ) * ∑ j : Fin m, (h j x) ^ 2) * φ.1 x =
    (1 / 2 : ℝ) * laplacian φ.1 x -
      ∑ i : Fin n, f x i * partialDeriv i φ.1 x -
      divergence f x * φ.1 x -
      (1 / 2 : ℝ) * (∑ j : Fin m, (h j x) ^ 2) * φ.1 x
  unfold laplacian
  rw [← Finset.mul_sum]
  ring

lemma diffOpOrder_zakaiDiffOp_le {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j)) :
    diffOpOrder (zakaiDiffOp f hf h hh) ≤ 2 := by
  unfold diffOpOrder zakaiDiffOp
  rw [Finset.sup_le_iff]
  intro α hα
  have hne := Finsupp.mem_support_iff.mp hα
  by_cases h0 : α = 0
  · subst h0; simp [multiDeg]
  · by_cases h1 : ∃ i : Fin n, α = unitIdx i
    · rcases h1 with ⟨i, rfl⟩
      have hdeg1 : multiDeg (unitIdx i) = 1 := by
        have := multiDeg_add_unitIdx (0 : Fin n → ℕ) i
        simpa [multiDeg] using this
      omega
    · by_cases h2 : ∃ i : Fin n, α = unitIdx i + unitIdx i
      · rcases h2 with ⟨i, rfl⟩
        have hdeg1 : multiDeg (unitIdx i) = 1 := by
          have := multiDeg_add_unitIdx (0 : Fin n → ℕ) i
          simpa [multiDeg] using this
        have hdeg2 : multiDeg (unitIdx i + unitIdx i) = 2 := by
          rw [multiDeg_add_unitIdx, hdeg1]
        omega
      · exfalso
        apply hne
        push Not at h1 h2
        rw [sub_apply, sub_apply, finsupp_sum_apply, finsupp_sum_apply]
        have s1 : ∑ i : Fin n,
            (Finsupp.single (unitIdx i + unitIdx i)
              (⟨fun _ => (1 / 2 : ℝ), mem_smoothFn.mpr contDiff_const⟩ : SmoothFn n)) α = 0 :=
          Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (h2 i)
        have s2 : ∑ i : Fin n,
            (Finsupp.single (unitIdx i)
              (⟨fun x => f x i, mem_smoothFn.mpr ((contDiff_pi.mp hf) i)⟩ : SmoothFn n)) α = 0 :=
          Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (h1 i)
        have s3 : (Finsupp.single (0 : Fin n → ℕ)
            (⟨fun x => divergence f x + (1 / 2 : ℝ) * ∑ j : Fin m, (h j x) ^ 2,
              mem_smoothFn.mpr ((contDiff_divergence hf).add
                (contDiff_const.mul (ContDiff.sum fun j _ => (hh j).pow 2)))⟩ : SmoothFn n)) α = 0 :=
          Finsupp.single_eq_of_ne h0
        rw [s1, s2, s3]
        simp

lemma symbol_zakaiDiffOp_two {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j))
    (x ξ : Fin n → ℝ) :
    symbol (zakaiDiffOp f hf h hh) 2 x ξ = (1 / 2 : ℝ) * ∑ i : Fin n, (ξ i) ^ 2 := by
  have hpoly : ∀ t : ℝ,
      ∑ k ∈ Finset.range 3, t ^ k * symbol (zakaiDiffOp f hf h hh) k x ξ =
      ∑ k ∈ Finset.range 3, t ^ k *
        (if k = 2 then (1 / 2 : ℝ) * ∑ i : Fin n, (ξ i) ^ 2
         else if k = 1 then -(∑ i : Fin n, f x i * ξ i)
         else -(divergence f x + (1 / 2 : ℝ) * ∑ j : Fin m, (h j x) ^ 2)) := by
    intro t
    have hexp_pos : expLin ξ t x ≠ 0 := Real.exp_ne_zero _
    apply mul_right_cancel₀ hexp_pos
    rw [← evalDiffOp_expLin (zakaiDiffOp f hf h hh) 2 (diffOpOrder_zakaiDiffOp_le f hf h hh) ξ t x]
    rw [evalDiffOp_zakaiDiffOp]
    change (1 / 2 : ℝ) * laplacian (expLin ξ t) x -
        ∑ i : Fin n, f x i * partialDeriv i (expLin ξ t) x -
        divergence f x * expLin ξ t x -
        (1 / 2 : ℝ) * (∑ j : Fin m, (h j x) ^ 2) * expLin ξ t x = _
    have hlap : laplacian (expLin ξ t) x =
        t ^ 2 * (∑ i : Fin n, (ξ i) ^ 2) * expLin ξ t x := by
      unfold laplacian
      have hterm : ∀ i : Fin n,
          partialDeriv i (partialDeriv i (expLin ξ t)) x =
            t ^ 2 * (ξ i) ^ 2 * expLin ξ t x := by
        intro i
        have h1 : partialDeriv i (expLin ξ t) = fun y => (t * ξ i) * expLin ξ t y :=
          funext (partialDeriv_expLin i ξ t)
        rw [h1, partialDeriv_mul i contDiff_const (contDiff_expLin ξ t) x,
          partialDeriv_const, zero_mul, zero_add, partialDeriv_expLin]
        ring
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    have hgrad : ∑ i : Fin n, f x i * partialDeriv i (expLin ξ t) x =
        t * (∑ i : Fin n, f x i * ξ i) * expLin ξ t x := by
      simp_rw [partialDeriv_expLin]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hlap, hgrad]
    simp [Finset.sum_range_succ]
    ring
  exact polynomial_sum_range_congr hpoly 2 le_rfl

def diffOpSubalgebra (n : ℕ) : LieSubalgebra ℝ (Module.End ℝ (SmoothFn n)) where
  carrier := Set.range (@evalDiffOp n)
  add_mem' := by
    rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
    exact ⟨P + Q, evalDiffOp_add P Q⟩
  zero_mem' := ⟨0, evalDiffOp_zero⟩
  smul_mem' := by
    rintro r _ ⟨P, rfl⟩
    exact ⟨r • P, evalDiffOp_smul r P⟩
  lie_mem' := by
    rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
    exact ⟨bracketDiffOp P Q, evalDiffOp_bracketDiffOp P Q⟩

lemma estimationAlgebra_le_diffOpSubalgebra {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j)) :
    estimationAlgebra f hf h hh ≤ diffOpSubalgebra n := by
  unfold estimationAlgebra
  rw [LieSubalgebra.lieSpan_le]
  intro T hT
  rcases hT with rfl | ⟨j, rfl⟩
  · exact ⟨zakaiDiffOp f hf h hh, evalDiffOp_zakaiDiffOp f hf h hh⟩
  · exact ⟨mulDiffOp0 (h j) (hh j), evalDiffOp_mulDiffOp0 (h j) (hh j)⟩

end WeakMitter
