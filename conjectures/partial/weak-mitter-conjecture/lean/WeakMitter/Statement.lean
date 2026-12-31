module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff

namespace WeakMitter

def SmoothFn (n : ℕ) : Submodule ℝ ((Fin n → ℝ) → ℝ) where
  carrier := {φ | ContDiff ℝ (∞ : WithTop ℕ∞) φ}
  add_mem' {a b} ha hb := by
    change ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => a x + b x)
    exact ha.add hb
  zero_mem' := by
    change ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ => (0 : ℝ))
    exact contDiff_const
  smul_mem' c φ hφ := by
    change ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => c • φ x)
    exact hφ.const_smul c

lemma mem_smoothFn {n : ℕ} {φ : (Fin n → ℝ) → ℝ} :
    φ ∈ SmoothFn n ↔ ContDiff ℝ (∞ : WithTop ℕ∞) φ := by
  rfl

def partialDeriv {n : ℕ} (i : Fin n) (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ φ x (Pi.single i (1 : ℝ))

lemma contDiff_partialDeriv {n : ℕ} (i : Fin n) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (partialDeriv i φ) := by
  have hf : ContDiff ℝ (∞ : WithTop ℕ∞) (fderiv ℝ φ) := hφ.fderiv_right (m := ∞) (by simp)
  exact hf.clm_apply contDiff_const

def laplacian {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, partialDeriv i (partialDeriv i φ) x

def divergence {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, partialDeriv i (fun y => f y i) x

lemma contDiff_laplacian {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (laplacian φ) := by
  unfold laplacian
  exact ContDiff.sum fun i _ => contDiff_partialDeriv i (contDiff_partialDeriv i hφ)

lemma contDiff_divergence {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (divergence f) := by
  unfold divergence
  exact ContDiff.sum fun i _ => contDiff_partialDeriv i ((contDiff_pi.mp hf) i)

lemma partialDeriv_add {n : ℕ} (i : Fin n) {φ ψ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (x : Fin n → ℝ) :
    partialDeriv i (φ + ψ) x = partialDeriv i φ x + partialDeriv i ψ x := by
  unfold partialDeriv
  rw [fderiv_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
  rfl

lemma partialDeriv_smul {n : ℕ} (i : Fin n) (c : ℝ) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (x : Fin n → ℝ) :
    partialDeriv i (c • φ) x = c * partialDeriv i φ x := by
  unfold partialDeriv
  rw [fderiv_const_smul (hφ.differentiable (by simp) x)]
  rfl

def zakaiOp {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j)) :
    Module.End ℝ (SmoothFn n) where
  toFun φ :=
    ⟨fun x =>
        (1 / 2 : ℝ) * laplacian φ.1 x
        - ∑ i : Fin n, f x i * partialDeriv i φ.1 x
        - divergence f x * φ.1 x
        - (1 / 2 : ℝ) * (∑ j : Fin m, (h j x) ^ 2) * φ.1 x, by
      have hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ.1 := mem_smoothFn.mp φ.2
      have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => (1 / 2 : ℝ) * laplacian φ.1 x) :=
        contDiff_const.mul (contDiff_laplacian hφ)
      have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => ∑ i : Fin n, f x i * partialDeriv i φ.1 x) :=
        ContDiff.sum fun i _ => ((contDiff_pi.mp hf) i).mul (contDiff_partialDeriv i hφ)
      have h3 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => divergence f x * φ.1 x) :=
        (contDiff_divergence hf).mul hφ
      have h4 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => (1 / 2 : ℝ) * (∑ j : Fin m, (h j x) ^ 2) * φ.1 x) :=
        (contDiff_const.mul (ContDiff.sum fun j _ => (hh j).pow 2)).mul hφ
      exact mem_smoothFn.mpr (((h1.sub h2).sub h3).sub h4)⟩
  map_add' φ ψ := by
    have hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ.1 := mem_smoothFn.mp φ.2
    have hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ.1 := mem_smoothFn.mp ψ.2
    ext x
    change (1 / 2 : ℝ) * laplacian (φ.1 + ψ.1) x
        - ∑ i : Fin n, f x i * partialDeriv i (φ.1 + ψ.1) x
        - divergence f x * (φ.1 x + ψ.1 x)
        - (1 / 2 : ℝ) * (∑ j : Fin m, (h j x) ^ 2) * (φ.1 x + ψ.1 x) =
      ((1 / 2 : ℝ) * laplacian φ.1 x
        - ∑ i : Fin n, f x i * partialDeriv i φ.1 x
        - divergence f x * φ.1 x
        - (1 / 2 : ℝ) * (∑ j : Fin m, (h j x) ^ 2) * φ.1 x) +
      ((1 / 2 : ℝ) * laplacian ψ.1 x
        - ∑ i : Fin n, f x i * partialDeriv i ψ.1 x
        - divergence f x * ψ.1 x
        - (1 / 2 : ℝ) * (∑ j : Fin m, (h j x) ^ 2) * ψ.1 x)
    have hlap : laplacian (φ.1 + ψ.1) x = laplacian φ.1 x + laplacian ψ.1 x := by
      unfold laplacian
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpi : partialDeriv i (φ.1 + ψ.1) = partialDeriv i φ.1 + partialDeriv i ψ.1 := by
        ext y; exact partialDeriv_add i hφ hψ y
      rw [hpi]
      exact partialDeriv_add i (contDiff_partialDeriv i hφ) (contDiff_partialDeriv i hψ) x
    have hgrad : (∑ i : Fin n, f x i * partialDeriv i (φ.1 + ψ.1) x) =
        (∑ i : Fin n, f x i * partialDeriv i φ.1 x) + (∑ i : Fin n, f x i * partialDeriv i ψ.1 x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialDeriv_add i hφ hψ x, mul_add]
    rw [hlap, hgrad]
    ring
  map_smul' c φ := by
    have hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ.1 := mem_smoothFn.mp φ.2
    ext x
    change (1 / 2 : ℝ) * laplacian (c • φ.1) x
        - ∑ i : Fin n, f x i * partialDeriv i (c • φ.1) x
        - divergence f x * (c * φ.1 x)
        - (1 / 2 : ℝ) * (∑ j : Fin m, (h j x) ^ 2) * (c * φ.1 x) =
      c * ((1 / 2 : ℝ) * laplacian φ.1 x
        - ∑ i : Fin n, f x i * partialDeriv i φ.1 x
        - divergence f x * φ.1 x
        - (1 / 2 : ℝ) * (∑ j : Fin m, (h j x) ^ 2) * φ.1 x)
    have hlap : laplacian (c • φ.1) x = c * laplacian φ.1 x := by
      unfold laplacian
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpi : partialDeriv i (c • φ.1) = c • partialDeriv i φ.1 := by
        ext y; exact partialDeriv_smul i c hφ y
      rw [hpi]
      exact partialDeriv_smul i c (contDiff_partialDeriv i hφ) x
    have hgrad : (∑ i : Fin n, f x i * partialDeriv i (c • φ.1) x) =
        c * (∑ i : Fin n, f x i * partialDeriv i φ.1 x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialDeriv_smul i c hφ x]
      ring
    rw [hlap, hgrad]
    ring

def mulOp {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
    Module.End ℝ (SmoothFn n) where
  toFun φ := ⟨fun x => g x * φ.1 x, mem_smoothFn.mpr (hg.mul (mem_smoothFn.mp φ.2))⟩
  map_add' φ ψ := by ext x; change g x * (φ.1 x + ψ.1 x) = g x * φ.1 x + g x * ψ.1 x; ring
  map_smul' c φ := by ext x; change g x * (c * φ.1 x) = c * (g x * φ.1 x); ring

instance instLieRingEndSmoothFn (n : ℕ) : LieRing (Module.End ℝ (SmoothFn n)) :=
  LieRing.ofAssociativeRing

def estimationAlgebra {n m : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j)) :
    LieSubalgebra ℝ (Module.End ℝ (SmoothFn n)) :=
  LieSubalgebra.lieSpan ℝ (Module.End ℝ (SmoothFn n))
    ({zakaiOp f hf h hh} ∪ Set.range (fun j => mulOp (h j) (hh j)))

def IsAffine {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (a : Fin n → ℝ) (b : ℝ), ∀ x : Fin n → ℝ, g x = (∑ i : Fin n, a i * x i) + b

def WeakMitterConjectureStatement : Prop :=
  ∀ (n m : ℕ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j)),
    Module.Finite ℝ (estimationAlgebra f hf h hh) →
    ∀ j : Fin m, IsAffine (h j)

end WeakMitter
