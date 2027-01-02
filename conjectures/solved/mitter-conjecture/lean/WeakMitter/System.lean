module

public import WeakMitter.Mitter
public import WeakMitter.Polynomiality

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Field (n : ℕ) := Point n → ℝ
abbrev Operator (n : ℕ) := Module.End ℝ (SmoothFn n)
abbrev Smooth {n : ℕ} (u : Field n) := ContDiff ℝ (∞ : WithTop ℕ∞) u

structure Model (n m : ℕ) where
  f : Point n → Point n
  hf : ContDiff ℝ (∞ : WithTop ℕ∞) f
  h : Fin m → Field n
  hh : ∀ i, Smooth (h i)

variable {n m : ℕ}

namespace Model

variable (S : Model n m)

abbrev algebra := estimationAlgebra S.f S.hf S.h S.hh
abbrev L := zakaiOp S.f S.hf S.h S.hh
abbrev finite := Module.Finite ℝ S.algebra

theorem L_mem : S.L ∈ S.algebra :=
  LieSubalgebra.subset_lieSpan (Or.inl rfl)

theorem obs_mem (j : Fin m) : mulOp (S.h j) (S.hh j) ∈ S.algebra :=
  LieSubalgebra.subset_lieSpan (Or.inr ⟨j, rfl⟩)

def Contains (g : Field n) : Prop := ∃ hg : Smooth g, mulOp g hg ∈ S.algebra

theorem obs (j : Fin m) : S.Contains (S.h j) := ⟨S.hh j, S.obs_mem j⟩

end Model

def pairing (a b : Field n) : Field n := fun x => ∑ i, partialDeriv i a x * partialDeriv i b x

lemma pairing_smooth {a b : Field n} (ha : Smooth a) (hb : Smooth b) :
    Smooth (pairing a b) :=
  ContDiff.sum fun i _ => (contDiff_partialDeriv i ha).mul (contDiff_partialDeriv i hb)

lemma double_bracket (S : Model n m) {a b : Field n} (ha : Smooth a) (hb : Smooth b) :
    ⁅⁅S.L, mulOp a ha⁆, mulOp b hb⁆ = mulOp (pairing a b) (pairing_smooth ha hb) :=
  double_bracket_zakai_mulOp S.f S.hf S.h S.hh a b ha hb

def oneFn (n : ℕ) : SmoothFn n := ⟨fun _ => 1, mem_smoothFn.mpr contDiff_const⟩

theorem mulOp_ne_zero {g : Field n} {hg : Smooth g} (h : g ≠ 0) : mulOp g hg ≠ 0 := by
  intro he
  apply h
  funext x
  have ht := congrArg (fun P : Operator n => (P (oneFn n)).1 x) he
  change g x * 1 = 0 at ht
  exact (mul_one _).symm.trans ht

theorem mulOp_add {a b : Field n} (ha : Smooth a) (hb : Smooth b) :
    mulOp (a + b) (ha.add hb) = mulOp a ha + mulOp b hb := by
  ext φ x
  exact add_mul _ _ _

theorem mulOp_smul (t : ℝ) {a : Field n} (ha : Smooth a) :
    mulOp (t • a) (ha.const_smul t) = t • mulOp a ha := by
  ext φ x
  exact mul_assoc t (a x) (φ.1 x)

structure Closed (U : Field n → Prop) : Prop where
  add : ∀ {a b}, U a → U b → U (a + b)
  smul : ∀ (t : ℝ) {a}, U a → U (t • a)
  pair : ∀ {a b}, U a → U b → U (pairing a b)

theorem Model.closed (S : Model n m) : Closed S.Contains where
  add := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨ha.add hb, (mulOp_add ha hb).symm ▸ S.algebra.add_mem ha' hb'⟩
  smul := by
    rintro t a ⟨ha, ha'⟩
    exact ⟨ha.const_smul t, (mulOp_smul t ha).symm ▸ S.algebra.smul_mem t ha'⟩
  pair := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨pairing_smooth ha hb, ?_⟩
    rw [← double_bracket S ha hb]
    exact S.algebra.lie_mem (S.algebra.lie_mem S.L_mem ha') hb'

theorem Model.quadratic (S : Model n m) (hS : S.finite) (g : Field n) (hg : S.Contains g) :
    ∃ (A : Fin n → Fin n → ℝ) (b : Point n) (c : ℝ),
      (∀ i j, A i j = A j i) ∧
      ∀ x : Point n, g x = (1 / 2 : ℝ) * (∑ i, ∑ j, A i j * x i * x j) +
              (∑ i, b i * x i) + c := by
  obtain ⟨hg, hmem⟩ := hg
  exact ocone_quadratic S.f S.hf S.h S.hh hS g hg hmem

theorem strong_implies_weak (H : MitterConjecture) : WeakMitterConjectureStatement := by
  intro n m f hf h hh hfin j
  exact H n m f hf h hh hfin (h j) (hh j) ((Model.mk f hf h hh).obs_mem j)

end WeakMitter
