module

public import WeakMitter.System
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}

abbrev Axes (n : ℕ) : Type := ↥(Matrix.unitaryGroup (Fin n) ℝ)

namespace Axes

variable (U : Axes n)

def axis (i : Fin n) : Point n := fun j => U.val j i

def view (x : Point n) : Point n := fun i => ∑ j, U.axis i j * x j

def push (x : Point n) : Point n := fun i => ∑ j, U.axis j i * x j

theorem axis_dot (i j : Fin n) :
    ∑ k, U.axis i k * U.axis j k = if i = j then 1 else 0 := by
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) U.property.1
  simpa [axis, Matrix.mul_apply, Matrix.one_apply] using he

theorem dual_dot (i j : Fin n) :
    ∑ k, U.axis k i * U.axis k j = if i = j then 1 else 0 := by
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) U.property.2
  simpa [axis, Matrix.mul_apply, Matrix.one_apply] using he

@[simp] theorem view_push (x : Point n) : U.view (U.push x) = x := by
  funext i
  simp only [view, push, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, axis_dot, ite_mul, one_mul, zero_mul]
  simp

@[simp] theorem push_view (x : Point n) : U.push (U.view x) = x := by
  funext i
  simp only [push, view, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, dual_dot, ite_mul, one_mul, zero_mul]
  simp

theorem view_dot (x y : Point n) :
    ∑ i, U.view x i * U.view y i = ∑ i, x i * y i := by
  have aux : ∀ a b : Point n, ∑ i, a i * U.view b i = ∑ i, U.push a i * b i := by
    intro a b
    simp only [view, push, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [aux, push_view]

theorem view_smooth (i : Fin n) : Smooth (fun x => U.view x i) :=
  ContDiff.sum fun j _ => contDiff_const.mul (contDiff_coord j)

theorem push_smooth (i : Fin n) : Smooth (fun x => U.push x i) :=
  ContDiff.sum fun j _ => contDiff_const.mul (contDiff_coord j)

theorem deriv_view (i j : Fin n) (x : Point n) :
    partialDeriv j (fun y => U.view y i) x = U.axis i j := by
  simpa [view] using partialDeriv_linear j (U.axis i) 1 x

theorem dir_view (i k : Fin n) (x : Point n) :
    dirDeriv (U.axis k) (fun y => U.view y i) x = if i = k then 1 else 0 := by
  simp only [dirDeriv, deriv_view, axis_dot]
  simp [eq_comm]

theorem pairing_axes (a b : Field n) (x : Point n) :
    pairing a b x = ∑ i, dirDeriv (U.axis i) a x * dirDeriv (U.axis i) b x :=
  (U.view_dot (fun j => partialDeriv j a x) (fun j => partialDeriv j b x)).symm

def diag (d b : Point n) (c : ℝ) : Field n := fun x =>
  (1 / 2 : ℝ) * (∑ i, d i * (U.view x i)^2) + (∑ i, b i * U.view x i) + c

theorem diag_smooth (d b : Point n) (c : ℝ) : Smooth (U.diag d b c) :=
  ((contDiff_const.mul (ContDiff.sum fun i _ =>
    contDiff_const.mul ((U.view_smooth i).pow 2))).add
      (ContDiff.sum fun i _ => contDiff_const.mul (U.view_smooth i))).add contDiff_const

theorem spectral_form (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (x : Point n) :
    (∑ i, ∑ j, A i j * x i * x j) =
    ∑ i, hA.eigenvalues i * (view hA.eigenvectorUnitary x i)^2 := by
  let V : Axes n := hA.eigenvectorUnitary
  have he : ∀ i j, A i j = ∑ k, V.axis k i * hA.eigenvalues k * V.axis k j := by
    intro i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_apply, star_trivial, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at h
    simpa [V, axis, mul_ite] using h
  simp_rw [he, Finset.sum_mul]
  calc
    _ = ∑ k, ∑ i, ∑ j, V.axis k i * hA.eigenvalues k * V.axis k j * x i * x j := by
      conv_lhs => arg 2; ext; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      change _ = hA.eigenvalues k * (∑ i, V.axis k i * x i)^2
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

end Axes

theorem Model.diagonalize (S : Model n m) (hS : S.finite) {g : Field n} (hg : S.Contains g) :
    ∃ (U : Axes n) (d b : Point n) (c : ℝ), g = U.diag d b c := by
  obtain ⟨A, b, c, hsym, he⟩ := S.quadratic hS g hg
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of A
  have hM : M.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    simpa [M] using hsym j i
  let U : Axes n := hM.eigenvectorUnitary
  refine ⟨U, hM.eigenvalues, U.view b, c, ?_⟩
  funext x
  rw [he, Axes.diag, Axes.view_dot, ← Axes.spectral_form M hM x]
  rfl

end WeakMitter
