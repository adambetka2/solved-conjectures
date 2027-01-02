module

public import WeakMitter.Comparison

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


theorem laplacian_product {f g : Field n} (hf : Smooth f) (hg : Smooth g) (x : Point n) :
    laplacian (fun y => f y * g y) x =
      laplacian f x * g x + 2 * pairing f g x + f x * laplacian g x := by
  simp only [laplacian, pairing, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [funext (partialDeriv_mul i hf hg), deriv_sum i ((contDiff_partialDeriv i hf).mul hg)
      (hf.mul (contDiff_partialDeriv i hg)),
    partialDeriv_mul _ (contDiff_partialDeriv i hf) hg,
    partialDeriv_mul _ hf (contDiff_partialDeriv i hg)]
  ring

theorem laplacian_square {f : Field n} (hf : Smooth f) (x : Point n) :
    laplacian (fun y => f y ^ 2) x = 2 * pairing f f x + 2 * f x * laplacian f x := by
  simp only [sq, laplacian_product hf hf]
  ring

theorem derivative_square {f : Field n} (hf : Smooth f) (i : Fin n) (x : Point n) :
    partialDeriv i (fun y => f y ^ 2) x = 2 * f x * partialDeriv i f x := by
  simp only [sq, partialDeriv_mul i hf hf]
  ring

theorem pairing_square {f g : Field n} (hf : Smooth f) (hg : Smooth g) (x : Point n) :
    pairing (fun y => f y ^ 2) (fun y => g y ^ 2) x = 4 * (f x * g x) * pairing f g x := by
  simp only [pairing, derivative_square hf, derivative_square hg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def cost (v : Point n) (f : Field n) (x : Point n) : ℝ :=
  pairing f f x + f x * (laplacian f x - 2 * dirDeriv v f x)

theorem Model.product_adjoint (S : Model n m) (s : Block n) {f g : Field n}
    (hf : Smooth f) (hg : Smooth g) {x : Point n} (ho : pairing f g x = 0) :
    S.adjoint s (fun y => f y ^ 2 * g y ^ 2) x =
    cost (S.drift s x) f x * g x ^ 2 + f x ^ 2 * cost (S.drift s x) g x +
      S.killing s x * (f x ^ 2 * g x ^ 2) := by
  rw [adjoint, laplacian_product (hf.pow 2) (hg.pow 2), laplacian_square hf,
    laplacian_square hg, pairing_square hf hg, ho,
    dir_mul _ (hf.pow 2) (hg.pow 2), dir_sq _ hf, dir_sq _ hg]
  unfold cost
  ring

def Shape (s : Block n) (g : Field n) (c : ℝ) : Prop :=
  ∀ i x, partialDeriv i g x = c * part s x i

namespace Shape

variable {s : Block n} {g : Field n} {c : ℝ} (h : Shape s g c)

include h

theorem pair (x : Point n) : pairing g g x = c^2 * blockSq s x := by
  unfold Shape at h
  simp only [pairing, h, blockSq, lengthSq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem direction (v x : Point n) : dirDeriv v g x = c * dot s x v := by
  unfold Shape at h
  simp only [dirDeriv, h, ← dot_part, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lap (x : Point n) : laplacian g x = c * s.card := by
  have he (i : Fin n) : partialDeriv i (partialDeriv i g) x = if i ∈ s then c else 0 := by
    rw [funext (h i)]
    by_cases hi : i ∈ s
    · simp only [part_mem s hi, deriv_const_mul i c (contDiff_coord i), partialDeriv_coord,
        hi, ↓reduceIte, mul_one]
    · simp only [part_notMem s hi, mul_zero, partialDeriv_const, hi, ↓reduceIte]
  simp [laplacian, he, mul_comm]

end Shape

def bend (g : Field n) : Field n := fun x => 1 - g x^2

theorem bend_smooth {g : Field n} (hg : Smooth g) : Smooth (bend g) :=
  contDiff_const.sub (hg.pow 2)

theorem bend_deriv {g : Field n} (hg : Smooth g) (i : Fin n) (x : Point n) :
    partialDeriv i (bend g) x = -(2 * g x * partialDeriv i g x) := by
  unfold bend
  rw [partialDeriv_sub _ contDiff_const (hg.pow 2), partialDeriv_const, zero_sub,
    derivative_square hg]

theorem bend_pair {g : Field n} (hg : Smooth g) (x : Point n) :
    pairing (bend g) (bend g) x = 4 * g x ^ 2 * pairing g g x := by
  simp only [pairing, bend_deriv hg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem bend_direction {g : Field n} (hg : Smooth g) (v x : Point n) :
    dirDeriv v (bend g) x = -(2 * g x) * dirDeriv v g x := by
  simp only [dirDeriv, bend_deriv hg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem bend_lap {g : Field n} (hg : Smooth g) (x : Point n) :
    laplacian (bend g) x = -(2 * pairing g g x + 2 * g x * laplacian g x) := by
  have h : laplacian (fun _ : Point n => (1 : ℝ)) x = 0 := by
    unfold laplacian
    simp [funext (partialDeriv_const _ (1 : ℝ)), partialDeriv_const]
  unfold bend
  rw [laplacian_sub contDiff_const (hg.pow 2), h, zero_sub, laplacian_square hg]

end WeakMitter
