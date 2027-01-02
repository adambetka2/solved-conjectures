module

public import WeakMitter.Order

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


abbrev Block (n : ℕ) := Finset (Fin n)

def part (s : Block n) (x : Point n) : Point n := fun i => if i ∈ s then x i else 0

def scale (s : Block n) (t : ℝ) (x : Point n) : Point n :=
  fun i => if i ∈ s then t * x i else x i

def quad (s : Block n) (x : Point n) : ℝ := (1 / 2 : ℝ) * ∑ i ∈ s, (x i)^2

def lengthSq (x : Point n) : ℝ := ∑ i, (x i)^2

def dot (s : Block n) (x p : Point n) : ℝ := ∑ i ∈ s, x i * p i

def radialDeriv (s : Block n) (g : Field n) (x : Point n) : ℝ :=
  ∑ i ∈ s, x i * partialDeriv i g x

def kinetic (s : Block n) : Phase n := fun _ p => quad s p

def potential (s : Block n) : Phase n := fun x _ => quad s x

variable (s : Block n)

@[simp] theorem part_mem {i : Fin n} (hi : i ∈ s) (x : Point n) : part s x i = x i :=
  ite_eq_left hi

@[simp] theorem part_notMem {i : Fin n} (hi : i ∉ s) (x : Point n) : part s x i = 0 :=
  ite_eq_right hi

theorem part_add_compl (x : Point n) : part s x + part sᶜ x = x := by
  funext i
  by_cases hi : i ∈ s <;> simp [part, hi]

theorem scale_eq (t : ℝ) (x : Point n) : scale s t x = part sᶜ x + t • part s x := by
  funext i
  by_cases hi : i ∈ s <;> simp [scale, part, hi]

@[simp] theorem scale_one (x : Point n) : scale s 1 x = x := by
  funext i
  simp [scale]

@[simp] theorem scale_zero (x : Point n) : scale s 0 x = part sᶜ x := by
  simp [scale_eq]

@[simp] theorem scale_mul (t u : ℝ) (x : Point n) :
    scale s t (scale s u x) = scale s (t * u) x := by
  funext i
  by_cases hi : i ∈ s <;> simp [scale, hi, mul_assoc]

theorem part_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (part s) := by
  refine contDiff_pi.mpr fun i => ?_
  by_cases hi : i ∈ s
  · simpa only [part, ite_eq_left hi] using (contDiff_coord i)
  · simp only [part, ite_eq_right hi]
    exact contDiff_const

theorem scale_smooth (t : ℝ) : ContDiff ℝ (∞ : WithTop ℕ∞) (scale s t) := by
  simp_rw [funext (scale_eq s t)]
  exact (part_smooth sᶜ).add ((part_smooth s).const_smul t)

theorem quad_smooth : Smooth (quad s) :=
  contDiff_const.mul (ContDiff.sum fun i _ => (contDiff_coord i).pow 2)

theorem sq_smooth : Smooth (lengthSq (n := n)) :=
  ContDiff.sum fun i _ => (contDiff_coord i).pow 2

theorem lengthSq_nonneg (x : Point n) : 0 ≤ lengthSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coord_sq_le (x : Point n) (i : Fin n) : (x i)^2 ≤ lengthSq x :=
  Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => _root_.sq_nonneg _)
    (Finset.mem_univ _)

theorem quad_nonneg (x : Point n) : 0 ≤ quad s x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => _root_.sq_nonneg _)

theorem dot_flip (x p : Point n) : dot s x p = dot s p x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_self (x : Point n) : dot s x x = 2 * quad s x := by
  unfold dot quad
  simp_rw [← sq]
  ring

theorem dot_smooth (a : Point n) : Smooth (dot s a) :=
  ContDiff.sum fun i _ => contDiff_const.mul (contDiff_coord i)

theorem dot_part (a x : Point n) :
    ∑ i, part s a i * x i = dot s a x := by
  simp only [part, ite_mul, zero_mul, ← Finset.sum_filter, dot]
  simp

theorem deriv_dot (a : Point n) (i : Fin n) (x : Point n) :
    partialDeriv i (dot s a) x = part s a i := by
  have he : dot s a = fun y => 1 * ∑ j, part s a j * y j := by
    funext y
    rw [one_mul, dot_part]
  rw [he, partialDeriv_linear, one_mul]

theorem deriv_coord_sq (i j : Fin n) (x : Point n) :
    partialDeriv i (fun y => (y j)^2) x = if j = i then 2 * x i else 0 := by
  simp only [sq, partialDeriv_mul i (contDiff_coord j) (contDiff_coord j), partialDeriv_coord]
  split_ifs with h
  · subst j
    ring
  · ring

theorem deriv_sq (i : Fin n) (x : Point n) : partialDeriv i lengthSq x = 2 * x i := by
  unfold lengthSq
  rw [partialDeriv_sum Finset.univ i (fun j y => (y j)^2)
    (fun j _ => (contDiff_coord j).pow 2)]
  simp [deriv_coord_sq]

theorem deriv_quad (i : Fin n) (x : Point n) : partialDeriv i (quad s) x = part s x i := by
  change partialDeriv i ((1 / 2 : ℝ) • (fun y : Point n => ∑ j ∈ s, (y j)^2)) x = _
  rw [partialDeriv_smul i _ (ContDiff.sum (s := s) fun j _ => (contDiff_coord j).pow 2),
    partialDeriv_sum s i (fun j y => (y j)^2) (fun j _ => (contDiff_coord j).pow 2)]
  simp only [deriv_coord_sq, Finset.sum_ite_eq', part]
  split <;> ring

theorem radialDeriv_eq (g : Field n) (x : Point n) :
    radialDeriv s g x = dirDeriv (part s x) g x :=
  (dot_part s x fun i => partialDeriv i g x).symm

theorem quad_radial (g : Field n) : pairing (quad s) g = radialDeriv s g := by
  funext x
  simp only [radialDeriv_eq, dirDeriv, pairing, deriv_quad]

theorem quad_pair : pairing (quad s) (quad s) = (2 : ℝ) • quad s := by
  rw [quad_radial]
  funext x
  change (∑ i ∈ s, x i * partialDeriv i (quad s) x) = 2 * quad s x
  rw [← dot_self]
  exact Finset.sum_congr rfl fun i hi => by rw [deriv_quad, part_mem s hi]

theorem quad_scale (t : ℝ) (x : Point n) :
    quad s (scale s t x) = t^2 * quad s x := by
  unfold quad
  rw [mul_left_comm (t^2)]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [scale, ite_eq_left hi, mul_pow]

theorem quad_compl (x : Point n) : quad s x + quad sᶜ x = quad Finset.univ x := by
  unfold quad
  rw [← mul_add, Finset.sum_add_sum_compl]

theorem kinetic_compl : kinetic s + kinetic sᶜ = kinetic Finset.univ := by
  funext x p
  exact quad_compl s p

theorem quad_ne (hs : s.Nonempty) : quad s ≠ 0 := by
  intro h
  have he := congrFun h (fun _ => 1)
  simp [quad] at he
  exact hs.ne_empty he

end WeakMitter
