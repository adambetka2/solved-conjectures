module

public import WeakMitter.Splitting

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


structure FiberLinear (A : Phase n) : Prop where
  regular : Regular A
  homogeneous : ∀ (t : ℝ) (x p : Point n), A x (t • p) = t * A x p

theorem Model.first_symbol (S : Model n m) (P : S.algebra) : FiberLinear (S.sym 1 P) where
  regular := S.sym_regular _ _
  homogeneous t x p := by
    have he : t • p = scale Finset.univ t p := by ext; simp [scale]
    change symbol _ _ x _ = t * symbol _ _ x p
    rw [he, symbol, symbol, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hd : blockDeg Finset.univ α = 1 := (Finset.mem_filter.mp hα).2
    rw [monom_scale, hd, pow_one]
    ring

namespace FiberLinear

variable {A : Phase n} (ha : FiberLinear A)

def vector (A : Phase n) (x : Point n) : Point n := fun i => dp i A x 0

include ha

theorem expansion (x p : Point n) : A x p = dot Finset.univ (vector A x) p := by
  have H := hasDerivAt_line 0 p (ha.regular.p x) 0
  simp only [zero_add, ha.homogeneous, zero_smul] at H
  have he := H.unique ((hasDerivAt_id' 0).mul_const (A x p))
  rw [one_mul] at he
  rw [dot_flip]
  exact he.symm

theorem deriv_p (x p : Point n) (i : Fin n) : dp i A x p = vector A x i := by
  have h : A x = dot Finset.univ (vector A x) := funext (ha.expansion x)
  rw [dp, h, deriv_dot, part_mem _ (Finset.mem_univ _)]

theorem add (x p q : Point n) : A x (p + q) = A x p + A x q := by
  simp only [ha.expansion, dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dx_add (x p q : Point n) (i : Fin n) :
    dx i A x (p + q) = dx i A x p + dx i A x q := by
  have h : (fun y => A y (p + q)) = fun y => A y p + A y q := funext fun _ => ha.add _ _ _
  rw [dx, h, deriv_sum i (ha.regular.x p) (ha.regular.x q)]
  rfl

theorem dx_smul (t : ℝ) (x p : Point n) (i : Fin n) :
    dx i A x (t • p) = t * dx i A x p := by
  have h : (fun y => A y (t • p)) = fun y => t * A y p := funext fun _ => ha.homogeneous _ _ _
  rw [dx, h, deriv_const_mul i t (ha.regular.x p)]
  rfl

theorem transport_smul (s : Block n) (t : ℝ) (x p : Point n) :
    transport s A x (t • p) = t^2 * transport s A x p := by
  simp only [transport, Pi.smul_apply, smul_eq_mul, ha.dx_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem vector_smooth (i : Fin n) : Smooth (fun x => vector A x i) :=
  (ha.regular.dp' i).x 0

theorem transverse_zero (s : Block n) (hg : poisson (transport s A) A = 0)
    (x p : Point n) (hp : ∀ i ∈ s, p i = 0) : ∀ i ∈ s, dx i A x p = 0 := by
  have he : (fun y => transport s A y p) = fun _ => 0 := by
    funext y
    exact Finset.sum_eq_zero fun i hi => by rw [hp i hi, zero_mul]
  have hx (j : Fin n) : dx j (transport s A) x p = 0 := by
    rw [dx, he, partialDeriv_const]
  have hd (j : Fin n) : dp j (transport s A) x p = if j ∈ s then dx j A x p else 0 := by
    unfold dp transport
    rw [partialDeriv_sum s j (fun i q => q i * dx i A x q)
      (fun i _ => (contDiff_coord i).mul ((ha.regular.dx' i).p x))]
    have hterm (i : Fin n) (hi : i ∈ s) :
        partialDeriv j (fun q => q i * dx i A x q) p =
          if i = j then dx i A x p else 0 := by
      rw [partialDeriv_mul _ (contDiff_coord i) ((ha.regular.dx' i).p x),
        partialDeriv_coord, hp i hi, zero_mul, add_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hh : bracketOn Finset.univ (transport s A) A x p = 0 := congrFun (congrFun hg x) p
  simp only [bracketOn, hx, hd, zero_mul, sub_zero, ite_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, ← sq] at hh
  intro i hi
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hh i hi
  exact sq_eq_zero_iff.mp ht

theorem transverse (s : Block n) (hg : poisson (transport s A) A = 0)
    (x p : Point n) : transport s A x p = transport s A x (part s p) := by
  have he := ha.transverse_zero s hg x (part sᶜ p) (fun i hi => by simp [part, hi])
  apply Finset.sum_congr rfl
  intro i hi
  have hd := ha.dx_add x (part s p) (part sᶜ p) i
  rw [part_add_compl, he i hi, add_zero] at hd
  rw [hd, part_mem s hi]

end FiberLinear

end WeakMitter
