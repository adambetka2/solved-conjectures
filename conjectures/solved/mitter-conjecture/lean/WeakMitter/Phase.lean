module

public import WeakMitter.Blocks

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


def dx (i : Fin n) (A : Phase n) : Phase n := fun x p => partialDeriv i (fun y => A y p) x

def dp (i : Fin n) (A : Phase n) : Phase n := fun x => partialDeriv i (A x)

def bracketOn (s : Block n) (A B : Phase n) : Phase n := fun x p =>
  ∑ i ∈ s, (dp i A x p * dx i B x p - dx i A x p * dp i B x p)

def transport (s : Block n) (A : Phase n) : Phase n := fun x p => ∑ i ∈ s, p i * dx i A x p

def shear (s : Block n) (A : Phase n) : Phase n := fun x p => ∑ i ∈ s, x i * dp i A x p

def Regular (A : Phase n) : Prop :=
  ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : Point n × Point n => A u.1 u.2)

variable {A B : Phase n}

theorem Regular.cont (ha : Regular A) :
    Continuous (fun u : Point n × Point n => A u.1 u.2) :=
  ContDiff.continuous ha

theorem Regular.x (ha : Regular A) (p : Point n) : Smooth (fun y => A y p) :=
  ContDiff.comp ha (contDiff_id.prodMk contDiff_const)

theorem Regular.p (ha : Regular A) (x : Point n) : Smooth (A x) :=
  (show ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : Point n × Point n => A u.1 u.2) from ha).comp
    (contDiff_const (c := x) |>.prodMk contDiff_id)

lemma symbol_regular (P : DiffOp n) (d : ℕ) : Regular (symbol P d) := by
  unfold Regular symbol
  exact ContDiff.sum fun α _ => ((mem_smoothFn.mp (P α).2).comp contDiff_fst).mul
    ((contDiff_monomEval α).comp contDiff_snd)

lemma Model.sym_regular (S : Model n m) (P : S.algebra) (d : ℕ) : Regular (S.sym d P) :=
  symbol_regular _ _

theorem poisson_flip (A B : Phase n) : poisson A B = -poisson B A := by
  funext x p
  change _ = -(∑ i, _)
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem poisson_neg (A B : Phase n) : poisson (-A) B = -poisson A B := by
  funext x p
  simp only [poisson, Pi.neg_apply, partialDeriv_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem poisson_neg_right (A B : Phase n) : poisson A (-B) = -poisson A B := by
  rw [poisson_flip, poisson_neg, poisson_flip B A, neg_neg]

theorem poisson_split (s : Block n) (A B : Phase n) :
    poisson A B = bracketOn s A B + bracketOn sᶜ A B := by
  funext x p
  simp only [Pi.add_apply, bracketOn, Finset.sum_add_sum_compl]
  rfl

theorem poisson_kinetic (s : Block n) (A : Phase n) :
    poisson (kinetic s) A = transport s A := by
  funext x p
  simp only [poisson, kinetic, partialDeriv_const, deriv_quad, zero_mul, sub_zero]
  exact dot_part s p (fun i => dx i A x p)

theorem poisson_potential (s : Block n) (A : Phase n) :
    poisson (potential s) A = -shear s A := by
  funext x p
  simp only [poisson, potential, partialDeriv_const, deriv_quad, zero_mul, zero_sub,
    Pi.neg_apply, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (dot_part s x fun i => dp i A x p)

theorem poisson_dilation (s : Block n) : poisson (kinetic Finset.univ) (potential s) = dot s := by
  rw [poisson_kinetic]
  funext x p
  simp only [transport, dx, potential, deriv_quad, mul_comm (p _)]
  exact dot_part s x p

theorem poisson_dot_kinetic (s u : Block n) :
    poisson (dot s) (kinetic u) = fun _ p => -∑ i, part s p i * part u p i := by
  funext x p
  have he : (fun y => dot s y p) = dot s p := funext fun y => dot_flip s y p
  simp only [poisson, kinetic, he, partialDeriv_const, deriv_dot, deriv_quad, mul_zero,
    zero_sub, Finset.sum_neg_distrib]

theorem poisson_total (s : Block n) : poisson (dot s) (kinetic Finset.univ) =
    (-2 : ℝ) • kinetic s := by
  rw [poisson_dot_kinetic]
  funext x p
  simp only [part, Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  change -dot s p p = -2 * quad s p
  rw [dot_self, neg_mul]

theorem poisson_radial (s : Block n) : poisson (dot s) (kinetic s) =
    (-2 : ℝ) • kinetic s := by
  rw [poisson_dot_kinetic]
  funext x p
  rw [dot_part]
  have he : dot s p (part s p) = dot s p p :=
    Finset.sum_congr rfl fun i hi => by rw [part_mem s hi]
  rw [he, dot_self]
  exact (neg_mul (2 : ℝ) (quad s p)).symm

theorem poisson_transverse (s : Block n) : poisson (dot s) (kinetic sᶜ) = 0 := by
  rw [poisson_dot_kinetic]
  funext x p
  rw [dot_part]
  change -dot s p (part sᶜ p) = 0
  rw [show dot s p (part sᶜ p) = 0 from
    Finset.sum_eq_zero fun i hi => by simp [part, hi], neg_zero]

theorem poisson_quadratic (s : Block n) (g : Field n) :
    poisson (dot s) (fun x _ => g x) = fun x _ => radialDeriv s g x := by
  funext x p
  simp only [poisson, partialDeriv_const, deriv_dot, mul_zero, sub_zero]
  exact dot_part s x fun i => partialDeriv i g x

end WeakMitter
