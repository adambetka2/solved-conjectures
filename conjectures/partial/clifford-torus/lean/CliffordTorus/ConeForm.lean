module

public import CliffordTorus.NormalRows

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus

open Gromov Gromov.Curved Gromov.Curved.Conormal MvPolynomial Finset

variable {R K : Type} [CommRing R] [Algebra ℚ R] [Field K]
    (D : Axis → Derivation ℚ R R) (p : R →+* K) (e : Slot → K)

def form (a b : Axis → K) : K := ∑ i, ∑ j, a i * b j * e s(i,j)

theorem form_swap (a b : Axis → K) : form e a b = form e b a := by
  unfold form
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Sym2.eq_swap,mul_comm (a j)]

def gradAt (f : R) (i : Axis) := p (D i f)
def traceAt (f : R) := ∑ i, ∑ j, p (D i (D j f)) * e s(i,j)
def cross (f g : R) := form e (gradAt D p f) (gradAt D p g)

theorem cross_swap (x y : R) : cross D p e x y = cross D p e y x := form_swap e _ _

theorem cross_mul (x y z : R) :
    cross D p e x (y*z) = p y * cross D p e x z + p z * cross D p e x y := by
  simp only [cross,form,gradAt,Derivation.leibniz,smul_eq_mul,map_add,map_mul,
    mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem cross_add (x y z : R) :
    cross D p e x (y+z) = cross D p e x y + cross D p e x z := by
  simp only [cross,form,gradAt,map_add,mul_add,add_mul,sum_add_distrib]

theorem cross_sub (x y z : R) :
    cross D p e x (y-z) = cross D p e x y - cross D p e x z := by
  simp only [cross,form,gradAt,map_sub,mul_sub,sub_mul,sum_sub_distrib]

theorem trace_mul (x y : R) : traceAt D p e (x*y) =
    p x * traceAt D p e y + p y * traceAt D p e x + 2 * cross D p e x y := by
  rw [two_mul, cross_swap D p e x y]
  conv_rhs => rhs; rhs; rw [cross_swap]
  simp only [traceAt,cross,form,gradAt,Derivation.leibniz,smul_eq_mul,map_add,map_mul,
    mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem trace_add (x y : R) :
    traceAt D p e (x+y) = traceAt D p e x + traceAt D p e y := by
  simp only [traceAt,map_add,add_mul,sum_add_distrib]

theorem trace_sub (x y : R) :
    traceAt D p e (x-y) = traceAt D p e x - traceAt D p e y := by
  simp only [traceAt,map_sub,sub_mul,sum_sub_distrib]

theorem trace_scale (x y : R) (h : ∀ i, D i x = 0) :
    traceAt D p e (x*y) = p x * traceAt D p e y := by
  rw [trace_mul]
  simp [traceAt,cross,form,gradAt,h]

def sameJet (x y : R) : Prop :=
  p x = p y ∧ (∀ i, p (D i x) = p (D i y)) ∧ ∀ i j, p (D i (D j x)) = p (D i (D j y))

variable {D p} {x y : R}

theorem sameJet.trace (h : sameJet D p x y) : traceAt D p e x = traceAt D p e y := by
  simp only [traceAt,h.2.2]

theorem sameJet.pair (h : sameJet D p x y) (z : R) : cross D p e z x = cross D p e z y := by
  simp only [cross,form,gradAt,h.2.1]

end CliffordTorus
end
