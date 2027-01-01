module

public import CliffordTorus.ConeForm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus

open Gromov Gromov.Curved Gromov.Curved.Conormal MvPolynomial Finset

variable {K : Type} [Field K] [CharZero K]

private theorem cone_algebra {u v r f g a b c h x y m n l w : K}
    (hn : r ≠ 0) (hr : r*r = u*u+v*v) (hf : r*f = u*u-v*v) (hg : r*g = u*v)
    (hu : r*m = u*a+v*b) (hv : r*n = u*b+v*c)
    (hF : r*l + f*h = 2*u*m-2*v*n) (hG : r*w+g*h = u*n+v*m)
    (hr' : h = u*x+v*y+a+c)
    (hf' : l = u*x-v*y+a-c) (hg' : 2*w = u*y+v*x+2*b) :
    x = 0 ∧ y = 0 ∧ a+c-h = 0 := by
  let S := a+c-h
  have he : r^2*(u*x-v*y) = (u^2-v^2)*S := by
    unfold S
    linear_combination -r^2*hf' + r*hF - h*hf + 2*u*hu - 2*v*hv - (a-c)*hr
  have hj : r^2*(u*y+v*x) = 2*u*v*S := by
    unfold S
    linear_combination -r^2*hg' + 2*r*hG - 2*h*hg + 2*u*hv + 2*v*hu - 2*b*hr
  have hx : r^2*x = u*S := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination u*he + v*hj + (r^2*x-u*S)*hr
  have hy : r^2*y = v*S := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination u*hj - v*he + (r^2*y-v*S)*hr
  have hs : S = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := K)) (pow_ne_zero 2 hn))
    unfold S at *
    linear_combination -r^2*hr' - u*hx - v*hy + (a+c-h)*hr
  rw [hs,mul_zero] at hx hy
  exact ⟨(mul_eq_zero.mp hx).resolve_left (pow_ne_zero 2 hn),
    (mul_eq_zero.mp hy).resolve_left (pow_ne_zero 2 hn),hs⟩

variable {R : Type} [CommRing R] [Algebra ℚ R] {D : Axis → Derivation ℚ R R}
    {p : R →+* K} {e : Slot → K}

theorem cone_trace {u v r f g : R} (hn : p r ≠ 0)
    (hr : sameJet D p (r*r) (u*u+v*v)) (hf : sameJet D p (r*f) (u*u-v*v))
    (hg : sameJet D p (r*g) (u*v))
    (hr0 : traceAt D p e r = 0) (hf0 : traceAt D p e f = 0) (hg0 : traceAt D p e g = 0) :
    traceAt D p e u = 0 ∧ traceAt D p e v = 0 ∧
      cross D p e u u + cross D p e v v - cross D p e r r = 0 := by
  have hr' := hr.1
  have hf' := hf.1
  have hg' := hg.1
  simp only [map_mul,map_add,map_sub] at hr' hf' hg'
  have hu := hr.pair e u
  have hv := hr.pair e v
  have hF := hf.pair e r
  have hG := hg.pair e r
  have h1 := hr.trace e
  have h2 := hf.trace e
  have h3 := hg.trace e
  simp only [cross_add,cross_sub,cross_mul,cross_swap D p e v u,
    cross_swap D p e u r,cross_swap D p e v r] at hu hv hF hG
  simp only [trace_add,trace_sub,trace_mul,hr0,hf0,hg0] at h1 h2 h3
  exact cone_algebra (b := cross D p e u v) (m := cross D p e r u) (n := cross D p e r v)
    (l := cross D p e r f) (w := cross D p e r g) hn hr' hf' hg'
    (by linear_combination hu / 2) (by linear_combination hv / 2)
    (by linear_combination hF) hG (by linear_combination h1 / 2)
    (by linear_combination h2 / 2) (by linear_combination h3)

theorem cone_form {u v r : R} {a b : Axis → R}
    (hr : sameJet D p (r*r) (u*u+v*v))
    (du : ∀ i, p (D i u) = -p (b i)) (dv : ∀ i, p (D i v) = p (a i))
    (he : cross D p e u u + cross D p e v v - cross D p e r r = 0) :
    form e (fun i => p u * p (a i) + p v * p (b i))
      (fun i => p u * p (a i) + p v * p (b i)) = 0 := by
  have hh (i) : p r * p (D i r) = p v * p (a i) - p u * p (b i) := by
    have hu := hr.2.1 i
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,du,dv] at hu
    linear_combination hu / 2
  have hr' := hr.1
  simp only [map_mul,map_add] at hr'
  rw [← mul_zero (p r ^ 2),← he]
  simp only [cross,form,gradAt,mul_sub,mul_add,mul_sum,← sum_add_distrib,← sum_sub_distrib,
    du,dv]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  linear_combination e s(i,j) * (p r * p (D j r) * hh i +
    (p v * p (a i) - p u * p (b i))*hh j -
    (p (b i)*p (b j)+p (a i)*p (a j))*hr')

end CliffordTorus
end
