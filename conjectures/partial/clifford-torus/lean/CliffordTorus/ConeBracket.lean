module

public import CliffordTorus.MovingDirection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus

open Gromov Gromov.Curved Gromov.Curved.Conormal MvPolynomial Finset

variable {R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
    {D : Axis → Derivation ℚ R R} {P : Ideal R} {J : Ideal (MvPolynomial Axis R)}

omit [CharZero K] in
theorem JetPrime.rotations (h : JetPrime D P J) (q : MvPolynomial Axis R →+* K)
    (hq : RingHom.ker q = J) (p : R →+* K) (hp : ∀ x, q (C x) = p x)
    (a b : Axis → R)
    (da : ∀ i j, p (D i (a j)) = if j = i then -p (b j) else 0)
    (db : ∀ i j, p (D i (b j)) = if j = i then p (a j) else 0)
    {i j : Axis} (hij : i ≠ j)
    (ha : q (X i)*p (a j) - q (X j)*p (a i) = 0)
    (hb : q (X i)*p (b j) - q (X j)*p (b i) = 0) :
    (q (X i)+q (X j)) * (p (a i)*p (a j) + p (b i)*p (b j)) = 0 := by
  let f (z : Axis → R) : MvPolynomial Axis R := X i*C (z j) - X j*C (z i)
  have he (z) : q (f z) = q (X i)*p (z j) - q (X j)*p (z i) := by
    simp only [f,map_sub,map_mul,hp]
  have hu := h.closed _ (show f a ∈ J by rw [← hq,RingHom.mem_ker,he,ha]) _
    (show f b ∈ J by rw [← hq,RingHom.mem_ker,he,hb])
  change ∑ k, (pderiv k (f a) * dx (D k) (f b) - pderiv k (f b) * dx (D k) (f a)) ∈ J at hu
  rw [← hq,RingHom.mem_ker,map_sum] at hu
  have hd (z : Axis → R) (k) : q (pderiv k (f z)) =
      (if k = i then p (z j) else 0) - (if k = j then p (z i) else 0) := by
    simp [f,Derivation.leibniz, pderiv_X,Pi.single_apply,hp,apply_ite q,eq_comm]
  have hx (z : Axis → R) (k) :
      q (dx (D k) (f z)) = q (X i)*p (D k (z j)) - q (X j)*p (D k (z i)) := by
    have hs (g u : MvPolynomial Axis R) : dx (D k) (g-u) = dx (D k) g - dx (D k) u :=
      map_sub (Slice.lift (D k)) g u
    simp [f,hs,dx_mul,dx_X,dx_C,hp]
  simp only [map_sub,map_mul,hd,hx,sub_mul,sum_sub_distrib,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true,da,db,hij,Ne.symm hij,ite_false] at hu
  linear_combination -hu

end CliffordTorus
end
