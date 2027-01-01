module

public import CliffordTorus.ConeBracket

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus

open Gromov Gromov.Curved Gromov.Curved.Conormal MvPolynomial Finset

variable {R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
    {D : Axis → Derivation ℚ R R} {P : Ideal R} {J : Ideal (MvPolynomial Axis R)}

omit [CharZero K] in
private theorem angular {a b x y : K} (ha : a^2+b^2 ≠ 0)
    (h : x*a+y*b = 0) (g : -x*b+y*a = 0) : x = 0 ∧ y = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show x * (a^2+b^2) = 0 by linear_combination a*h - b*g)).resolve_right ha
  · apply (mul_eq_zero.mp (show y * (a^2+b^2) = 0 by linear_combination b*h + a*g)).resolve_right ha

theorem JetPrime.separated (h : JetPrime D P J) (q : MvPolynomial Axis R →+* K)
    (hq : RingHom.ker q = J) (p : R →+* K) (hp : ∀ x, q (C x) = p x)
    (a b : Axis → R) (u v : R)
    (da : ∀ i j, p (D i (a j)) = if j = i then -p (b j) else 0)
    (db : ∀ i j, p (D i (b j)) = if j = i then p (a j) else 0)
    (du : ∀ i, p (D i u) = -p (b i)) (dv : ∀ i, p (D i v) = p (a i))
    (hne : ∀ i, p (a i)^2 + p (b i)^2 ≠ 0)
    (hd : Function.Injective fun i => p (a i)^2 + p (b i)^2)
    (hr : p u ^ 2 + p v ^ 2 ≠ 0) :
    Separated (fun i => p u * p (a i) + p v * p (b i)) (fun i => q (X i)) := by
  have axis (k : Axis) (hk : q (X k) = 0) :
      ∃ δ : Derivation ℚ K K, (∀ i, δ (q (X i)) = 0) ∧ ∀ z, δ (p z) = p (D k z) := by
    obtain ⟨δ,h1,h2⟩ := h.descend q hq hk
    exact ⟨δ,h1,by simpa only [hp] using h2⟩
  constructor
  · intro i hi hz
    obtain ⟨δ,_,hδ⟩ := axis i hi
    have hh := congrArg δ hz
    simp only [map_add,Derivation.leibniz,smul_eq_mul,hδ,da,db,du,dv,ite_true,map_zero] at hh
    obtain ⟨hu,hv⟩ := angular (hne i) hz (by linear_combination hh)
    exact hr (by rw [hu,hv]; ring)
  · intro i j k hi hk hij hjk hz
    obtain ⟨δ,hξ,hδ⟩ := axis k hk
    have hik : i ≠ k := fun he => hi (he ▸ hk)
    let A := q (X i)*p (a j)-q (X j)*p (a i)
    let B := q (X i)*p (b j)-q (X j)*p (b i)
    have hA : δ A = 0 := by simp [A,Derivation.leibniz,hξ,hδ,da,hjk,hik]
    have hB : δ B = 0 := by simp [B,Derivation.leibniz,hξ,hδ,db,hjk,hik]
    have h0 : p u*A+p v*B = 0 := by unfold A B; linear_combination hz
    have h1 : -A*p (b k)+B*p (a k) = 0 := by
      have hh := congrArg δ h0
      simp only [map_add,Derivation.leibniz,smul_eq_mul,hA,hB,hδ,du,dv,map_zero] at hh
      linear_combination hh
    have h2 : A*p (a k)+B*p (b k) = 0 := by
      have hh := congrArg δ h1
      simp only [map_add,Derivation.leibniz,smul_eq_mul,map_neg,hA,hB,hδ,da,db,ite_true,map_zero] at hh
      linear_combination -hh
    obtain ⟨ha,hb⟩ := angular (hne k) h2 h1
    have hc := h.rotations q hq p hp a b da db hij ha hb
    have ht : p (a i)*p (a j) + p (b i)*p (b j) ≠ 0 := by
      intro hx
      apply mul_ne_zero hi (hne j)
      dsimp only [A,B] at ha hb
      linear_combination p (a j)*ha + p (b j)*hb + q (X j)*hx
    have he := (mul_eq_zero.mp hc).resolve_right ht
    apply hij
    apply hd
    apply mul_left_cancel₀ (pow_ne_zero 2 hi)
    dsimp only [A,B] at ha hb
    rw [show q (X j) = -q (X i) from eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)] at ha hb
    dsimp only
    linear_combination q (X i)*(p (a i)-p (a j))*ha + q (X i)*(p (b i)-p (b j))*hb

end CliffordTorus
end
