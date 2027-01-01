module

public import CliffordTorus.ConeTrace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus

open Gromov Gromov.Curved Gromov.Curved.Conormal MvPolynomial Finset

variable {R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
    {D : Axis → Derivation ℚ R R} {P : Ideal R} {J : Ideal (MvPolynomial Axis R)}

open scoped Matrix

omit [Algebra ℚ R] [CharZero K] in
theorem normal_stack (U : Fin 7 → Axis → R) (H : Fin 7 → Axis → Axis → R)
    (p : R →+* K) (hf : ∀ i j, p (∑ k, U k i * U k j) = if j = i then 1 else 0)
    (hn : ∀ i j l, p (∑ k, U k i * H k j l) = 0) :
    ∃ T : Matrix (Fin 7) (Fin 7) R, (∀ a j, ∑ k, T a k * U k j = 0) ∧
      ∀ a i j, p (∑ k, T a k * H k i j) = p (H a i j) := by
  let V := Matrix.of U
  let G := Vᵀ * V
  have hg : G.map p = 1 := by
    ext i j
    rw [Matrix.map_apply,Matrix.one_apply]
    change p (∑ k, U k i * U k j) = _
    simp only [hf,eq_comm (a := j)]
  have he : p G.det = 1 := by rw [RingHom.map_det,RingHom.mapMatrix_apply,hg,Matrix.det_one]
  let T := G.det • (1 : Matrix (Fin 7) (Fin 7) R) - V * G.adjugate * Vᵀ
  have ht : T * V = 0 := by
    unfold T
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc (V * G.adjugate),
      Matrix.mul_assoc V,Matrix.adjugate_mul G,Matrix.mul_smul,Matrix.mul_one,sub_self]
  refine ⟨T,fun a j => congrFun (congrFun ht a) j,?_⟩
  intro a i j
  let W := Matrix.of (fun k (_ : Unit) => H k i j)
  have hz : (Vᵀ * W).map p = 0 := by
    ext k t
    exact hn k i j
  have hh : (T * W).map p = W.map p := by
    unfold T
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_assoc (V * G.adjugate)]
    have hu : (V * G.adjugate * (Vᵀ * W)).map p = 0 := by rw [Matrix.map_mul,hz,Matrix.mul_zero]
    ext k t
    have hu' := congrFun (congrFun hu k) t
    simp only [Matrix.map_apply,Matrix.zero_apply] at hu'
    simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      map_sub,map_mul,he,hu',one_mul,sub_zero]
  exact congrFun (congrFun hh a) ()

theorem flat_normal (D : Axis → Derivation ℚ R R) (p : R →+* K) (hc : Commutes D)
    (f : Fin 7 → R)
    (hf : ∀ i j l, p (D i (∑ k, D j (f k) * D l (f k))) = 0) :
    ∀ i j l, p (∑ k, D i (f k) * D j (D l (f k))) = 0 := by
  let g (i j l) := p (∑ k, D i (f k) * D j (D l (f k)))
  have he (i j l) : g i j l + g l j i = 0 := by
    simpa only [map_sum,Derivation.leibniz,smul_eq_mul,sum_add_distrib,map_add,g] using hf j i l
  have hs (i j l) : g i j l = g i l j := by simp only [g,hc j l]
  intro i j l
  change g i j l = 0
  linear_combination (he i j l - he l i j + he j l i + hs l i j + hs j i l + hs i j l) / 2

theorem flat_kernel (D : Axis → Derivation ℚ R R) (hc : Commutes D)
    (f : Fin 7 → R) (q : MvPolynomial Axis R →+* K)
    (p : R →+* K) (hp : ∀ x, q (C x) = p x)
    (hm : ∀ a b : Slot → Fin 7 → R, (∀ l j, ∑ k, a l k * D j (f k) = 0) →
      q (minor (fun k i => D i (f k)) (fun k i j => D i (D j (f k))) Sym2.mk a b) = 0)
    (hf : ∀ i j, p (∑ k, D i (f k) * D j (f k)) = if j = i then 1 else 0)
    (hd : ∀ i j l, p (D i (∑ k, D j (f k) * D l (f k))) = 0) :
    ∃ e : Slot → K, e ≠ 0 ∧ (∀ j, ∑ i, q (X i)*e s(i,j) = 0) ∧
      ∀ a, traceAt D p e (f a) = 0 := by
  let U := fun k i => D i (f k)
  let H := fun k i j => D i (D j (f k))
  obtain ⟨T,ht,he⟩ := normal_stack U H p hf (flat_normal D p hc f hd)
  obtain ⟨e,he',hg,hr⟩ := kernel_rows U H T (fun i k => U k i) ht q hm
  refine ⟨e,he',?_,?_⟩
  · intro j
    have hh := hg j
    simp only [U,hp,hf] at hh
    simpa [ite_mul] using hh
  · intro a
    have hh := hr a
    simp only [hp,he] at hh
    exact hh

end CliffordTorus
end
