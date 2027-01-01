module

public import CliffordTorus.NormalRows

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus

open Gromov Gromov.Curved Gromov.Curved.Conormal MvPolynomial Finset

variable {R : Type} [CommRing R] [Algebra ℚ R]
    {D : Axis → Derivation ℚ R R} {P : Ideal R}
    {U : Fin 7 → Axis → R} {H : Fin 7 → Axis → Axis → R}

structure FlatFrame (D : Axis → Derivation ℚ R R) (P : Ideal R)
    (U : Fin 7 → Axis → R) (H : Fin 7 → Axis → Axis → R) where
  u : Coefficients
  t : R
  den : R
  scale : R
  s : Axis → R
  c : Axis → R
  normal : Normal → Fin 7 → R
  degrees : Function.Injective fun i => (u i).natDegree
  nonzero : ∀ i, u i ≠ 0
  regular : den ∉ P
  bent : scale ∉ P
  unit : ∀ i, Polynomial.aeval t (u (i,false)) ∉ P
  circle : ∀ i, stays D P (s i ^ 2 + c i ^ 2 - 1)
  implicitEq : ∀ i, stays D P (den * D i t - -tangent u t s c i)
  sine : ∀ i j, stays D P (D i (s j) - if j = i then c j else 0)
  cosine : ∀ i j, stays D P (D i (c j) - if j = i then -s j else 0)
  orthogonal : ∀ r j, stays D P (∑ k, normal r k * U k j)
  flat : ∀ j l, stays D P ((∑ k, U k j * U k l) - if l = j then 1 else 0)
  radial : ∀ a i j, stays D P ((∑ k, normal (some a) k * H k i j) -
    if i = a ∧ j = a then 1 else 0)
  bending : ∀ i j, stays D P ((∑ k, normal none k * H k i j) -
    scale * (tangent u t s c i * tangent u t s c j))

open scoped Matrix

omit [Algebra ℚ R] in
theorem correct_normals {K : Type} [Field K] (p : R →+* K)
    (V : Matrix (Fin 7) Axis R) (B : Matrix Normal (Fin 7) R)
    (hV : (Vᵀ * V).map p = 1) (hB : (B * V).map p = 0) :
    ∃ T : Matrix Normal (Fin 7) R, T * V = 0 ∧ T.map p = B.map p := by
  let G := Vᵀ * V
  have he : p G.det = 1 := by rw [RingHom.map_det, RingHom.mapMatrix_apply, hV, Matrix.det_one]
  let Z := G.adjugate * Vᵀ
  have hz : Z * V = G.det • (1 : Matrix Axis Axis R) := by
    rw [show Z = G.adjugate * Vᵀ from rfl,Matrix.mul_assoc]
    exact Matrix.adjugate_mul G
  refine ⟨G.det • B - B * V * Z, ?_, ?_⟩
  · rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc (B * V),hz,Matrix.mul_smul,
      Matrix.mul_one,sub_self]
  · have hh : (B * V * Z).map p = 0 := by rw [Matrix.map_mul,hB,Matrix.zero_mul]
    ext i j
    have hu : p ((B * V * Z) i j) = 0 := congrFun (congrFun hh i) j
    simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      map_sub,map_mul,he,hu,one_mul,sub_zero]

theorem frame_exclusion (F : FlatFrame D P U H)
    {J : Ideal (MvPolynomial Axis R)} (hJ : JetPrime D P J)
    (hm : ∀ a b : Slot → Fin 7 → R, (∀ l j, ∑ k, a l k * U k j = 0) →
      minor U H Sym2.mk a b ∈ J) : False := by
  obtain ⟨K,hK,q,hq,_⟩ := fraction_at J hJ.prime
  have : CharZero K := (RingHom.charZero_iff (q.comp (algebraMap ℚ _)).injective).mp inferInstance
  let v := q.comp (C : R →+* MvPolynomial Axis R)
  let p : R →ₐ[ℚ] K := { v with
    commutes' := fun c => DFunLike.congr_fun
      (RingHom.ext_rat (v.comp (algebraMap ℚ R)) (algebraMap ℚ K)) c }
  let ξ (i : Axis) := q (X i)
  have he {x y : R} (h : stays D P (x - y)) : p x = p y := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact RingHom.mem_ker.mp (show C (x-y) ∈ RingHom.ker q by
      rw [hq]; exact hJ.identities _ h)
  have hn {x : R} (h : x ∉ P) : p x ≠ 0 := by
    intro hz
    exact h (hJ.below _ (hq ▸ (show C x ∈ RingHom.ker q from hz)))
  have ht (i : Axis) : p (tangent F.u F.t F.s F.c i) =
      tangent F.u (p F.t) (p ∘ F.s) (p ∘ F.c) i := by
    simp only [tangent, Function.comp_apply, map_sub, map_mul, Polynomial.aeval_algHom_apply]
  have hξ : ξ ≠ 0 := by
    obtain ⟨i,hi⟩ := hJ.direction
    exact fun hz => hi (hq ▸ (show X i ∈ RingHom.ker q from congrFun hz i))
  have hmove : MovingDirection F.u (p F.t) (p F.den) (p ∘ F.s) (p ∘ F.c) ξ := by
    refine ⟨F.degrees,F.nonzero,hn F.regular,?_,?_,?_⟩
    · intro i
      rw [Polynomial.aeval_algHom_apply]
      exact hn (F.unit i)
    · intro i
      simpa only [map_add, map_pow, map_one, Function.comp_apply] using he (F.circle i)
    · intro i hi
      obtain ⟨δ,hfix,hbase⟩ := hJ.descend q hq (i := i) hi
      have hh (x : R) : δ (p x) = p (D i x) := hbase x
      refine ⟨δ,hfix,?_,?_,?_⟩
      · rw [hh, ← map_mul, he (F.implicitEq i), map_neg, ht]
      · intro j
        simp only [Function.comp_apply, hh, he (F.sine i j), apply_ite p, map_zero]
      · intro j
        simp only [Function.comp_apply, hh, he (F.cosine i j), apply_ite p, map_neg, map_zero]
  let V := Matrix.of U
  let B := Matrix.of F.normal
  have hV : (Vᵀ * V).map v = 1 := by
    ext i j
    change p (∑ k, U k i * U k j) = (1 : Matrix Axis Axis K) i j
    rw [he (F.flat i j), Matrix.one_apply]
    by_cases h : j = i <;> simp [h, Ne.symm]
  have hB : (B * V).map v = 0 := by
    ext r j
    exact RingHom.mem_ker.mp (show C (∑ k, F.normal r k * U k j) ∈ RingHom.ker q by
      rw [hq]; exact hJ.identities _ (F.orthogonal r j))
  obtain ⟨T,hT,hmap⟩ := correct_normals v V B hV hB
  have hnormal (r j) : ∑ k, T r k * U k j = 0 := congrFun (congrFun hT r) j
  have ht' (r k) : p (T r k) = p (F.normal r k) := congrFun (congrFun hmap r) k
  obtain ⟨b,hb,hg,hr'⟩ := kernel_rows U H T (fun i k => U k i) hnormal q
    (fun a b ha => RingHom.mem_ker.mp (by rw [hq]; exact hm a b ha))
  have hr (r) : ∑ i, ∑ j, p (∑ k, F.normal r k * H k i j) * b s(i,j) = 0 := by
    have hh := hr' r
    change ∑ i, ∑ j, p (∑ k, T r k * H k i j) * b s(i,j) = 0 at hh
    simpa only [map_sum,map_mul,ht'] using hh
  apply hb
  apply hmove.separated.no_matrix hξ
  · intro a
    have hh := hr (some a)
    change ∑ i, ∑ j, p (∑ k, F.normal (some a) k * H k i j) * b s(i,j) = 0 at hh
    simpa [he (F.radial a _ _), apply_ite p, ite_mul, ite_and] using hh
  · intro j
    have hh := hg j
    change ∑ i, ξ i * (∑ l, p (∑ k, U k j * U k l) * b s(i,l)) = 0 at hh
    simpa [he (F.flat j _), apply_ite p, ite_mul] using hh
  · have hh := hr none
    change ∑ i, ∑ j, p (∑ k, F.normal none k * H k i j) * b s(i,j) = 0 at hh
    have hw (i j) := (he (F.bending i j)).trans (map_mul p _ _)
    simp only [hw, map_mul, ht, mul_assoc, ← mul_sum] at hh
    simpa only [mul_assoc, mul_sum] using (mul_eq_zero.mp hh).resolve_left (hn F.bent)

theorem flat_multiplier {W : Type} [AddCommGroup W] [Module R W] {L : Axis → W →+ W}
    {S : Submodule R W} {e : Slot → W}
    (A : Stack.Equations D L S U H Sym2.mk e) (hd : Commutes D)
    (hp : P.IsPrime) (F : FlatFrame D P U H)
    (hlive : ∃ b ∈ Gromov.multipliers S e, ¬ stays D P b) :
    ∃ b ∈ Gromov.multipliers S e, b ∉ P := by
  by_contra! h
  obtain ⟨J,hJ,hm⟩ := jet_prime_of_failure A hd hp (fun _ hx => h _ hx) hlive
  exact frame_exclusion F hJ hm

end CliffordTorus
end
