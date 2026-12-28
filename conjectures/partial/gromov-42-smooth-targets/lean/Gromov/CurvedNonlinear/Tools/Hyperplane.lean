module

public import Gromov.Curved.Extension.Tests
public import Gromov.CurvedNonlinear.Remaining.TaylorSupport
public import Gromov.CurvedNonlinear.Tools.SimpleSystem

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open MvPolynomial

variable {ι R K : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]
    [Field K] [CharZero K] {p : R →+* K} {ξ : ι → K}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}

def rayIdeal (p : R →+* K) (ξ : ι → K) :=
  RingHom.ker ((line 0 ξ).comp (MvPolynomial.map p))

omit [Fintype ι] [Algebra ℚ R] [CharZero K] in
lemma ray_prime (p : R →+* K) (ξ : ι → K) : (rayIdeal p ξ).IsPrime :=
  RingHom.ker_isPrime _

omit [Fintype ι] [Algebra ℚ R] in
lemma ray_mem : F ∈ rayIdeal p ξ ↔ ∀ t : K, eval₂Hom p (t • ξ) F = 0 := by
  let : Infinite K := Infinite.of_injective _ (algebraMap ℚ K).injective
  rw [rayIdeal,RingHom.mem_ker,RingHom.comp_apply]
  have h (t : K) : Polynomial.eval t (line 0 ξ (MvPolynomial.map p F)) =
      eval₂Hom p (t • ξ) F := by
    rw [line_value]
    simp only [Pi.zero_apply,zero_add,eval_map]
    rfl
  constructor
  · intro he t; rw [← h,he,Polynomial.eval_zero]
  intro hv
  exact Polynomial.zero_of_eval_zero _ fun t => (h t).trans (hv t)

def velocityAt (p : R →+* K) (ξ : ι → K) (F : MvPolynomial ι R) (i : ι) :=
  eval₂Hom p ξ (pderiv i F)

omit [Algebra ℚ R] in
lemma ray_tangent (h : F ∈ rayIdeal p ξ) (t : K) :
    ∑ i, velocityAt p (t • ξ) F i * ξ i = 0 := by
  let : Infinite K := Infinite.of_injective _ (algebraMap ℚ K).injective
  have he : line (t • ξ) ξ (MvPolynomial.map p F) = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro a
    rw [line_value,eval_map]
    have hh := ray_mem.mp h (t+a)
    rw [add_smul] at hh
    exact hh
  have hz := line_tangent (t • ξ) ξ (MvPolynomial.map p F)
  rw [he,map_zero,Polynomial.eval_zero] at hz
  simp only [pderiv_map,eval_map] at hz
  exact hz.symm

def follows (D : ι → Derivation ℚ R R) (p : R →+* K) (v : ι → K)
    (d : Derivation ℚ K K) :=
  ∀ a, d (p a) = ∑ i, v i * p (D i a)

def integrable (D : ι → Derivation ℚ R R) (p : R →+* K) (ξ : ι → K) :=
  ∀ v w : ι → K, (∑ i, v i * ξ i) = 0 → (∑ i, w i * ξ i) = 0 →
    ∃ d e, follows D p v d ∧ follows D p w e ∧
      (∑ i, w i * d (ξ i)) = ∑ i, v i * e (ξ i)

lemma direction_chain {d : Derivation ℚ K K} {v : ι → K}
    (h : follows D p v d) (η : ι → K) (F : MvPolynomial ι R) :
    d (eval₂Hom p η F) = (∑ i, v i * eval₂Hom p η (dx (D i) F)) +
      ∑ i, velocityAt p η F i * d (η i) := by
  classical
  unfold velocityAt
  induction F using MvPolynomial.induction_on with
  | C a => simp [h a,dx_C]
  | add a b ha hb =>
    simp only [dx_add,map_add,ha,hb,add_mul,mul_add,Finset.sum_add_distrib]
    ring
  | mul_X a i ha =>
    simp only [dx_mul,dx_X,pderiv_X,map_add,map_mul,map_zero,Derivation.leibniz,eval₂Hom_X',ha,
      smul_eq_mul,add_mul,mul_add,Finset.sum_add_distrib]
    simp [Pi.single_apply,ite_mul,mul_ite,Finset.mul_sum]
    simp only [mul_comm,mul_left_comm,add_left_comm]

lemma direction_tangent (hg : G ∈ rayIdeal p ξ) (t : K) {d : Derivation ℚ K K} {v : ι → K}
    (h : follows D p v d) :
    (∑ i, v i * eval₂Hom p (t • ξ) (dx (D i) G)) +
      t * ∑ i, velocityAt p (t • ξ) G i * d (ξ i) = 0 := by
  have he := direction_chain h (t • ξ) G
  have hh (i : ι) : velocityAt p (t • ξ) G i * d ((t • ξ) i) =
      t * (velocityAt p (t • ξ) G i * d (ξ i)) +
      d t * (velocityAt p (t • ξ) G i * ξ i) := by
    rw [Pi.smul_apply,smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  simp only [ray_mem.mp hg t,map_zero,hh,Finset.sum_add_distrib,← Finset.mul_sum,
    ray_tangent hg t,mul_zero,add_zero] at he
  exact he.symm

theorem ray_bracket (h : integrable D p ξ) (hf : F ∈ rayIdeal p ξ) (hg : G ∈ rayIdeal p ξ) :
    poisson D F G ∈ rayIdeal p ξ := by
  apply ray_mem.mpr
  intro t
  obtain ⟨d,e,hd,he,hde⟩ := h _ _ (ray_tangent hf t) (ray_tangent hg t)
  have hg' := direction_tangent hg t hd
  rw [hde] at hg'
  have hf' := direction_tangent hf t he
  simp only [poisson,map_sum,map_sub,map_mul,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (add_right_cancel (hg'.trans hf'.symm))

def frobenius (δ : ι → Derivation ℚ K K) (ξ : ι → K) :=
  ∃ a : ι → K, ∀ i j, δ i (ξ j) - δ j (ξ i) = a i * ξ j - a j * ξ i

def combination (δ : ι → Derivation ℚ K K) (v : ι → K) : Derivation ℚ K K :=
  ∑ i, v i • δ i

lemma combination_apply (δ : ι → Derivation ℚ K K) (v : ι → K) (x : K) :
    combination δ v x = ∑ i, v i * δ i x := by
  let L : Derivation ℚ K K →ₗ[K] K :=
    { toFun := fun d => d x, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  exact map_sum L (fun i => v i • δ i) _

lemma frobenius_integrable {δ : ι → Derivation ℚ K K}
    (hd : ∀ i a, δ i (p a) = p (D i a)) (h : frobenius δ ξ) : integrable D p ξ := by
  obtain ⟨a,ha⟩ := h
  have hc (v : ι → K) : follows D p v (combination δ v) := by
    intro x
    simp only [combination_apply,hd]
  intro v w hv hw
  refine ⟨_,_,hc v,hc w,?_⟩
  have he (v w : ι → K) (hw : (∑ i, w i * ξ i) = 0) :
      ∑ i, w i * combination δ v (ξ i) =
      ∑ i, ∑ j, w i * v j * (δ j (ξ i) - a j * ξ i) := by
    simp only [combination_apply,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
    have hz : (∑ i, ∑ j, w i * v j * (a j * ξ i)) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      rw [← mul_zero (v j*a j),← hw,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hz,sub_zero]
    simp only [mul_assoc]
  rw [he v w hw,he w v hv,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [show δ i (ξ j) - a i * ξ j = δ j (ξ i) - a j * ξ i by linear_combination ha i j,mul_comm (w j)]

section Horizontal

variable {n q : ℕ} {u : Pol n q →+* K} {η : Fin n → K}
    {P : Ideal (Pol n q)}

theorem no_hyperplane (hn : 0 < n) (hq : slots n < q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (hl : RingHom.ker u ≤ P)
    (hb : Bounded (RingHom.ker u)) (hz : η ≠ 0) (hm : Contains (rayIdeal u η)) :
    ¬integrable (horizontal q) u η := by
  intro hi
  have he : baseIdeal (rayIdeal u η) = RingHom.ker u := by
    ext a
    rw [baseIdeal,Ideal.mem_comap,ray_mem,RingHom.mem_ker]
    simp only [eval₂Hom_C,forall_const]
  have hv : Coisotropic.Involutive (rayIdeal u η) := fun _ h _ g => ray_bracket hi h g
  have hx : nonzero (rayIdeal u η) := by
    by_contra h
    apply hz
    funext i
    have hh := ray_mem.mp (show X i ∈ rayIdeal u η from by
      by_contra h'
      exact h ⟨i,h'⟩) 1
    rwa [eval₂Hom_X',one_smul] at hh
  have hu := Extension.size hn hq
  exact unbounded hq hu (ray_prime _ _) hv hm hx
    (restricts_of hn hq hu hp ht hm (he.le.trans hl)) (he ▸ hb)

theorem no_frobenius (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests (RingHom.ker u))
    (hz : η ≠ 0) (hm : Contains (rayIdeal u η)) {δ : Fin n → Derivation ℚ K K}
    (hd : ∀ i a, δ i (u a) = u (horizontal q i a)) :
    ¬frobenius δ η := fun h =>
  no_hyperplane hn hq (RingHom.ker_isPrime _) ht le_rfl (no_test_bound _ ht) hz hm
    (frobenius_integrable hd h)

end Horizontal

end Gromov.CurvedNonlinear.Characteristic.Simple
end
