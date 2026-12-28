module

public import Gromov.CurvedNonlinear.Tools.ProjectiveSolution

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open scoped TensorProduct

variable {A B K : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    [Field K] [CharZero K]

abbrev Joined (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] :=
  A ⊗[ℚ] B

def leftBase (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] :
    A →+* Joined A B :=
  (Algebra.TensorProduct.includeLeft (S := ℚ)).toRingHom

def rightBase (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] :
    B →+* Joined A B :=
  Algebra.TensorProduct.includeRight.toRingHom

def rationalMap (p : A →+* K) : A →ₐ[ℚ] K :=
  { p with
    commutes' := fun c => DFunLike.congr_fun
      (RingHom.ext_rat (p.comp (algebraMap ℚ A)) (algebraMap ℚ K)) c }

def joinAt (p : A →+* K) (r : B →+* K) : Joined A B →+* K :=
  (Algebra.TensorProduct.lift (rationalMap p) (rationalMap r) (fun _ _ => Commute.all _ _)).toRingHom

lemma join_left (p : A →+* K) (r : B →+* K) (x : A) :
    joinAt p r (leftBase A B x) = p x := by
  change Algebra.TensorProduct.lift (rationalMap p) (rationalMap r)
    (fun _ _ => Commute.all _ _) (x ⊗ₜ[ℚ] (1 : B)) = _
  rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
  rfl

lemma join_right (p : A →+* K) (r : B →+* K) (x : B) :
    joinAt p r (rightBase A B x) = r x := by
  change Algebra.TensorProduct.lift (rationalMap p) (rationalMap r)
    (fun _ _ => Commute.all _ _) ((1 : A) ⊗ₜ[ℚ] x) = _
  rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  rfl

def pureDerivation (T : Joined A B →ₗ[ℚ] Joined A B) (ho : T 1 = 0)
    (h : ∀ (a c : A) (b d : B), T ((a ⊗ₜ[ℚ] b) * (c ⊗ₜ[ℚ] d)) =
      (a ⊗ₜ[ℚ] b) * T (c ⊗ₜ[ℚ] d) + (c ⊗ₜ[ℚ] d) * T (a ⊗ₜ[ℚ] b)) :
    Derivation ℚ (Joined A B) (Joined A B) where
  toLinearMap := T
  map_one_eq_zero' := ho
  leibniz' := by
    intro x y
    simp only [smul_eq_mul]
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => rw [add_mul,map_add,hx,hz,map_add,add_mul,mul_add]; abel
    | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => rw [mul_add,map_add,hy,hz,map_add,add_mul,mul_add]; abel
      | tmul c d => exact h a c b d

def liftLeft (B : Type) [CommRing B] [Algebra ℚ B] (d : Derivation ℚ A A) :
    Derivation ℚ (Joined A B) (Joined A B) :=
  pureDerivation (d.toLinearMap.rTensor B)
    (by rw [Algebra.TensorProduct.one_def]; simp)
    (by
      intro a c b e
      simp only [Algebra.TensorProduct.tmul_mul_tmul,LinearMap.rTensor_tmul,
        Derivation.coeFn_coe,Derivation.leibniz,smul_eq_mul,TensorProduct.add_tmul]
      rw [mul_comm e b])

def liftRight (A : Type) [CommRing A] [Algebra ℚ A] (d : Derivation ℚ B B) :
    Derivation ℚ (Joined A B) (Joined A B) :=
  pureDerivation (d.toLinearMap.lTensor A)
    (by rw [Algebra.TensorProduct.one_def]; simp)
    (by
      intro a c b e
      simp only [Algebra.TensorProduct.tmul_mul_tmul,LinearMap.lTensor_tmul,
        Derivation.coeFn_coe,Derivation.leibniz,smul_eq_mul,TensorProduct.tmul_add]
      rw [mul_comm c a])

lemma left_on_left (d : Derivation ℚ A A) (x : A) :
    liftLeft B d (leftBase A B x) = leftBase A B (d x) := rfl

lemma right_on_right (d : Derivation ℚ B B) (x : B) :
    liftRight A d (rightBase A B x) = rightBase A B (d x) := rfl

lemma left_on_right (d : Derivation ℚ A A) (x : B) :
    liftLeft B d (rightBase A B x) = 0 := by
  change d 1 ⊗ₜ[ℚ] x = 0
  rw [Derivation.map_one_eq_zero,TensorProduct.zero_tmul]

lemma right_on_left (d : Derivation ℚ B B) (x : A) :
    liftRight A d (leftBase A B x) = 0 := by
  change x ⊗ₜ[ℚ] d 1 = 0
  rw [Derivation.map_one_eq_zero,TensorProduct.tmul_zero]

variable {n q m : ℕ} {u : Pol n q →+* A}
    {D : Fin m → Derivation ℚ A A} {w : Fin m → Fin n → A}

def pairedShift (D : Fin m → Derivation ℚ A A) (w : Fin m → Fin n → A)
    (E : Fin n → Derivation ℚ B B) (j : Fin m) :
    Derivation ℚ (Joined A B) (Joined A B) :=
  liftLeft B (D j) + combinationBase j
where
  combinationBase (j : Fin m) := ∑ i, leftBase A B (w j i) • liftRight A (E i)

lemma paired_apply (E : Fin n → Derivation ℚ B B) (j : Fin m) (x : Joined A B) :
    pairedShift D w E j x = liftLeft B (D j) x +
      ∑ i, leftBase A B (w j i) * liftRight A (E i) x := by
  let L : Derivation ℚ (Joined A B) (Joined A B) →ₗ[Joined A B] Joined A B :=
    { toFun := fun d => d x, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  exact congrArg (liftLeft B (D j) x + ·)
    (map_sum L (fun i => leftBase A B (w j i) • liftRight A (E i)) _)

lemma paired_left (E : Fin n → Derivation ℚ B B) (j : Fin m) (x : A) :
    pairedShift D w E j (leftBase A B x) = leftBase A B (D j x) := by
  simp only [paired_apply,left_on_left,right_on_left,mul_zero,Finset.sum_const_zero,add_zero]

lemma paired_right (E : Fin n → Derivation ℚ B B) (j : Fin m) (x : B) :
    pairedShift D w E j (rightBase A B x) =
      ∑ i, leftBase A B (w j i) * rightBase A B (E i x) := by
  simp only [paired_apply,left_on_right,right_on_right,zero_add]

lemma paired_core (E : Fin n → Derivation ℚ B B) (w : Fin m → Fin n → A)
    (p : A →+* K) (r : B →+* K) :
    (core (pairedShift D w E) (RingHom.ker (joinAt p r))).comap (leftBase A B) =
      core D (RingHom.ker p) := by
  have he (l : List (Fin m)) (x : A) :
      repeatD (pairedShift D w E) l (leftBase A B x) = leftBase A B (repeatD D l x) := by
    induction l generalizing x with
    | nil => rfl
    | cons i l ih => rw [repeatD,paired_left,ih,repeatD]
  ext x
  change (∀ l, joinAt p r (repeatD (pairedShift D w E) l (leftBase A B x)) = 0) ↔
    (∀ l, p (repeatD D l x) = 0)
  simp only [he,join_left]

def tracked (D : Fin m → Derivation ℚ A A) (u : Pol n q →+* A)
    (w : Fin m → Fin n → A) :=
  ∀ j f, D j (u f) = ∑ i, w j i * u (horizontal q i f)

lemma transport_equal (p : A →+* K) (h : tracked D u w) (f : Pol n q) :
    leftBase A (coeffRing n K) (u f) - rightBase A (coeffRing n K) (expand (p.comp u) f) ∈
      core (pairedShift D w shift) (RingHom.ker (joinAt p MvPowerSeries.constantCoeff)) := by
  let T (g : Pol n q) :=
    leftBase A (coeffRing n K) (u g) - rightBase A (coeffRing n K) (expand (p.comp u) g)
  let J := Ideal.span (Set.range T)
  have hl : J ≤ RingHom.ker (joinAt p MvPowerSeries.constantCoeff) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change joinAt p MvPowerSeries.constantCoeff (T g) = 0
    unfold T
    rw [map_sub,join_left,join_right,expand,Slice.pull,Slice.base_const,
      RingHom.comp_apply,sub_self]
  have hs : Stable (pairedShift D w shift) J := by
    intro j x hx
    unfold J Ideal.span at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      have hh : pairedShift D w shift j (T g) =
          ∑ i, leftBase A (coeffRing n K) (w j i) * T (horizontal q i g) := by
        simp only [T,map_sub,paired_left,paired_right,h j g,map_sum,map_mul,shift_expand,
          mul_sub,Finset.sum_sub_distrib]
      rw [hh]
      exact J.sum_mem fun i _ => J.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self _))
    | zero => rw [map_zero]; exact J.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact J.add_mem hx hy
    | smul a x hx ih =>
      rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact J.add_mem (J.mul_mem_left _ ih) (J.mul_mem_right _ hx)
  exact into_core hl hs (Ideal.subset_span (Set.mem_range_self f))

set_option maxHeartbeats 600000 in
theorem tracked_position (p : A →+* K) (h : tracked D u w) :
    ∃ (L : Type) (_ : Field L) (r : coeffRing n K →+* L),
      (core D (RingHom.ker p)).comap u = RingHom.ker (r.comp (expand (p.comp u))) := by
  let B := coeffRing n K
  let t : B →+* K := MvPowerSeries.constantCoeff
  let J := core (pairedShift D w shift) (RingHom.ker (joinAt p t))
  obtain ⟨L,hL,r,hr,_⟩ := fraction_at J (core_prime (RingHom.ker_isPrime _))
  refine ⟨L,hL,r.comp (rightBase A B),?_⟩
  ext f
  have he := transport_equal p h f
  change _ ∈ J at he
  rw [← hr,RingHom.mem_ker,map_sub,sub_eq_zero] at he
  have hh : core D (RingHom.ker p) = (RingHom.ker r).comap (leftBase A B) := by
    rw [hr]
    exact (paired_core (D := D) (shift (K := K)) w p t).symm
  rw [hh,Ideal.mem_comap,Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker,
    RingHom.comp_apply,RingHom.comp_apply,he]

theorem tracked_free {J : Ideal A} (hJ : J.IsPrime) (ht : ¬Ambient.Tests (J.comap u))
    (h : tracked D u w) : ¬Ambient.Tests ((core D J).comap u) := by
  obtain ⟨K,hK,p,rfl,_⟩ := fraction_at J hJ
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ A)).injective).mp inferInstance
  obtain ⟨L,hL,r,hr⟩ := tracked_position p h
  have hh : ¬Ambient.Tests (RingHom.ker (p.comp u)) := ht
  rw [hr]
  rcases position_cases (no_test_bound _ hh) r with he|he
  · rw [he]; exact hh
  exact he

end Gromov.CurvedNonlinear.Characteristic.Simple
end
