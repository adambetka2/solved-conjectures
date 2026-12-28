module

public import Gromov.CurvedNonlinear.Tools.HorizontalCore

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open MvPolynomial

variable {n q : ℕ} {ι A K L : Type} [Fintype ι] [CommRing A] [Algebra ℚ A]
    [Field K] [CharZero K] [Field L] [CharZero L]

def sectionAt {A : Type} [CommRing A] (N : ι → ι → A) (s : ι → A) (i : ι) :=
  ∑ r, s r * N r i

def subspaceMap {A : Type} [CommRing A] (u : Pol n q →+* A) (N : Fin n → Fin n → A) :
    Symb n q →+* MvPolynomial (Fin n) A :=
  eval₂Hom (C.comp u) (fun i => ∑ r, X r * C (N r i))

variable {p : Pol n q →+* K} {N : Fin n → Fin n → K} {F G : Symb n q}

omit [Algebra ℚ A] in
lemma section_eval (u : Pol n q →+* A) (N : Fin n → Fin n → A) (s : Fin n → A)
    (F : Symb n q) : eval s (subspaceMap u N F) = eval₂Hom u (sectionAt N s) F := by
  rw [subspaceMap,map_eval₂Hom]
  have he : (eval s).comp (C.comp u) = u := by apply RingHom.ext; intro x; simp
  simp only [he,map_sum,map_mul,eval_C,eval_X]
  rfl

lemma subspace_mem : F ∈ RingHom.ker (subspaceMap p N) ↔
    ∀ s, eval₂Hom p (sectionAt N s) F = 0 := by
  let : Infinite K := Infinite.of_injective _ (algebraMap ℚ K).injective
  simp only [RingHom.mem_ker,← section_eval]
  exact ⟨fun h s => by rw [h,map_zero],fun h => MvPolynomial.funext fun s =>
    by rw [h,map_zero]⟩

omit [Algebra ℚ A] in
lemma subspace_map {K : Type} [CommRing K] (u : Pol n q →+* A) (N : Fin n → Fin n → A) (π : A →+* K)
    (F : Symb n q) : MvPolynomial.map π (subspaceMap u N F) =
      subspaceMap (π.comp u) (fun i j => π (N i j)) F := by
  rw [subspaceMap,subspaceMap,map_eval₂Hom]
  have he : (MvPolynomial.map (σ := Fin n) π).comp (C.comp u) = C.comp (π.comp u) := by apply RingHom.ext; intro x; simp
  simp only [he,map_sum,map_mul,map_C,map_X]

lemma plane_tangent (h : F ∈ RingHom.ker (subspaceMap p N)) (s : Fin n → K) (j : Fin n) :
    (∑ i, velocityAt p (sectionAt N s) F i * N j i) = 0 := by
  let : Infinite K := Infinite.of_injective _ (algebraMap ℚ K).injective
  have he : line (sectionAt N s) (N j) (MvPolynomial.map p F) = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro a
    have hh := subspace_mem.mp h (s + Pi.single j a)
    have hz : sectionAt N (s + Pi.single j a) =
        fun i => sectionAt N s i + a * N j i := by
      funext i
      simp [sectionAt,Pi.single_apply,add_mul,Finset.sum_add_distrib,ite_mul]
    rw [hz] at hh
    rw [line_value,eval_map]
    exact hh
  have hz := line_tangent (sectionAt N s) (N j) (MvPolynomial.map p F)
  rw [he,map_zero,Polynomial.eval_zero] at hz
  simp only [pderiv_map,eval_map] at hz
  exact hz.symm

def complementary {A : Type} [CommRing A] (N : Fin n → Fin n → A) (i j : Fin n) :=
  (if i = j then 1 else 0) - N j i

def symmetric (D : Fin n → Derivation ℚ A A) (N : Fin n → Fin n → A) :=
  ∀ i j k, D i (N k j) = D j (N k i)

variable {E : Fin n → Derivation ℚ K K}

lemma plane_projection (h : F ∈ RingHom.ker (subspaceMap p N))
    (s x : Fin n → K) :
    (∑ i, velocityAt p (sectionAt N s) F i *
      ∑ j, complementary N i j * x j) = ∑ i, velocityAt p (sectionAt N s) F i * x i := by
  have hh (i : Fin n) : (∑ j, complementary N i j * x j) =
      x i - ∑ j, N j i * x j := by
    simp [complementary,sub_mul,Finset.sum_sub_distrib,ite_mul]
  simp only [hh,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [sub_eq_self,Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by
    rw [show (∑ i, velocityAt p (sectionAt N s) F i * (N j i * x j)) =
        (∑ i, velocityAt p (sectionAt N s) F i * N j i) * x j by
          simp only [Finset.sum_mul,mul_assoc],plane_tangent h,zero_mul]

lemma plane_derivative (h : F ∈ RingHom.ker (subspaceMap p N))
    (s : Fin n → K) (δ : Derivation ℚ K K) :
    (∑ i, velocityAt p (sectionAt N s) F i * δ (sectionAt N s i)) =
      ∑ i, velocityAt p (sectionAt N s) F i * ∑ r, s r * δ (N r i) := by
  have he (i : Fin n) : δ (sectionAt N s i) =
      (∑ r, s r * δ (N r i)) + ∑ r, N r i * δ (s r) := by
    simp only [sectionAt,map_sum,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib]
  simp only [he,mul_add,Finset.sum_add_distrib,add_eq_left,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by
    simp only [← mul_assoc,← Finset.sum_mul,plane_tangent h,zero_mul]

lemma plane_equation (h : tracked E p (complementary N))
    (hf : F ∈ RingHom.ker (subspaceMap p N))
    (hg : G ∈ RingHom.ker (subspaceMap p N)) (s : Fin n → K) :
    (∑ i, velocityAt p (sectionAt N s) F i *
      eval₂Hom p (sectionAt N s) (dx (horizontal q i) G)) +
    (∑ i, ∑ j, velocityAt p (sectionAt N s) F i *
        (velocityAt p (sectionAt N s) G j * ∑ r, s r * E i (N r j))) = 0 := by
  rw [← plane_projection hf]
  have he (i : Fin n) := direction_chain (D := horizontal q) (p := p) (v := complementary N i)
    (d := E i) (h i) (sectionAt N s) G
  simp only [subspace_mem.mp hg s,map_zero,plane_derivative hg s] at he
  have hh (i : Fin n) (x : Fin n → K) :
      (∑ j, velocityAt p (sectionAt N s) F i * x j) =
      velocityAt p (sectionAt N s) F i * ∑ j, x j := (Finset.mul_sum _ _ _).symm
  simp_rw [hh]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by rw [← mul_add,← he i,mul_zero]

theorem plane_bracket (h : tracked E p (complementary N)) (hs : symmetric E N) :
    Coisotropic.Involutive (RingHom.ker (subspaceMap p N)) := by
  intro F hf G hg
  apply subspace_mem.mpr
  intro s
  have he := plane_equation h hf hg s
  have hd := plane_equation h hg hf s
  have hh : (∑ i, ∑ j, velocityAt p (sectionAt N s) F i *
        (velocityAt p (sectionAt N s) G j * ∑ r, s r * E i (N r j))) =
      ∑ i, ∑ j, velocityAt p (sectionAt N s) G i *
        (velocityAt p (sectionAt N s) F j * ∑ r, s r * E i (N r j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hs j i,mul_left_comm (velocityAt p (sectionAt N s) F j)]
  rw [hh] at he
  simp only [poisson,map_sum,map_sub,map_mul,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (add_right_cancel (he.trans hd.symm))

theorem no_field_plane (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (h : tracked E p (complementary N))
    (hs : symmetric E N) (hm : Contains (RingHom.ker (subspaceMap p N)))
    (hz : ∃ i j, N i j ≠ 0) : False := by
  let J := RingHom.ker (subspaceMap p N)
  have he : baseIdeal J = RingHom.ker p := by
    ext x
    rw [baseIdeal,Ideal.mem_comap,subspace_mem,RingHom.mem_ker]
    simp only [eval₂Hom_C,forall_const]
  have hx : nonzero J := by
    obtain ⟨i,j,hij⟩ := hz
    refine ⟨j,fun hh => hij ?_⟩
    have hh' := subspace_mem.mp hh (Pi.single i 1)
    simpa [sectionAt,Pi.single_apply,ite_mul] using hh'
  have hu := Extension.size hn hq
  have hu' := unbounded hq hu (RingHom.ker_isPrime _) (plane_bracket h hs) hm hx
    (restricts_of hn hq hu (RingHom.ker_isPrime _) ht hm he.le)
  exact hu' (he ▸ no_test_bound _ ht)

variable {u : Pol n q →+* A} {D : Fin n → Derivation ℚ A A}
    {M : Fin n → Fin n → A} {J : Ideal A}

theorem no_plane (hn : 0 < n) (hq : slots n < q) (hJ : J.IsPrime)
    (ht : ¬Ambient.Tests (J.comap u)) (h : tracked D u (complementary M))
    (hs : symmetric D M) (hm : Contains (RingHom.ker (subspaceMap u M)))
    (hz : ∃ i j, M i j ∉ J) : False := by
  obtain ⟨K,hK,π,hπ,_⟩ := fraction_at (core D J) (core_prime hJ)
  have : CharZero K := (RingHom.charZero_iff
    (π.comp (algebraMap ℚ A)).injective).mp inferInstance
  have he (i : Fin n) : ∀ x, π x = 0 → π (D i x) = 0 := by
    intro x hx
    apply RingHom.mem_ker.mp
    rw [hπ]
    exact core_stable i _ (hπ.le (RingHom.mem_ker.mpr hx))
  choose E hE using fun i => Conormal.extend (D i) (he i)
  have ht' : ¬Ambient.Tests (RingHom.ker (π.comp u)) := by
    have hh := tracked_free hJ ht h
    rw [← hπ] at hh
    exact hh
  let N := fun i j => π (M i j)
  have hh : tracked E (π.comp u) (complementary N) := by
    intro i f
    simp only [RingHom.comp_apply,hE,h i f,map_sum,map_mul,complementary,map_sub,N]
    simp [apply_ite π]
  have hs' : symmetric E N := by
    intro i j k
    simp only [N,hE,hs i j k]
  have hm' : Contains (RingHom.ker (subspaceMap (π.comp u) N)) := by
    intro c d hc
    rw [RingHom.mem_ker,← subspace_map,RingHom.mem_ker.mp (hm c d hc),map_zero]
  obtain ⟨i,j,hij⟩ := hz
  exact no_field_plane hn hq ht' hh hs' hm' ⟨i,j,fun hh =>
    hij (core_le (D := D) (hπ.le (RingHom.mem_ker.mpr hh)))⟩

end Gromov.CurvedNonlinear.Characteristic.Simple
end
