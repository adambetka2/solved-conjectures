module

public import Gromov.CurvedNonlinear.Tools.DiscTangent
public import Gromov.CurvedNonlinear.Tools.NormalEuler
public import Gromov.CurvedNonlinear.Tools.TaylorDisc

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open MvPowerSeries IsLocalRing Filter
open scoped Classical Topology

variable {ι K : Type} [NormedField K] [IsUltrametricDist K]
variable {R : Type} [CommRing R] [Algebra ℚ R] [Fintype ι]
    {D : ι → Derivation ℚ R R} {p : R →+* K} {c : disc K}
variable {Q : Ideal R} {b : ι → R} {h : R} {u : R →+* discSeries ι K}
    {L : Type} [Field L] {ψ : discSeries ι K →+* L}

def normalSystem (D : ι → Derivation ℚ R R) (Q : Ideal R) (b : ι → R) (h : R) :=
  (∀ i, b i ∈ Q) ∧ h ∉ Q ∧
  ∀ f ∈ Q, ∀ i, h * D i f - (∑ j, D i (b j) * D j f) ∈ Q

lemma normal_system (D : ι → Derivation ℚ R R) (hQ : Q.IsPrime) :
    ∃ b h, normalSystem D Q b h := by
  obtain ⟨L,hL,r,rfl,hf⟩ := fraction_at Q hQ
  obtain ⟨b,h,hb,hh,he⟩ := projection D r hf
  refine ⟨b,h,hb,hh,fun f hf i => ?_⟩
  rw [RingHom.mem_ker,map_sub,map_sum,map_mul]
  simp only [map_mul,he f hf i,sub_self]

omit [Fintype ι] in
lemma deriv_disc (r : ℚ →+* disc K) :
    ∃ (_ : Algebra ℚ (discSeries ι K)) (E : ι → Derivation ℚ (discSeries ι K) (discSeries ι K)),
      ∀ i f, E i f = discDeriv i f := by
  let _ := ((constDisc ι).comp r).toAlgebra
  let E (i : ι) : Derivation ℚ (discSeries ι K) (discSeries ι K) :=
    { toFun := discDeriv i
      map_add' := discDeriv_add _
      map_smul' := by
        intro a f
        rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def]
        exact discDeriv_scale i (r a) f
      map_one_eq_zero' := by rw [← map_one (constDisc ι)]; exact discDeriv_const i _
      leibniz' := discDeriv_mul _ }
  exact ⟨_,E,fun _ _ => rfl⟩

omit [Fintype ι] in
lemma stable_core_prime {A : Type} [CommRing A] [Algebra ℚ A] (T : ι → Derivation ℚ A A)
    {I : Ideal A} (hI : I.IsPrime) : (core T I).IsPrime := by
  obtain ⟨J,hJ,hJI⟩ := Ideal.exists_minimalPrimes_le (core_le (D := T) (P := I))
  have hs : Stable T J := fun i => minimal_stable hJ _ (core_stable i)
  rw [le_antisymm hJ.1.2 (into_core hJI hs)]
  exact hJ.1.1

def transverseDisc (D : ι → Derivation ℚ R R) (b : ι → R) (h : R)
    (u : R →+* discSeries ι K) (ψ : discSeries ι K →+* L) :=
  ∀ f, ψ f = 0 → ∀ i, ψ (u h) * ψ (discDeriv i f) =
    ∑ j, ψ (u (D i (b j))) * ψ (discDeriv j f)

lemma transverse_velocity (hp : transverseDisc D b h u ψ) (hh : ψ (u h) ≠ 0)
    {v : ι → L} (hv : ∀ j, ∑ i, ψ (u (D i (b j))) * v i = 0) : discTangent ψ v := by
  intro f hf
  apply mul_left_cancel₀ hh
  rw [mul_zero,Finset.mul_sum]
  simp only [← mul_assoc,hp f hf,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp only [mul_right_comm _ (ψ (discDeriv j f)),← Finset.sum_mul,hv,zero_mul]

omit [Fintype ι] [Algebra ℚ R] in
lemma stable_image {A : Type} [CommRing A] [Algebra ℚ A] (T : ι → Derivation ℚ A A)
    (u : R →+* A) (Q : Ideal R) (h : ∀ i f, f ∈ Q → T i (u f) ∈ Q.map u) :
    Stable T (Q.map u) := by
  intro i x hx
  change x ∈ Submodule.span A (u '' (Q : Set R)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨f,hf,rfl⟩ := hx;exact h _ _ hf
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add];exact Ideal.add_mem _ hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hx)

variable [CharZero K] {hd : Commutes D}

set_option maxHeartbeats 600000 in
theorem disc_kernel (hdc : onDisc hd p c u) (hp : ∀ f, p f ∈ disc K)
    (hn : normalSystem D Q b h) (hl : Q ≤ RingHom.ker p) (hh : p h ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (ψ : discSeries ι K →+* L),
      Q ≤ RingHom.ker (ψ.comp u) ∧ ψ (u h) ≠ 0 ∧
      (∀ a, ψ (constDisc ι a) = 0 → a = 0) ∧ transverseDisc D b h u ψ := by
  let r := (p.codRestrict (disc K).toSubring hp).comp (algebraMap ℚ R)
  obtain ⟨hA,E,hE⟩ := deriv_disc (ι := ι) r
  let T (i) := u h • E i - ∑ j, u (D i (b j)) • E j
  have he (f) (i) : T i f = u h * discDeriv i f - ∑ j, u (D i (b j)) * discDeriv j f := by
    let l : Derivation ℚ (discSeries ι K) (discSeries ι K) →+ discSeries ι K :=
      ⟨⟨fun d => d f,rfl⟩,fun _ _ => rfl⟩
    change l (T i) = _
    have hz (a) (k) : l (a • E k) = a * discDeriv k f := by
      change a * E k f = _
      rw [hE]
    simp only [T,map_sub,map_sum,hz]
  let a := (constantCoeff : MvPowerSeries ι K →+* K).comp discFormal
  let J := core T (RingHom.ker a)
  have hj : J.IsPrime := stable_core_prime T (RingHom.ker_isPrime _)
  have hl' : Q.map u ≤ J := by
    apply into_core
    · refine Ideal.map_le_iff_le_comap.mpr fun f hf => ?_
      change constantCoeff (discFormal (u f)) = 0
      rw [hdc.center]; exact hl hf
    apply stable_image
    intro i f hf
    have hu := (Q.map u).mul_mem_left (constDisc ι c)
      (Ideal.mem_map_of_mem u (hn.2.2 f hf i))
    rw [he]
    simp only [hdc.diff,map_sub,map_sum,map_mul,mul_sub,Finset.mul_sum,mul_left_comm _ (constDisc ι c)]
      at hu ⊢
    exact hu
  obtain ⟨F,hF,v,hv,_⟩ := fraction_at J hj
  have : CharZero F := (RingHom.charZero_iff (v.comp (algebraMap ℚ _)).injective).mp inferInstance
  let L := AlgebraicClosure F
  let ψ := (algebraMap F L).comp v
  have hk : RingHom.ker ψ = J := by
    rw [← hv]
    ext x; exact (map_eq_zero_iff _ (algebraMap F L).injective)
  have ha (x) (hx : ψ x = 0) : a x = 0 :=
    core_le (show x ∈ J from hk ▸ (show x ∈ RingHom.ker ψ from hx))
  refine ⟨L,inferInstance,inferInstance,inferInstance,ψ,?_,?_,?_,?_⟩
  · intro f hf
    change u f ∈ RingHom.ker ψ
    rw [hk]
    exact hl' (Ideal.mem_map_of_mem u hf)
  · intro hx;exact hh ((hdc.center h).symm.trans (ha _ hx))
  · intro t ht
    apply Subtype.ext
    have hx := ha _ ht
    rw [show a = _ from rfl,RingHom.comp_apply,discFormal_const,constantCoeff_C] at hx
    exact hx
  intro f hf i
  have hx : ψ (T i f) = 0 := by
    rw [← RingHom.mem_ker,hk]
    exact core_stable i f (by rw [← show RingHom.ker ψ = core T (RingHom.ker a) from hk];exact hf)
  rw [he,map_sub,map_sum,map_mul] at hx
  simp only [map_mul,sub_eq_zero] at hx
  exact hx

end Gromov.CurvedNonlinear.Characteristic.Simple
end
