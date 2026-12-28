module

public import Gromov.CurvedNonlinear.Tools.PowerFraction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open IsLocalRing
open scoped Classical

variable {R A : Type} [CommRing R] [CommRing A] {Q P G : Ideal R} {h : R} {k : ℕ}
    {v : R →+* A} {t : A}

lemma extended_point (ha : approaches Q P G v t) (hb : clears (v h) t k) :
    ∃ (L : Type) (_ : CommRing L) (u : R →+* L) (s : L), approaches Q P G u s ∧
      s ∈ nonZeroDivisors L ∧ u h ∣ s^k := by
  obtain ⟨L,hL,r,hr,hd,he⟩ := power_extension hb
  obtain ⟨a,ha',ha''⟩ := ha.extra
  refine ⟨L,hL,r.comp v,r t,⟨?_,fun x hx => map_dvd r (ha.small x hx),
    ⟨a,ha',map_dvd r ha''⟩,fun x hx => ha.outside x (he _ hx)⟩,hr,hd⟩
  intro x hx
  rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp (ha.kernel hx),map_zero]

theorem approach_value (hG : G.IsPrime) (ha : approaches Q P G v t)
    (hb : clears (v h) t k) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (V : ValuationSubring K) (a : R →+* V) (s : V),
      approaches Q P G a s ∧ s ≠ 0 ∧ s ∈ maximalIdeal V ∧ a h ∣ s^k ∧
        ∀ x, x ∉ G → IsUnit (a x) := by
  obtain ⟨L,hL,u,s,hu,hs,hk⟩ := extended_point ha hb
  obtain ⟨Y,hY,hyp,hyg⟩ := Ideal.exists_ideal_comap_le_prime G (Ideal.span {s}) (f := u)
    (fun x hx => hu.outside x (Ideal.mem_span_singleton.mp hx))
  obtain ⟨Z,hZ,hz⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal L) ≤ Y)
  obtain ⟨F,hF,p,hp,_⟩ := fraction_at Z hZ.1.1
  let K := AlgebraicClosure F
  let j := (algebraMap F K).comp p
  have hj : RingHom.ker j = Z := by
    rw [← hp]
    ext x; exact map_eq_zero_iff _ (algebraMap F K).injective
  obtain ⟨V,b,he,hr⟩ := dominate hyp hz j hj
  have hsmall : b s ∈ maximalIdeal V := by
    rw [← residue_eq_zero_iff,← RingHom.comp_apply,← RingHom.mem_ker,hr]
    exact hY (Ideal.subset_span (by simp))
  have hunit (x) (hx : x ∉ G) : IsUnit (b (u x)) := by
    by_contra hn
    have hm : b (u x) ∈ maximalIdeal V := hn
    rw [← residue_eq_zero_iff,← RingHom.comp_apply,← RingHom.mem_ker,hr] at hm
    exact hx (hyg hm)
  obtain ⟨x,hx,hx'⟩ := hu.extra
  refine ⟨K,inferInstance,inferInstance,V,b.comp u,b s,⟨?_,fun a ha => map_dvd b (hu.small a ha),
    ⟨x,hx,map_dvd b hx'⟩,?_⟩,?_,hsmall,?_,hunit⟩
  · intro y hy
    rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp (hu.kernel hy),map_zero]
  · intro y hy
    by_contra hn
    exact hsmall (isUnit_of_dvd_unit hy (hunit y hn))
  · intro hv
    have hz' : s ∈ Z := by
      rw [← hj,← he,RingHom.mem_ker,RingHom.comp_apply,hv,map_zero]
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hz' hZ hs
  rw [← map_pow]
  exact map_dvd b hk

end Gromov.CurvedNonlinear.Characteristic.Simple
end
