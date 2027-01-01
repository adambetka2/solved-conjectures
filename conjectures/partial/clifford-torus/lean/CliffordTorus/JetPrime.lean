module

public import Gromov.CurvedNonlinear.Tools.PhaseExclusion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Gromov.CurvedNonlinear.Characteristic.Simple
open Ambient Ambient.Graded Degeneration Descent
open MvPolynomial
open scoped Classical

variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]
    {D : ι → Derivation ℚ R R} {P : Ideal R} {J : Ideal (MvPolynomial ι R)}

structure JetPrime (D : ι → Derivation ℚ R R) (P : Ideal R)
    (J : Ideal (MvPolynomial ι R)) : Prop where
  prime : J.IsPrime
  closed : isotropic (phaseD D) Sum.inr Sum.inl J
  below : ∀ f : R, C f ∈ J → f ∈ P
  identities : ∀ f : R, stays D P f → C f ∈ J
  direction : ∃ i, X i ∉ J

theorem JetPrime.horizontal (h : JetPrime D P J) {i : ι} (hi : X i ∈ J)
    {g : MvPolynomial ι R} (hg : g ∈ J) : dx (D i) g ∈ J := by
  have he := h.closed _ hi _ hg
  change (∑ j, (pderiv j (X i) * dx (D j) g - pderiv j g * dx (D j) (X i))) ∈ J at he
  simpa [dx_X, pderiv_X, Pi.single_apply, ite_mul] using he

theorem JetPrime.descend (h : JetPrime D P J) {K : Type} [Field K] [CharZero K]
    (p : MvPolynomial ι R →+* K) (hp : RingHom.ker p = J) {i : ι} (hi : p (X i) = 0) :
    ∃ δ : Derivation ℚ K K, (∀ j, δ (p (X j)) = 0) ∧ ∀ x : R, δ (p (C x)) = p (C (D i x)) := by
  subst J
  obtain ⟨δ, hδ⟩ := Gromov.Curved.Conormal.extend (p := p) (phaseD D (.inl i))
    (fun _ hg => h.horizontal (i := i) hi hg)
  refine ⟨δ, fun j => ?_, fun x => ?_⟩
  · rw [hδ]
    change p (dx (D i) (X j)) = 0
    rw [dx_X, map_zero]
  · rw [hδ]
    exact congrArg p (dx_C _ _)

private theorem stays_phase {G : Ideal (MvPolynomial ι R)}
    (lift : ∀ x ∈ P, C x ∈ G) {f : R} (hf : stays D P f) :
    stays (phaseD D) G (C f) := by
  intro l
  induction l generalizing f with
  | nil => exact lift _ (hf [])
  | cons i l ih =>
    cases i with
    | inl i =>
      change repeatD (phaseD D) l (dx (D i) (C f)) ∈ G
      rw [dx_C]
      exact ih (hf.next i)
    | inr i =>
      change repeatD (phaseD D) l (pderiv i (C f)) ∈ G
      rw [pderiv_C]
      suffices hh : ∀ a : List (ι ⊕ ι), repeatD (phaseD D) a 0 = 0 by
        rw [hh]; exact G.zero_mem
      intro a
      induction a with
      | nil => rfl
      | cons j a ha => rw [repeatD, map_zero, ha]

private theorem contraction {G : Ideal (MvPolynomial ι R)}
    (hd : Commutes D) (hG : G.IsPrime)
    (hm : maximalBracket (phaseD D) Sum.inr Sum.inl J G)
    {g : MvPolynomial ι R} (hg : stays (phaseD D) G g) : g ∈ J := by
  obtain ⟨K,hK,p,rfl,hf⟩ := fraction_at G hG
  have : CharZero K := (RingHom.charZero_iff (p.comp (algebraMap ℚ _)).injective).mp inferInstance
  let _ : DecidableEq (ι ⊕ ι) := Classical.typeDecidableEq _
  have hz : Slice.taylor (phase_commute hd) p g = 0 := by
    ext a
    rw [Slice.coeff_taylor, Slice.iter, RingHom.mem_ker.mp (hg _), zero_div, map_zero]
  rw [← bracket_position (phase_commute hd) hm hf, Ideal.mem_comap]
  erw [hz]
  exact Ideal.zero_mem _

variable {κ σ : Type} [Fintype κ] [Fintype σ] [DecidableEq σ]
    {W : Type} [AddCommGroup W] [Module R W] {L : ι → W →+ W}
    {S : Submodule R W} {U : κ → ι → R} {e : σ → W} {slot : ι → ι → σ}
    {H : κ → ι → ι → R}

theorem jet_prime_of_failure (A : Stack.Equations D L S U H slot e) (hd : Commutes D)
    (hp : P.IsPrime) (hb : Gromov.multipliers S e ≤ P)
    (hlive : ∃ b ∈ Gromov.multipliers S e, ¬ stays D P b) :
    ∃ J : Ideal (MvPolynomial ι R), JetPrime D P J ∧
      ∀ c d : σ → κ → R, (∀ r j, ∑ k, c r k * U k j = 0) → minor U H slot c d ∈ J := by
  obtain ⟨Q,hq,hl⟩ := Ideal.exists_minimalPrimes_le hb
  have hn : ¬ Stable D Q := by
    intro hs
    obtain ⟨b,hb',hn⟩ := hlive
    apply hn
    intro l
    apply hl
    have hu := hq.1.2 hb'
    clear hb' hn
    induction l generalizing b with
    | nil => exact hu
    | cons i l ih => exact ih _ (hs i _ hu)
  unfold Stable at hn
  push Not at hn
  obtain ⟨i,f,hf,hi⟩ := hn
  obtain ⟨K,hK,p,ξ,rfl,hz,_,hv⟩ := Gromov.Curved.Conormal.specialize hp hq.1.1 hl hf hi
  let G := RingHom.ker (eval₂Hom p ξ)
  have he (x : R) : C x ∈ G ↔ x ∈ RingHom.ker p := by
    simp only [G, RingHom.mem_ker, eval₂Hom_C]
  have hcone : Slice.cone D Q ≤ G := fun g hg => hv g hg
  have hc : isotropic (phaseD D) Sum.inr Sum.inl (Slice.cone D Q) :=
    fun _ h _ g => Vanishes.bracket h g hq.1.1 hd
  obtain ⟨Z,hZ,hm⟩ := larger_bracket (Slice.prime _ hq.1.1) hc hcone
  refine ⟨Z, ⟨hm.1, hm.2.1, fun x hx => (he x).mp (hm.2.2.1 hx), ?_, ?_⟩,
    fun c d h => hZ (minor_vanishes A hq c d h)⟩
  · intro x hx
    exact contraction hd (RingHom.ker_isPrime _) hm (stays_phase (fun a => (he a).mpr) hx)
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
    refine ⟨j, fun h => hj ?_⟩
    simpa only [G, RingHom.mem_ker, eval₂Hom_X', Pi.zero_apply] using hm.2.2.1 h

end CliffordTorus
end
