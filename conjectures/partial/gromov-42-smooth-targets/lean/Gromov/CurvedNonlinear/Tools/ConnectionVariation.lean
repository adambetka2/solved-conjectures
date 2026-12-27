module

public import Gromov.CurvedNonlinear.Remaining.UniformCorrection

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}

abbrev Outside (E : Finset (Address n q)) :=
  {j : Component q × MI q // (Sum.inr j : Address n q) ∉ E}

def variation (E : Finset (Address n q)) (j : Outside E) :
    Derivation ℚ (Pol n q) (Pol n q) :=
  (pderiv (.inr j.val) : Derivation ℝ (Pol n q) (Pol n q)).restrictScalars ℚ

lemma variation_bound (E : Finset (Address n q)) (h : Bounded P) :
    Bounded (core (variation E) P) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun t ht f hf l => ?_⟩
  induction l generalizing f with
  | nil => exact hb _ ht _ (core_le hf)
  | cons j l ih =>
    rw [repeatD,variation,Derivation.restrictScalars_apply,Ambient.diff,pderiv_comm]
    exact ih _ (core_stable j _ hf)

theorem variation_escape (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) (E : Finset (Address n q)) :
    ¬I n q ≤ core (variation E) P := by
  intro hi
  obtain ⟨U,hU,hl⟩ := Ideal.exists_minimalPrimes_le
    (core_le (P := P) (D := variation E))
  have hB : Bounded U := by
    obtain ⟨b,hb⟩ := variation_bound E (no_test_bound P ht)
    refine ⟨b,fun t hg => ?_⟩
    exact minimal_stable hU ((pderiv (.inl t) : Derivation ℝ (Pol n q) (Pol n q)).restrictScalars ℚ)
      (hb t hg)
  have : U.IsPrime := hU.1.1
  obtain ⟨Q,hQ,hQU⟩ := Ideal.exists_minimalPrimes_le (hi.trans hU.1.2)
  have hq' := minimal_unbounded hn hq (Extension.size hn hq) hp ht hQ (hQU.trans hl)
  obtain ⟨K,hK,p,rfl,_⟩ := fraction_at Q hQ.1.1
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  obtain ⟨f,j,δ,hg⟩ := gain E hU.1.1 hB hQU hq'
  let a : Outside E := ⟨j,(hg.2.2.1 _ hg.fresh).1⟩
  exact hg.2.1 (minimal_stable hU (variation E a) (core_stable a) f hg.1)

theorem fresh_multiplier (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) (E : Finset (Address n q)) :
    ∃ c ∈ I n q, ∃ l, repeatD (variation E) l c ∉ P := by
  obtain ⟨c,hc,he⟩ := Set.not_subset.mp (variation_escape hn hq hp ht E)
  exact ⟨c,hc,not_forall.mp (show ¬stays (variation E) P c from he)⟩

end Gromov.CurvedNonlinear.Characteristic
end
