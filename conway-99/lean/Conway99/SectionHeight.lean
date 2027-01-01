module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import Conway99.ModularRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix MvPolynomial

variable {K : Type*} [Field K] {σ τ ι κ ν : Type}

section Heights

variable {R : Type*} [CommRing R] {I P Q : Ideal R}

noncomputable def sectionHeight (I P : Ideal R) := (P.map (Ideal.Quotient.mk I)).height

lemma section_step (i : I ≤ P) (e : P < Q) [P.IsPrime] [Q.IsPrime] :
    sectionHeight I P + 1 ≤ sectionHeight I Q := by
  let f := Ideal.Quotient.mk I
  have t : Function.Surjective f := Ideal.Quotient.mk_surjective
  have a : (P.map f).IsPrime := Ideal.map_isPrime_of_surjective t (by rwa [Ideal.mk_ker])
  have b : (Q.map f).IsPrime := Ideal.map_isPrime_of_surjective t (by
    rw [Ideal.mk_ker]
    exact i.trans e.le)
  have z : P.map f < Q.map f := by
    refine lt_of_le_not_ge (Ideal.map_mono e.le) fun l => ?_
    have h := Ideal.comap_mono (f := f) l
    rw [Ideal.comap_map_of_surjective f t,Ideal.comap_map_of_surjective f t,
      ← RingHom.ker_eq_comap_bot,show RingHom.ker f = I from Ideal.mk_ker,
      sup_eq_left.mpr i,sup_eq_left.mpr (i.trans e.le)] at h
    exact e.not_ge h
  exact Ideal.height_add_one_le_of_lt_of_isPrime z

lemma section_chain [Fintype τ] (A : Finset τ → Ideal R)
    (a : ∀ s, (A s).IsPrime) (u : I ≤ A ∅)
    (l : ∀ s t, s ⊂ t → A s < A t) :
    sectionHeight I (A ∅) + Fintype.card τ ≤ sectionHeight I (A univ) := by
  classical
  suffices w : ∀ s : Finset τ, sectionHeight I (A ∅) + s.card ≤ sectionHeight I (A s) by
    simpa using w univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s e ih =>
    have i : I ≤ A s := by
      by_cases h : s = ∅
      · rwa [h]
      exact u.trans (l _ _ (Finset.empty_ssubset.mpr (Finset.ne_empty_iff_nonempty.mp h))).le
    rw [Finset.card_insert_of_notMem e,Nat.cast_succ,← add_assoc]
    exact le_trans (add_le_add_left ih _) (section_step i (l s _ (ssubset_insert e)))

lemma section_upper [IsNoetherianRing R] [P.IsPrime] (i : I ≤ P)
    [Fintype τ] (f : τ → R) (u : Ideal.span (Set.range f) ≤ P)
    (e : P ≤ (I ⊔ Ideal.span (Set.range f)).radical) :
    sectionHeight I P ≤ Fintype.card τ := by
  let q := Ideal.Quotient.mk I
  let S := q '' Set.range f
  have t : Function.Surjective q := Ideal.Quotient.mk_surjective
  have b : (P.map q).IsPrime := Ideal.map_isPrime_of_surjective t (by rwa [Ideal.mk_ker])
  have h : Ideal.span S = (I ⊔ Ideal.span (Set.range f)).map q := by
    rw [Ideal.map_sup,Ideal.map_span,Ideal.map_mk_eq_bot_of_le le_rfl,bot_sup_eq]
  have z : P.map q ≤ (Ideal.span S).radical := by
    rw [h,← Ideal.map_radical_of_surjective t (by rw [Ideal.mk_ker]; exact le_sup_left)]
    exact Ideal.map_mono e
  have p : P.map q ∈ (Ideal.span S).minimalPrimes := by
    refine ⟨⟨b,?_⟩,?_⟩
    · rw [h]
      exact Ideal.map_mono (sup_le i u)
    intro J m _
    exact z.trans ((Ideal.radical_mono m.2).trans_eq m.1.radical)
  have r : S.Finite := (Set.finite_range f).image _
  have g : S.ncard ≤ Fintype.card τ := by
    rw [show S = Set.range (q ∘ f) from (Set.range_comp q f).symm]
    rw [← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_image_le
  exact (Ideal.height_le_ncard_of_mem_minimalPrimes_span r p).trans (by exact_mod_cast g)

end Heights

end Conway99.Correspondence
