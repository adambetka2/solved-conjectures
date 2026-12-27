module

public import Conway99.HangingLabelling
public import Conway99.GroupTwo
public import Conway99.InvolutionOrbits

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

def Pr.flip (w : Pr) : Pr := ⟨(w.1.1.partner, w.1.2.partner), w.2⟩

theorem Pr.flip_flip : ∀ w : Pr, w.flip.flip = w := by decide

theorem Pr.has_flip : ∀ (w : Pr) (a : Pt), w.flip.has a ↔ w.has a.partner := by decide

theorem Pr.eq_of_has (w z : Pr) (h : ∀ a : Pt, w.has a → z.has a) : w = z := by
  obtain ⟨⟨a, b⟩, hw⟩ := w
  obtain ⟨⟨c, d⟩, hz⟩ := z
  have h1 : a = c ∨ a = d := h a (Or.inl rfl)
  have h2 : b = c ∨ b = d := h b (Or.inr rfl)
  simp only at hw hz
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd hw (lt_irrefl _)
  · rfl
  · exact absurd (lt_trans hw hz) (lt_irrefl _)
  · exact absurd hw (lt_irrefl _)

def FlipInvariant (H : Pr → Pr → Bool) : Prop := ∀ w z : Pr, H w.flip z.flip = H w z

section Conjugation

variable {V W : Type*}

def SimpleGraph.Iso.conj {G : SimpleGraph V} {K : SimpleGraph W} (e : SimpleGraph.Iso G K)
    (σ : SimpleGraph.Aut G) : SimpleGraph.Aut K :=
  (e.symm.trans σ).trans e

theorem SimpleGraph.Iso.conj_apply {G : SimpleGraph V} {K : SimpleGraph W}
    (e : SimpleGraph.Iso G K) (σ : SimpleGraph.Aut G) (x : W) :
    e.conj σ x = e (σ (e.symm x)) := rfl

def SimpleGraph.Iso.conjHom {G : SimpleGraph V} {K : SimpleGraph W} (e : SimpleGraph.Iso G K) :
    SimpleGraph.Aut G →* SimpleGraph.Aut K where
  toFun := e.conj
  map_one' := SimpleGraph.Iso.ext fun x => by
    rw [SimpleGraph.Iso.conj_apply, SimpleGraph.Aut.one_apply, SimpleGraph.Aut.one_apply,
      SimpleGraph.Iso.apply_symm_apply]
  map_mul' σ τ := SimpleGraph.Iso.ext fun x => by
    rw [SimpleGraph.Iso.conj_apply, SimpleGraph.Aut.mul_apply, SimpleGraph.Aut.mul_apply,
      SimpleGraph.Iso.conj_apply, SimpleGraph.Iso.conj_apply, SimpleGraph.Iso.symm_apply_apply]

theorem SimpleGraph.Iso.conjHom_injective {G : SimpleGraph V} {K : SimpleGraph W}
    (e : SimpleGraph.Iso G K) : Function.Injective e.conjHom := by
  intro σ τ h
  refine SimpleGraph.Iso.ext fun x => ?_
  have h1 : e.conj σ (e x) = e.conj τ (e x) := congrArg (fun ρ : SimpleGraph.Aut K => ρ (e x)) h
  rw [SimpleGraph.Iso.conj_apply, SimpleGraph.Iso.conj_apply,
    SimpleGraph.Iso.symm_apply_apply] at h1
  exact e.injective h1

theorem SimpleGraph.Iso.orderOf_conj {G : SimpleGraph V} {K : SimpleGraph W}
    (e : SimpleGraph.Iso G K) (σ : SimpleGraph.Aut G) : orderOf (e.conj σ) = orderOf σ :=
  orderOf_injective e.conjHom e.conjHom_injective σ

end Conjugation

section FlipSolution

theorem hanging_involution_flip (H : Pr → Pr → Prop) [DecidableRel H]
    (hsymm : ∀ w z, H w z → H z w) (hirr : ∀ w, ¬ H w w)
    (hK : IsConway99 (hangingGraph H hsymm hirr))
    (τ : SimpleGraph.Aut (hangingGraph H hsymm hirr)) (hord : orderOf τ = 2)
    (hfix : τ none = none) : ∀ w z : Pr, H w.flip z.flip ↔ H w z := by
  obtain ⟨-, -, hadj⟩ := involution_fixed_structure hK τ hord
  have hpt : ∀ a : Pt, τ (some (Sum.inl a)) = some (Sum.inl a.partner) := by
    intro a
    have h1 : (hangingGraph H hsymm hirr).Adj (some (Sum.inl a)) (τ (some (Sum.inl a))) :=
      hadj none (some (Sum.inl a)) hfix trivial
    have h2 : (hangingGraph H hsymm hirr).Adj none (τ (some (Sum.inl a))) := by
      have h3 : (hangingGraph H hsymm hirr).Adj (τ none) (τ (some (Sum.inl a))) :=
        τ.map_rel_iff.mpr trivial
      rwa [hfix] at h3
    rcases hx : τ (some (Sum.inl a)) with _ | b | w
    · rw [hx] at h2
      exact h2.elim
    · rw [hx] at h1
      have hb : b = a.partner := h1
      rw [hb]
    · rw [hx] at h2
      exact h2.elim
  have hpr : ∀ w : Pr, τ (some (Sum.inr w)) = some (Sum.inr w.flip) := by
    intro w
    have h2 : ¬ (hangingGraph H hsymm hirr).Adj none (τ (some (Sum.inr w))) := by
      intro h
      have h3 : (hangingGraph H hsymm hirr).Adj (τ none) (τ (some (Sum.inr w))) := by
        rwa [hfix]
      exact τ.map_rel_iff.mp h3
    rcases hx : τ (some (Sum.inr w)) with _ | b | w'
    · have h3 : (some (Sum.inr w) : HV) = none := τ.injective (hx.trans hfix.symm)
      exact absurd h3 (by simp)
    · rw [hx] at h2
      exact (h2 trivial).elim
    · have hw : ∀ a : Pt, w'.has a → w.flip.has a := by
        intro a ha
        have h3 : (hangingGraph H hsymm hirr).Adj (τ (some (Sum.inr w)))
            (τ (some (Sum.inl a.partner))) := by
          rw [hx, hpt a.partner, Pt.partner_partner]
          exact ha
        have h4 : w.has a.partner := τ.map_rel_iff.mp h3
        exact (Pr.has_flip w a).mpr h4
      rw [Pr.eq_of_has w' w.flip hw]
  intro w z
  have h := τ.map_rel_iff (a := some (Sum.inr w)) (b := some (Sum.inr z))
  rw [hpr w, hpr z] at h
  exact h

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_flipSolution_of_involution {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 2) :
    ∃ H : Pr → Pr → Bool, HangingSolution H ∧ FlipInvariant H := by
  classical
  obtain ⟨hcard, -, -⟩ := involution_fixed_structure hG σ hord
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
  have hfu : σ u = u := by
    have hmem : u ∈ fixedFinset σ := by
      rw [hu]
      exact Finset.mem_singleton_self u
    exact (Finset.mem_filter.mp hmem).2
  obtain ⟨H, hsymm, hirr, iso, hiso⟩ := exists_hangingIso hG u
  let instH : DecidableRel H := Classical.decRel H
  have hK : IsConway99 (hangingGraph H hsymm hirr) := hG.iso_congr iso
  have hτord : orderOf (iso.conj σ) = 2 := by rw [SimpleGraph.Iso.orderOf_conj, hord]
  have hsym : iso.symm none = u := by
    have h := iso.symm_apply_apply u
    rwa [hiso] at h
  have hτfix : iso.conj σ none = none := by
    rw [SimpleGraph.Iso.conj_apply, hsym, hfu, hiso]
  have hflip := hanging_involution_flip H hsymm hirr hK (iso.conj σ) hτord hτfix
  refine ⟨fun w z => decide (H w z), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro w z h
    simp only [decide_eq_true_eq] at h ⊢
    exact hsymm w z h
  · intro w
    simp only [decide_eq_false_iff_not]
    exact hirr w
  · exact HangingConds.congr (fun w z => by simp)
      ((hangingGraph_isStronglyRegular_iff H hsymm hirr).mp hK)
  · intro w z
    exact decide_eq_decide.mpr (hflip w z)

def flipMap : HV → HV
  | none => none
  | some (Sum.inl a) => some (Sum.inl a.partner)
  | some (Sum.inr w) => some (Sum.inr w.flip)

theorem flipMap_flipMap (x : HV) : flipMap (flipMap x) = x := by
  rcases x with _ | a | w
  · rfl
  · show some (Sum.inl a.partner.partner) = some (Sum.inl a)
    rw [Pt.partner_partner]
  · show some (Sum.inr w.flip.flip) = some (Sum.inr w)
    rw [Pr.flip_flip]

def flipEquiv : HV ≃ HV where
  toFun := flipMap
  invFun := flipMap
  left_inv := flipMap_flipMap
  right_inv := flipMap_flipMap

theorem exists_involution_of_flipSolution (H : Pr → Pr → Bool) (hH : HangingSolution H)
    (hflip : FlipInvariant H) :
    ∃ (K : SimpleGraph HV) (_ : DecidableRel K.Adj), IsConway99 K ∧
      ∃ τ : SimpleGraph.Aut K, orderOf τ = 2 := by
  obtain ⟨hsymm, hirr, hC⟩ := hH
  have hirr' : ∀ w, ¬ (H w w = true) := by
    intro w h
    rw [hirr w] at h
    exact Bool.false_ne_true h
  have hK : IsConway99 (hangingGraph (fun w z => H w z = true) hsymm hirr') :=
    (hangingGraph_isStronglyRegular_iff (fun w z => H w z = true) hsymm hirr').mpr hC
  have hrel : ∀ x y : HV,
      (hangingGraph (fun w z => H w z = true) hsymm hirr').Adj (flipMap x) (flipMap y) ↔
        (hangingGraph (fun w z => H w z = true) hsymm hirr').Adj x y := by
    intro x y
    rcases x with _ | a | w <;> rcases y with _ | b | z
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · show b.partner = a.partner.partner ↔ b = a.partner
      rw [Pt.partner_partner]
      constructor
      · intro h
        rw [← h, Pt.partner_partner]
      · intro h
        rw [h, Pt.partner_partner]
    · show z.flip.has a.partner ↔ z.has a
      rw [Pr.has_flip, Pt.partner_partner]
    · exact Iff.rfl
    · show w.flip.has b.partner ↔ w.has b
      rw [Pr.has_flip, Pt.partner_partner]
    · show H w.flip z.flip = true ↔ H w z = true
      rw [hflip w z]
  let τ : SimpleGraph.Aut (hangingGraph (fun w z => H w z = true) hsymm hirr') :=
    { toEquiv := flipEquiv
      map_rel_iff' := fun {a b} => hrel a b }
  refine ⟨_, inferInstance, hK, τ, ?_⟩
  have hτ : ∀ x : HV, τ x = flipMap x := fun _ => rfl
  apply orderOf_eq_prime
  · refine SimpleGraph.Iso.ext fun x => ?_
    rw [pow_two, SimpleGraph.Aut.mul_apply, hτ, hτ, flipMap_flipMap, SimpleGraph.Aut.one_apply]
  · intro h
    have h2 : τ (some (Sum.inl ((0 : Fin 7), false))) = some (Sum.inl ((0 : Fin 7), false)) := by
      rw [h]
      rfl
    rw [hτ] at h2
    exact absurd h2 (by decide)

theorem exists_involution_iff_exists_flipSolution :
    (∃ (G : SimpleGraph (Fin 99)) (_ : DecidableRel G.Adj), IsConway99 G ∧
        ∃ σ : SimpleGraph.Aut G, orderOf σ = 2) ↔
      ∃ H : Pr → Pr → Bool, HangingSolution H ∧ FlipInvariant H := by
  constructor
  · rintro ⟨G, inst, hG, σ, hord⟩
    exact exists_flipSolution_of_involution hG σ hord
  · rintro ⟨H, hH, hflip⟩
    obtain ⟨K, inst, hK, τ, hτ⟩ := exists_involution_of_flipSolution H hH hflip
    let e : HV ≃ Fin 99 := Fintype.equivFinOfCardEq hK.card_eq
    refine ⟨K.map e, inferInstance, hK.iso_congr (K.mapIso e), (K.mapIso e).conj τ, ?_⟩
    rw [SimpleGraph.Iso.orderOf_conj, hτ]

theorem card_aut_eq_one_or_exists_involution {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    Nat.card (SimpleGraph.Aut G) = 1 ∨ ∃ σ : SimpleGraph.Aut G, orderOf σ = 2 := by
  have hfin : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have hdvd := card_aut_dvd_two hG
  have hpos : 0 < Nat.card (SimpleGraph.Aut G) := Nat.card_pos
  have hle : Nat.card (SimpleGraph.Aut G) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  by_cases h1 : Nat.card (SimpleGraph.Aut G) = 1
  · exact Or.inl h1
  · right
    have h2 : Nat.card (SimpleGraph.Aut G) = 2 := by omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact exists_prime_orderOf_dvd_card' (G := SimpleGraph.Aut G) 2 (by rw [h2])

theorem card_aut_eq_one_or_exists_flipSolution {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    Nat.card (SimpleGraph.Aut G) = 1 ∨
      ∃ H : Pr → Pr → Bool, HangingSolution H ∧ FlipInvariant H := by
  rcases card_aut_eq_one_or_exists_involution hG with h | ⟨σ, hσ⟩
  · exact Or.inl h
  · exact Or.inr (exists_flipSolution_of_involution hG σ hσ)

theorem card_aut_eq_one_or_exists_involutionData {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    Nat.card (SimpleGraph.Aut G) = 1 ∨
      ∃ (P X : Fin 49 → Fin 49 → ℕ) (r : Fin 49 → ℕ), InvolutionData P X r := by
  rcases card_aut_eq_one_or_exists_involution hG with h | ⟨σ, hσ⟩
  · exact Or.inl h
  · exact Or.inr (exists_involutionData hG σ hσ)

theorem card_aut_eq_one_or_exists_signedData {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    Nat.card (SimpleGraph.Aut G) = 1 ∨ ∃ S : Fin 49 → Fin 49 → ℤ, SignedData S := by
  rcases card_aut_eq_one_or_exists_involution hG with h | ⟨σ, hσ⟩
  · exact Or.inl h
  · exact Or.inr (exists_signedData hG σ hσ)

theorem card_aut_eq_one_of_no_signedData {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (hno : ∀ S : Fin 49 → Fin 49 → ℤ, ¬ SignedData S) :
    Nat.card (SimpleGraph.Aut G) = 1 := by
  rcases card_aut_eq_one_or_exists_signedData hG with h | ⟨S, hS⟩
  · exact h
  · exact absurd hS (hno S)

theorem card_aut_eq_one_of_no_flipSolution {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G)
    (hno : ∀ H : Pr → Pr → Bool, HangingSolution H → ¬ FlipInvariant H) :
    Nat.card (SimpleGraph.Aut G) = 1 := by
  rcases card_aut_eq_one_or_exists_flipSolution hG with h | ⟨H, hH, hflip⟩
  · exact h
  · exact absurd hflip (hno H hH)

theorem exists_nontrivial_aut_iff_exists_flipSolution :
    (∃ (G : SimpleGraph (Fin 99)) (_ : DecidableRel G.Adj), IsConway99 G ∧
        Nat.card (SimpleGraph.Aut G) ≠ 1) ↔
      ∃ H : Pr → Pr → Bool, HangingSolution H ∧ FlipInvariant H := by
  constructor
  · rintro ⟨G, inst, hG, hne⟩
    rcases card_aut_eq_one_or_exists_flipSolution hG with h | h
    · exact absurd h hne
    · exact h
  · intro h
    obtain ⟨G, inst, hG, σ, hσ⟩ := exists_involution_iff_exists_flipSolution.mpr h
    refine ⟨G, inst, hG, ?_⟩
    intro h1
    have hfin : Finite (SimpleGraph.Aut G) :=
      Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
    have hdvd : orderOf σ ∣ Nat.card (SimpleGraph.Aut G) := orderOf_dvd_natCard σ
    rw [hσ, h1] at hdvd
    exact absurd hdvd (by decide)

theorem exists_involution_iff_exists_involutionData :
    (∃ (G : SimpleGraph (Fin 99)) (_ : DecidableRel G.Adj), IsConway99 G ∧
        ∃ σ : SimpleGraph.Aut G, orderOf σ = 2) ↔
      ∃ (P X : Fin 49 → Fin 49 → ℕ) (r : Fin 49 → ℕ), InvolutionData P X r := by
  constructor
  · rintro ⟨G, inst, hG, σ, hord⟩
    exact exists_involutionData hG σ hord
  · rintro ⟨P, X, r, h⟩
    obtain ⟨K, inst, hK, τ, hτ⟩ := exists_involution_of_involutionData h
    let e : OV ≃ Fin 99 := Fintype.equivFinOfCardEq hK.card_eq
    refine ⟨K.map e, inferInstance, hK.iso_congr (K.mapIso e), (K.mapIso e).conj τ, ?_⟩
    rw [SimpleGraph.Iso.orderOf_conj, hτ]

theorem exists_flipSolution_iff_exists_involutionData :
    (∃ H : Pr → Pr → Bool, HangingSolution H ∧ FlipInvariant H) ↔
      ∃ (P X : Fin 49 → Fin 49 → ℕ) (r : Fin 49 → ℕ), InvolutionData P X r :=
  exists_involution_iff_exists_flipSolution.symm.trans exists_involution_iff_exists_involutionData

theorem exists_nontrivial_aut_iff_exists_involutionData :
    (∃ (G : SimpleGraph (Fin 99)) (_ : DecidableRel G.Adj), IsConway99 G ∧
        Nat.card (SimpleGraph.Aut G) ≠ 1) ↔
      ∃ (P X : Fin 49 → Fin 49 → ℕ) (r : Fin 49 → ℕ), InvolutionData P X r :=
  exists_nontrivial_aut_iff_exists_flipSolution.trans exists_flipSolution_iff_exists_involutionData

end FlipSolution

end Conway99
