module

public import Conway99.MathlibAutomorphisms

@[expose] public section
set_option autoImplicit false

namespace Conway99

section VertexOrbits

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem card_aut_le_six (hG : IsConway99 G) : Nat.card (SimpleGraph.Aut G) ≤ 6 :=
  Nat.le_of_dvd (by norm_num) (card_aut_dvd_six hG)

theorem card_le_six_of_subset_orbit (hG : IsConway99 G) (v : V) (T : Finset V)
    (hT : ∀ w ∈ T, ∃ σ : SimpleGraph.Aut G, σ v = w) : T.card ≤ 6 := by
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  let f : T → SimpleGraph.Aut G := fun w => (hT w.1 w.2).choose
  have hf : ∀ w : T, f w v = w.1 := fun w => (hT w.1 w.2).choose_spec
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    rw [← hf a, ← hf b, hab]
  have h1 := Nat.card_le_card_of_injective f hinj
  have h2 : Nat.card T = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have h3 := card_aut_le_six hG
  omega

theorem seventeen_le_card_of_meets_orbits (hG : IsConway99 G) (S : Finset V)
    (hS : ∀ w : V, ∃ v ∈ S, ∃ σ : SimpleGraph.Aut G, σ v = w) : 17 ≤ S.card := by
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have hsurj : Function.Surjective (fun p : S × SimpleGraph.Aut G => p.2 p.1.1) := by
    intro w
    obtain ⟨v, hv, σ, hσ⟩ := hS w
    exact ⟨(⟨v, hv⟩, σ), hσ⟩
  have h1 := Nat.card_le_card_of_surjective _ hsurj
  have h2 : Nat.card V = 99 := by
    rw [Nat.card_eq_fintype_card, hG.card_eq]
  have h3 : Nat.card (S × SimpleGraph.Aut G) = S.card * Nat.card (SimpleGraph.Aut G) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe]
  have h4 := card_aut_le_six hG
  have h5 : S.card * Nat.card (SimpleGraph.Aut G) ≤ S.card * 6 := Nat.mul_le_mul_left _ h4
  omega

theorem exists_not_mapped (hG : IsConway99 G) (v : V) :
    ∃ w : V, ∀ σ : SimpleGraph.Aut G, σ v ≠ w := by
  by_contra hcon
  push Not at hcon
  have h := seventeen_le_card_of_meets_orbits hG {v} fun w => by
    obtain ⟨σ, hσ⟩ := hcon w
    exact ⟨v, Finset.mem_singleton_self v, σ, hσ⟩
  rw [Finset.card_singleton] at h
  omega

theorem graphAut_card_le_six_of_subset_orbit (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (v : V) (T : Finset V)
    (hT : ∀ w ∈ T, ∃ g : H ≃g H, g v = w) : T.card ≤ 6 :=
  card_le_six_of_subset_orbit (isConway99_ofMathlib H h) v T fun w hw => by
    obtain ⟨g, hg⟩ := hT w hw
    exact ⟨(autMulEquiv H).symm g, hg⟩

theorem graphAut_seventeen_le_card_of_meets_orbits (H : _root_.SimpleGraph V)
    [DecidableRel H.Adj] (h : H.IsSRGWith 99 14 1 2) (S : Finset V)
    (hS : ∀ w : V, ∃ v ∈ S, ∃ g : H ≃g H, g v = w) : 17 ≤ S.card :=
  seventeen_le_card_of_meets_orbits (isConway99_ofMathlib H h) S fun w => by
    obtain ⟨v, hv, g, hg⟩ := hS w
    exact ⟨v, hv, (autMulEquiv H).symm g, hg⟩

theorem graphAut_exists_not_mapped (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (v : V) : ∃ w : V, ∀ g : H ≃g H, g v ≠ w := by
  obtain ⟨w, hw⟩ := exists_not_mapped (isConway99_ofMathlib H h) v
  exact ⟨w, fun g => hw ((autMulEquiv H).symm g)⟩

end VertexOrbits

end Conway99
