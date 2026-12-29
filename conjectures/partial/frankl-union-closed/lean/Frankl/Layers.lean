module

public import Frankl.Raising
public import Frankl.Growth

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {ι : Type u} {I : Finset ι} {U : ι → Finset (Finset α)}

def mass (I : Finset ι) (U : ι → Finset (Finset α)) := ∑ i ∈ I, (U i).card

def countAt (I : Finset ι) (U : ι → Finset (Finset α)) (x : α) := ∑ i ∈ I, degree (U i) x

structure Layered (F : Finset (Finset α)) (I : Finset ι) (U : ι → Finset (Finset α)) : Prop where
  closed : SupClosed (↑F : Set (Finset α))
  used : (ground F).Nonempty
  layers : ∀ i ∈ I, Layer F (U i)
  small : ∀ x, 2 * countAt I U x < mass I U

structure Narrow (F : Finset (Finset α)) (I : Finset ι) (U : ι → Finset (Finset α)) : Prop
    extends Layered F I U where
  width : ∀ (G : Finset (Finset α)) {κ : Type u} (J : Finset κ)
    (V : κ → Finset (Finset α)), Layered G J V → (ground F).card ≤ (ground G).card

theorem Counterexample.narrow (h : Counterexample F) :
    ∃ (G : Finset (Finset α)) (κ : Type u) (J : Finset κ) (V : κ → Finset (Finset α)),
      Narrow G J V := by
  classical
  have he : ∃ n : ℕ, ∃ (G : Finset (Finset α)) (κ : Type u) (J : Finset κ)
      (V : κ → Finset (Finset α)), Layered G J V ∧ (ground G).card = n := by
    refine ⟨_, F, Finset α, {∅}, fun _ => F, ⟨h.closed, h.used, fun _ _ => layer_self _, ?_⟩, rfl⟩
    simpa [countAt, mass] using h.small
  obtain ⟨G, κ, J, V, hG, hn⟩ := Nat.find_spec he
  refine ⟨G, κ, J, V, hG, ?_⟩
  intro L μ K W hw
  rw [hn]
  exact Nat.find_min' he ⟨L, μ, K, W, hw, rfl⟩

theorem Layered.another (h : Layered F I U) (hx : x ∈ ground F) :
    ((ground F).erase x).Nonempty := by
  by_contra hn
  have hsub : ∀ A ∈ F, A ⊆ {x} := by
    intro A ha y hy
    exact mem_singleton.mpr (by_contra fun hne => hn ⟨y, mem_erase.mpr
      ⟨hne, mem_subset_ground ha hy⟩⟩)
  obtain ⟨B, hb, hxb⟩ := mem_ground.mp hx
  apply (h.small x).not_ge
  unfold countAt mass
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hu := h.layers i hi
  have ht : U i ⊆ {∅, {x}} := by
    intro A ha
    by_cases hxa : x ∈ A
    · have he : A = {x} := Subset.antisymm (hsub _ (hu.sub ha)) (singleton_subset_iff.mpr hxa)
      simp [he]
    · have he : A = ∅ := eq_empty_of_forall_notMem fun y hy =>
        hxa ((mem_singleton.mp (hsub _ (hu.sub ha) hy)) ▸ hy)
      simp [he]
  by_cases hu' : (U i).Nonempty
  · obtain ⟨A, ha⟩ := hu'
    have hAB : A ⊆ B := (hsub A (hu.sub ha)).trans (singleton_subset_iff.mpr hxb)
    have hd := degree_pos.mpr (mem_ground.mpr ⟨B, hu.upper ha hb hAB, hxb⟩)
    have hh := card_le_card ht
    simp at hh
    omega
  · simp [not_nonempty_iff_eq_empty.mp hu']

theorem Narrow.frequent (h : Narrow F I U) (hx : x ∈ ground F)
    {κ : Type u} (J : Finset κ) (V : κ → Finset (Finset α))
    (hv : ∀ j ∈ J, Layer (project F x) (V j)) :
    ∃ y ∈ (ground F).erase x, mass J V ≤ 2 * countAt J V y := by
  have he := h.another hx
  by_contra hn
  have hs : ∀ y, 2 * countAt J V y < mass J V := by
    intro y
    by_cases hy : y ∈ (ground F).erase x
    · exact lt_of_not_ge fun hle => hn ⟨y, hy, hle⟩
    obtain ⟨z, hz⟩ := he
    have h0 : countAt J V y = 0 := by
      apply sum_eq_zero
      intro j hj
      exact Nat.eq_zero_of_not_pos fun hpos => hy (by
        rw [← project_ground]
        exact ground_mono (hv j hj).sub (degree_pos.mp hpos))
    have h1 : 2 * countAt J V z < mass J V := lt_of_not_ge fun hle => hn ⟨z, hz, hle⟩
    omega
  have hw := h.width _ J V ⟨project_closed h.closed x, by rwa [project_ground], hv, hs⟩
  rw [project_ground] at hw
  exact (card_erase_lt_of_mem hx).not_ge hw

end Frankl
