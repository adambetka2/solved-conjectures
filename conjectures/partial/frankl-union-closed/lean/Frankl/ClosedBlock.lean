module

public import Frankl.Arrows

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

def ClosedBlock (F : Finset (Finset α)) (W : Finset α) : Prop :=
  ∀ z ∈ W, ∀ x, StrictArrow F z x → x ∈ W

theorem ClosedBlock.level (hw : ClosedBlock F W) (hc : SupClosed (↑F : Set (Finset α)))
    (h : Layer F U) (t : ℕ) : Layer (traces F W) (Frankl.level F U W t) := by
  classical
  have he : retainedRows F U W = U := by
    apply Subset.antisymm (filter_subset _ _)
    intro L hl
    refine mem_filter.mpr ⟨hl, ?_⟩
    intro ho
    obtain ⟨z, hz, x, hx, _, _, ha⟩ := ho.arrow
    exact (mem_sdiff.mp hx).2 (hw _ hz _ ha)
  have hd := h.retention hc W
  rw [he] at hd
  rw [Subset.antisymm (hd.sub t) (persistent_sub _ _ _ _)]
  exact persistent_layer _ _ _ _

variable {ι : Type u} {I : Finset ι} {V : ι → Finset (Finset α)}

theorem ClosedBlock.project (hw : ClosedBlock F W) (hn : W.Nonempty) (hsub : W ⊆ ground F)
    (hc : SupClosed (↑F : Set (Finset α))) (hv : ∀ i ∈ I, Layer F (V i))
    (hs : ∀ y ∈ W, 2 * countAt I V y < mass I V) :
    Layered (traces F W) (I ×ˢ range F.card) (tower F V W) := by
  have hh : ∀ i ∈ I, V i ⊆ F := fun i hi => (hv i hi).sub
  have he := traces_used F hsub
  have hu : ∀ j ∈ I ×ˢ range F.card, Layer (traces F W) (tower F V W j) :=
    fun j hj => hw.level hc (hv j.1 (mem_product.mp hj).1) _
  refine ⟨traces_closed hc _, by rwa [he], hu, ?_⟩
  intro y
  rw [tower_mass hh]
  by_cases hy : y ∈ W
  · rw [tower_count hh hy]
    exact hs y hy
  obtain ⟨z, hz⟩ := hn
  have h0 : countAt (I ×ˢ range F.card) (tower F V W) y = 0 := by
    apply sum_eq_zero
    intro j hj
    exact Nat.eq_zero_of_not_pos fun hpos => hy (he ▸ ground_mono (hu j hj).sub (degree_pos.mp hpos))
  have := hs z hz
  omega

theorem ClosedBlock.alternative (hw : ClosedBlock F W) (hn : W.Nonempty) (hsub : W ⊆ ground F)
    (hc : SupClosed (↑F : Set (Finset α))) (hv : ∀ i ∈ I, Layer F (V i)) :
    (∃ y ∈ W, mass I V ≤ 2 * countAt I V y) ∨
    ∃ B ⊆ W, B.Nonempty ∧
      (∀ R ∈ F, (R ∩ B).Nonempty → 3 ≤ (R ∩ B).card) ∧
      (∀ S : Finset α, S.Nonempty → S ⊂ B →
        ∃ z ∈ S, ∃ x ∈ B \ S, StrictArrow F z x) ∧
      (∀ z ∈ B, ∀ x ∈ B, Relation.ReflTransGen (StrictArrow (traces F B)) z x) := by
  classical
  by_cases hh : ∃ y ∈ W, mass I V ≤ 2 * countAt I V y
  · exact Or.inl hh
  have hs : ∀ y ∈ W, 2 * countAt I V y < mass I V :=
    fun y hy => lt_of_not_ge fun h => hh ⟨y, hy, h⟩
  obtain ⟨B, hb, hbn, hm, ha, hp⟩ := (hw.project hn hsub hc hv hs).obstruction
  rw [traces_used F hsub] at hb
  rw [traces_traces F hb] at hp
  refine Or.inr ⟨B, hb, hbn, ?_, ?_, hp⟩
  · intro R hr
    have hh := hm _ (mem_image_of_mem (fun L => L ∩ W) hr)
    rwa [inter_assoc, inter_eq_right.mpr hb] at hh
  · intro S hs hs'
    obtain ⟨z, hz, x, hx, har⟩ := ha S hs hs'
    exact ⟨z, hz, x, hx, har.lift hc⟩

theorem ClosedBlock.frequent (hw : ClosedBlock F W) (hn : W.Nonempty) (hsub : W ⊆ ground F)
    (hc : SupClosed (↑F : Set (Finset α)))
    (ht : ∀ B ⊆ W, B.Nonempty →
      (∀ S : Finset α, S.Nonempty → S ⊂ B → ∃ z ∈ S, ∃ x ∈ B \ S, StrictArrow F z x) →
      ∃ R ∈ F, (R ∩ B).Nonempty ∧ (R ∩ B).card ≤ 2) :
    ∃ y ∈ W, F.card ≤ 2 * degree F y := by
  have hv : ∀ _ ∈ ({∅} : Finset (Finset α)), Layer F F := fun _ _ => layer_self F
  rcases hw.alternative hn hsub hc (I := {∅}) (V := fun _ : Finset α => F) hv with h | h
  · simpa [mass, countAt] using h
  · obtain ⟨B, hb, hbn, hm, ha, _⟩ := h
    obtain ⟨R, hr, hne, hle⟩ := ht B hb hbn ha
    exact False.elim ((show 2 < (R ∩ B).card from hm R hr hne).not_ge hle)

end Frankl
