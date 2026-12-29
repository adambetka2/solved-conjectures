module

public import Frankl.MaskCount

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

variable {T : Finset α}

theorem projected_average (h : Strips F T) (hd : Disjoint T W) (hg : ground F \ W ⊆ T)
    (hc : InfClosed (↑F : Set (Finset α))) (hn : F.Nonempty) (hm : G.Nonempty)
    (hv : ∀ i ∈ T, G.card ≤ 2 * degree G i) : ProjectionBound F G W := by
  have hf : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hz : 0 < (G.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hm)
  have h₀ := cell_lower h hd hg hc hv
  change _ ≤ 2 * (F.card : ℝ) * ∑ R ∈ G, log (maskTotal F W T R) at h₀
  have h₁ := mul_le_mul_of_nonneg_left (masks_upper h hd hg hn hm) hf.le
  unfold ProjectionBound meanSize
  field_simp
  apply le_of_mul_le_mul_left _ hz
  linarith only [h₀, h₁]

theorem projection_bound (hc : InfClosed (↑F : Set (Finset α))) (hn : F.Nonempty)
    (hm : G.Nonempty) (hv : ∀ i ∈ ground F \ W, G.card ≤ 2 * degree G i) :
    ProjectionBound F G W := by
  obtain ⟨K, hk⟩ := squeeze_exists F (ground F \ W)
  have hp := card_pos.mpr hn
  have hkn := card_pos.mp (hk.card.symm ▸ hp : 0 < K.card)
  have hl := projected_average hk.strips sdiff_disjoint
    (sdiff_subset_sdiff hk.ground Subset.rfl) (hk.closed hc) hkn hm hv
  unfold ProjectionBound at hl ⊢
  rw [hk.card, hk.mean sdiff_disjoint] at hl
  obtain ⟨A, ha⟩ := hkn
  obtain ⟨B, hb⟩ := hm
  exact hl.trans (log_le_log (Nat.cast_pos.mpr <| card_pos.mpr
    ⟨A ∩ B, inf_mem_infs ha hb⟩) (Nat.cast_le.mpr <| hk.contract G))

end Frankl
