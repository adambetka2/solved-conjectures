module

public import Frankl.Cells

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {T C : Finset α}

def above (G : Finset (Finset α)) (B : Finset α) :=
  G.filter fun R => B ⊆ R

theorem cell_intersections (F G : Finset (Finset α)) (W B : Finset α) :
    cell F W B ⊼ traces (above G B) W ⊆ cell (F ⊼ G) W B := by
  intro L hl
  obtain ⟨A, ha, C, hc, rfl⟩ := mem_infs.mp hl
  obtain ⟨R, hr, rfl⟩ := mem_image.mp hc
  obtain ⟨hg, hb⟩ := mem_filter.mp hr
  obtain ⟨hw, hh⟩ := mem_cell.mp ha
  have he : B ∪ (A ∩ (R ∩ W)) = (B ∪ A) ∩ R := by
    ext x
    simp only [mem_union, mem_inter]
    exact ⟨fun h => h.elim (fun h => ⟨.inl h, hb h⟩) (fun h => ⟨.inr h.1, h.2.1⟩),
      fun h => h.1.elim Or.inl (fun h' => .inr ⟨h', h.2, hw h'⟩)⟩
  exact mem_cell.mpr ⟨inter_subset_left.trans hw, he.symm ▸ (inf_mem_infs hh hg)⟩

theorem cell_count (F G : Finset (Finset α)) (W B : Finset α) :
    (hull (cell F W B)).card * (traces (above G B) W).card ≤
    2 ^ W.card * (cell (F ⊼ G) W B).card := by
  have hs : ground (traces (above G B) W) ⊆ W := by
    rw [traces_ground]
    exact inter_subset_right
  exact (shadow_projection _ _ (cell_support F W B) hs).trans
    (Nat.mul_le_mul_left _ (card_le_card (cell_intersections _ _ _ _)))

theorem lift_nonempty (hr : R ∈ G) (W : Finset α) :
    0 < ((lifts G W (R ∩ W)).card : ℝ) :=
  Nat.cast_pos.mpr <| card_pos.mpr ⟨R, mem_lifts.mpr ⟨hr, rfl⟩⟩

theorem inverse_lifts (hs : U ⊆ G) (W : Finset α) :
    (∑ R ∈ U, (1 : ℝ) / (lifts G W (R ∩ W)).card) ≤ (traces U W).card := by
  have hm : ∀ R ∈ U, R ∩ W ∈ traces U W := fun R hr => mem_image_of_mem (· ∩ W) hr
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _A ∈ traces U W, (1 : ℝ) := by
      apply sum_le_sum
      intro A ha
      obtain ⟨R, hr, rfl⟩ := mem_image.mp ha
      let L := R ∩ W
      calc
        _ = ∑ _ ∈ lifts U W L, (1 : ℝ) / (lifts G W L).card := by
          apply sum_congr rfl
          intro B hb
          rw [(mem_filter.mp hb).2]
        _ ≤ 1 := by
          rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
          have sub : lifts U W L ⊆ lifts G W L := filter_subset_filter _ hs
          exact (div_le_one (lift_nonempty (hs hr) W)).mpr
            (Nat.cast_le.mpr <| card_le_card sub)
    _ = _ := by simp

noncomputable def maskTotal (F : Finset (Finset α)) (W T R : Finset α) :=
  ∑ B ∈ (T ∩ R).powerset, cellHull F W B

theorem maskTotal_pos (h : Strips F T) (hd : Disjoint T W) (hg : ground F \ W ⊆ T)
    (hn : F.Nonempty) (R : Finset α) : 0 < maskTotal F W T R := by
  apply (cell_table h hd).pos R
  rw [show (∑ B ∈ T.powerset, cellMass F W B) = F.card by
    simp only [cellMass, ← Nat.cast_sum, cell_sum_card hg hd]]
  exact Nat.cast_pos.mpr (card_pos.mpr hn)

theorem masks_count (hg : ground F \ W ⊆ T) (hd : Disjoint T W) (G : Finset (Finset α)) :
    (∑ R ∈ G, maskTotal F W T R / (lifts G W (R ∩ W)).card)
      ≤ (2 : ℝ) ^ W.card * (F ⊼ G).card := by
  have hm : ground (F ⊼ G) \ W ⊆ T := by
    intro x hx
    obtain ⟨h, hn⟩ := mem_sdiff.mp hx
    obtain ⟨A, ha, hx'⟩ := mem_ground.mp h
    obtain ⟨B, hb, C, -, rfl⟩ := mem_infs.mp ha
    exact hg (mem_sdiff.mpr ⟨mem_ground.mpr ⟨B, hb, (mem_inter.mp hx').1⟩, hn⟩)
  have he : ∀ R, maskTotal F W T R / (lifts G W (R ∩ W)).card =
      ∑ B ∈ T.powerset, if B ⊆ R then
        cellHull F W B * (1 / (lifts G W (R ∩ W)).card) else 0 := by
    intro R
    have hh : (T ∩ R).powerset = T.powerset.filter (fun B => B ⊆ R) := by
      ext A
      simp
    rw [maskTotal, hh, ← sum_filter, ← sum_mul, ← mul_div_assoc, mul_one]
  simp_rw [he]
  rw [sum_comm, ← cell_sum_card hm hd, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro B _
  rw [← sum_filter, ← mul_sum]
  have hs : above G B ⊆ G := filter_subset _ _
  refine (mul_le_mul_of_nonneg_left (inverse_lifts hs W) (show 0 ≤ cellHull F W B by
    unfold cellHull; positivity)).trans ?_
  unfold cellHull
  exact_mod_cast cell_count F G W B

open Real

theorem masks_upper (h : Strips F T) (hd : Disjoint T W) (hg : ground F \ W ⊆ T)
    (hn : F.Nonempty) (hm : G.Nonempty) :
    (∑ R ∈ G, log (maskTotal F W T R)) + G.card * traceEntropy G W ≤
      G.card * (W.card * log 2 + log (F ⊼ G).card) := by
  let a := fun R => maskTotal F W T R / (lifts G W (R ∩ W)).card
  have ha : ∀ R ∈ G, 0 < a R :=
    fun R hr => div_pos (maskTotal_pos h hd hg hn R) (lift_nonempty hr W)
  have he := log_budget G (fun _ => 1) a (by simp) (fun _ hr => (ha _ hr).le)
    (fun _ hr _ => ha _ hr) (by simpa using hm)
  simp only [one_mul, log_one, sub_zero, sum_const, nsmul_eq_mul, mul_one] at he
  have hp := sum_pos ha hm
  have hs := masks_count hg hd G
  have hv : 0 < ((F ⊼ G).card : ℝ) := by
    obtain ⟨A, ha⟩ := hn
    obtain ⟨B, hb⟩ := hm
    exact Nat.cast_pos.mpr <| card_pos.mpr ⟨A ∩ B, inf_mem_infs ha hb⟩
  have hb := he.trans (mul_le_mul_of_nonneg_left (sub_le_sub (log_le_log hp hs) le_rfl)
    (by positivity))
  have hl : (∑ R ∈ G, log (a R)) = (∑ R ∈ G, log (maskTotal F W T R)) -
      ∑ R ∈ G, log (lifts G W (R ∩ W)).card := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro R hr
    exact log_div (maskTotal_pos h hd hg hn R).ne' (lift_nonempty hr W).ne'
  rw [hl, log_mul (by positivity) hv.ne', log_pow] at hb
  have hc : 0 < (G.card : ℝ) := Nat.cast_pos.mpr <| card_pos.mpr hm
  rw [traceEntropy, mul_div_cancel₀ _ hc.ne', sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

end Frankl
