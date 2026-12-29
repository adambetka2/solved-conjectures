module

public import Frankl.ProjectionEntropy
public import Frankl.CubeFaces

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

variable {S : Finset α}

theorem reflected_trace (hw : W ⊆ S) (A : Finset α) :
    (S \ A) ∩ W = W \ A := by
  ext x
  simp only [mem_sdiff, mem_inter]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hw h.1, h.2⟩, h.1⟩⟩

theorem reflected_size (hf : ∀ A ∈ F, A ⊆ S) (hw : W ⊆ S) (hn : F.Nonempty) :
    meanSize (reflect S F) W + meanSize F W = W.card := by
  rw [meanSize, meanSize, reflect_card hf, reflect, sum_image (reflect_inj hf),
    ← add_div, ← sum_add_distrib]
  have hh : ∀ A ∈ F, (((S \ A) ∩ W).card : ℝ) + (A ∩ W).card = W.card := by
    intro A _
    rw [reflected_trace hw, inter_comm A W, ← Nat.cast_add, card_sdiff_add_card_inter]
  rw [sum_congr rfl hh, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _
    (Nat.cast_pos.mpr <| card_pos.mpr hn).ne']

theorem reflected_entropy (hf : ∀ A ∈ F, A ⊆ S) (hw : W ⊆ S) :
    traceEntropy (reflect S F) W = traceEntropy F W := by
  rw [traceEntropy, traceEntropy, reflect_card hf, reflect, sum_image (reflect_inj hf)]
  congr 1
  apply sum_congr rfl
  intro A _
  have he : (lifts (F.image fun A => S \ A) W ((S \ A) ∩ W)).card =
      (lifts F W (A ∩ W)).card := by
    rw [lifts, filter_image, card_image_of_injOn
      ((reflect_inj hf).mono (coe_subset.mpr (filter_subset _ _)))]
    congr 1
    ext B
    simp only [mem_filter, mem_lifts, reflected_trace hw, sdiff_eq_sdiff_iff_inter_eq_inter,
      inter_comm W B, inter_comm W A]
  rw [he]

theorem union_entropy (hc : SupClosed (↑F : Set (Finset α))) (hn : F.Nonempty)
    (hg : G ⊆ F) (hm : G.Nonempty) (hw : W ⊆ ground F)
    (hv : ∀ i ∈ ground F \ W, 2 * degree G i ≤ G.card) :
    traceEntropy G W ≤ log F.card / 2 + meanSize F W * log 2 := by
  have hf : ∀ A ∈ F, A ⊆ ground F := fun _ h => mem_subset_ground h
  have hh : ∀ A ∈ G, A ⊆ ground F := fun _ h => hf _ (hg h)
  let D := reflect (ground F) F
  let Z := reflect (ground F) G
  have hdn : D.Nonempty := hn.image _
  have hzn : Z.Nonempty := hm.image _
  have hdc : InfClosed (↑D : Set (Finset α)) := by
    intro A ha B hb
    obtain ⟨L, hl, rfl⟩ := mem_image.mp ha
    obtain ⟨M, hm, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨L ∪ M, hc hl hm, sdiff_union_distrib _ _ _⟩
  have hcov : ∀ i ∈ ground D \ W, Z.card ≤ 2 * degree Z i := by
    intro i hi
    obtain ⟨hig, hnw⟩ := mem_sdiff.mp hi
    obtain ⟨A, ha, hia⟩ := mem_ground.mp hig
    obtain ⟨B, -, rfl⟩ := mem_image.mp ha
    have his := (mem_sdiff.mp hia).1
    have hp := hv i (mem_sdiff.mpr ⟨his, hnw⟩)
    have he := reflect_degree hh his
    unfold Z
    rw [reflect_card hh]
    omega
  have hs : D ⊼ Z ⊆ D := by
    intro A ha
    obtain ⟨L, hl, M, hm, rfl⟩ := mem_infs.mp ha
    exact hdc hl (image_mono (fun A => ground F \ A) hg hm)
  have he := projection_bound hdc hdn hzn hcov
  unfold ProjectionBound at he
  have hp : (D ⊼ Z).Nonempty := by
    obtain ⟨A, ha⟩ := hdn
    obtain ⟨B, hb⟩ := hzn
    exact ⟨A ∩ B, inf_mem_infs ha hb⟩
  have ht := he.trans (log_le_log (Nat.cast_pos.mpr <| card_pos.mpr hp)
    (Nat.cast_le.mpr <| card_le_card hs))
  unfold D Z at ht
  rw [reflect_card hf, reflected_entropy hh hw] at ht
  have hh' := congrArg (· * log 2) (reflected_size hf hw hn)
  linarith

theorem Counterexample.entropy (h : Counterexample F) (hw : W ⊆ ground F) :
    traceEntropy F W ≤ log F.card / 2 + meanSize F W * log 2 := by
  obtain ⟨x, hx⟩ := h.used
  obtain ⟨A, ha, -⟩ := mem_ground.mp hx
  exact union_entropy h.closed ⟨A, ha⟩ Subset.rfl ⟨A, ha⟩ hw (fun i _ => (h.small i).le)

end Frankl
