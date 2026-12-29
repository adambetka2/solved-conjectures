module

public import Frankl.MaskWeights
public import Frankl.RelativeAverage

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

theorem lower_projection (hf : IsLowerSet (↑F : Set (Finset α))) (hn : F.Nonempty)
    {a : ℝ} (hc : ∀ i ∈ ground F, a ≤ (degree G i : ℝ)) :
    a * log F.card ≤ ∑ R ∈ G, log (F.filter (· ⊆ R)).card := by
  let p := fun A => if A ∈ F then (1 : ℝ) else 0
  have hp (A) : 0 ≤ p A := by simp [p]; split <;> norm_num
  have ht : Table (ground F) p p := by
    refine ⟨fun _ _ => hp _, fun _ _ => hp _, fun _ _ => id, ?_⟩
    intro B _ A hab
    unfold p
    split
    · rename_i h
      rw [ite_eq_left (show A ∈ F from hf hab h)]
    · exact hp _
  have hs : (∑ A ∈ (ground F).powerset, p A) = F.card := by
    have he : (ground F).powerset.filter (· ∈ F) = F := by
      ext A
      simp only [mem_filter, mem_powerset]
      exact ⟨And.right, fun h => ⟨mem_subset_ground h, h⟩⟩
    unfold p
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]
  have hr (R : Finset α) : (∑ B ∈ (ground F ∩ R).powerset, p B) =
      (F.filter (· ⊆ R)).card := by
    have he : (ground F ∩ R).powerset.filter (· ∈ F) = F.filter (· ⊆ R) := by
      ext A
      simp only [mem_filter, mem_powerset]
      exact ⟨fun h => ⟨h.2, h.1.trans inter_subset_right⟩,
        fun h => ⟨subset_inter (mem_subset_ground h.1) h.2, h.1⟩⟩
    unfold p
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]
  have hz (B) : p B * log (p B) = 0 := by unfold p; split <;> simp
  have he := weighted_projection_rate G ht a hc
  simp only [hs, hz, hr, sum_const_zero, sub_zero, mul_zero, add_zero] at he
  rw [mul_left_comm] at he
  exact le_of_mul_le_mul_left he (Nat.cast_pos.mpr <| card_pos.mpr hn)

theorem principal_size (hn : F.Nonempty) (hst : ∀ A ∈ F, ∀ R ∈ G, A ∩ R ∈ F)
    {a : ℝ} (hc : ∀ i ∈ ground F, a ≤ (degree G i : ℝ)) :
    a * log F.card ≤ ∑ R ∈ G, log (F.filter (· ⊆ R)).card := by
  obtain ⟨K, hk⟩ := squeeze_exists F (ground F)
  obtain ⟨f, he, hs, hr⟩ := hk.map
  have hi := card_image_iff.mp (he ▸ hk.card : (F.image f).card = F.card)
  have hkn := card_pos.mp (hk.card.symm ▸ card_pos.mpr hn : 0 < K.card)
  have ht := lower_projection (hk.strips.lower hk.ground) hkn
    (a := a) (G := G) fun i h => hc i (hk.ground h)
  rw [hk.card] at ht
  refine ht.trans_eq (sum_congr rfl ?_)
  intro R hR
  have he' : K.filter (· ⊆ R) = (F.filter (· ⊆ R)).image f := by
    rw [← he, filter_image]
    congr 1
    ext A
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1, hr _ (fun _ ha => hst _ ha _ hR) A h.1 h.2⟩,
      fun h => ⟨h.1, ((hs _ h.1).1).trans h.2⟩⟩
  rw [he', card_image_of_injOn (hi.mono (coe_subset.mpr (filter_subset _ _)))]

end Frankl
