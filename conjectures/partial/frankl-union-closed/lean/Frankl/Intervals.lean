module

public import Frankl.Growth
public import Frankl.Deletion

@[expose] public section

open Finset

namespace Frankl

universe u v

variable {α : Type u} [DecidableEq α] {ι : Type v} {I : Finset ι}
    {a b : ι → Finset α} {S : Finset α} {F : Finset (Finset α)} {d : ℕ}

theorem endpoint_count (I : Finset ι) (a : ι → Finset α) (x : α) :
    (I.filter fun i => x ∈ a i).card + omissions I a x = I.card :=
  card_filter_add_card_filter_not _

theorem interval_union (hc : SupClosed (↑F : Set (Finset α))) {A B C D : Finset α}
    (h : Set.Icc A B ⊆ (↑F : Set (Finset α))) (k : Set.Icc C D ⊆ (↑F : Set (Finset α)))
    (hab : A ⊆ B) (hcd : C ⊆ D) :
    Set.Icc (A ∪ C) (B ∪ D) ⊆ (↑F : Set (Finset α)) := by
  intro X hx
  obtain ⟨hl, hu⟩ := Set.mem_Icc.mp hx
  have hh : X ∩ B ∈ F := h (Set.mem_Icc.mpr
    ⟨subset_inter (subset_union_left.trans hl) hab, inter_subset_right⟩)
  have hk : X ∩ D ∈ F := k (Set.mem_Icc.mpr
    ⟨subset_inter (subset_union_right.trans hl) hcd, inter_subset_right⟩)
  have hs : X ∩ B ∪ X ∩ D ∈ F := hc hh hk
  rwa [← inter_union_distrib_left, inter_eq_left.mpr hu] at hs

theorem endpoints_half (hI : I.Nonempty) (hab : ∀ i ∈ I, a i ⊆ b i)
    (hS : ∀ i ∈ I, b i ⊆ S) (hd : 0 < d) (he : ∀ i ∈ I, (b i \ a i).card = d)
    (hj : ∀ i ∈ I, ∀ j ∈ I, ((b i ∪ b j) \ (a i ∪ a j)).card ≤ d) :
    ∃ x ∈ S, omissions I b x < omissions I a x ∧
      I.card ≤ (I.filter fun i => x ∈ a i).card + (I.filter fun i => x ∈ b i).card := by
  by_contra hn
  have hq : ∀ x ∈ S, omissions I b x < omissions I a x → I.card < omissions I a x + omissions I b x := by
    intro x hx hvar
    have := endpoint_count I a x
    have := endpoint_count I b x
    exact lt_of_not_ge fun h => hn ⟨x, hx, hvar, by omega⟩
  have hpos : 0 < ∑ i ∈ I, (b i \ a i).card := by
    rw [sum_const_nat he]
    exact Nat.mul_pos (card_pos.mpr hI) hd
  have hlt := expansion hab hS hpos hq
  rw [sum_const_nat he] at hlt
  apply hlt.not_ge
  rw [← sum_const_nat (s := I) (f := fun _ => I.card * d) (fun _ _ => rfl)]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_const_nat (s := I) (f := fun _ => d) (fun _ _ => rfl)]
  exact sum_le_sum (hj i hi)

theorem maximal_intervals (hc : SupClosed (↑F : Set (Finset α))) (hI : I.Nonempty)
    (hab : ∀ i ∈ I, a i ⊆ b i) (hmem : ∀ i ∈ I, Set.Icc (a i) (b i) ⊆ (↑F : Set (Finset α)))
    (hd : 0 < d) (he : ∀ i ∈ I, (b i \ a i).card = d)
    (hmax : ∀ A B, A ⊆ B → Set.Icc A B ⊆ (↑F : Set (Finset α)) → (B \ A).card ≤ d) :
    ∃ x ∈ ground F, omissions I b x < omissions I a x ∧
      I.card ≤ (I.filter fun i => x ∈ a i).card + (I.filter fun i => x ∈ b i).card := by
  refine endpoints_half hI hab ?_ hd he ?_
  · intro i hi
    exact mem_subset_ground (hmem i hi (Set.mem_Icc.mpr ⟨hab i hi, le_rfl⟩))
  · intro i hi j hj
    exact hmax _ _ (union_subset_union (hab i hi) (hab j hj))
      (interval_union hc (hmem i hi) (hmem j hj) (hab i hi) (hab j hj))

theorem equal_width (hab : ∀ i ∈ I, a i ⊆ b i) (hS : ∀ i ∈ I, b i ⊆ S)
    (he : ∀ i ∈ I, (b i \ a i).card = d)
    (hj : ∀ i ∈ I, ∀ j ∈ I, ((b i ∪ b j) \ (a i ∪ a j)).card ≤ d)
    (hq : ∀ x ∈ S, omissions I b x < omissions I a x → I.card ≤ omissions I a x + omissions I b x) :
    ∀ i ∈ I, ∀ j ∈ I, ((b i ∪ b j) \ (a i ∪ a j)).card = d := by
  let f := fun i j => ((b i ∪ b j) \ (a i ∪ a j)).card
  have hle : ∀ i ∈ I, ∑ j ∈ I, f i j ≤ ∑ _j ∈ I, d := fun i hi => sum_le_sum (hj i hi)
  have heq : ∑ i ∈ I, ∑ j ∈ I, f i j = ∑ _i ∈ I, ∑ _j ∈ I, d := by
    refine le_antisymm (sum_le_sum hle) ?_
    have h := growth hab hS hq
    rw [sum_const_nat he] at h
    rw [sum_const_nat (m := I.card * d) (fun _ _ => sum_const_nat (fun _ _ => rfl))]
    exact h
  intro i hi
  exact (sum_eq_sum_iff_of_le (hj i hi)).mp ((sum_eq_sum_iff_of_le hle).mp heq i hi)

theorem equal_omissions (hab : ∀ i ∈ I, a i ⊆ b i) (hS : ∀ i ∈ I, b i ⊆ S)
    (he : ∀ i ∈ I, (b i \ a i).card = d)
    (hj : ∀ i ∈ I, ∀ j ∈ I, ((b i ∪ b j) \ (a i ∪ a j)).card ≤ d)
    (hq : ∀ x ∈ S, omissions I b x < omissions I a x → I.card ≤ omissions I a x + omissions I b x) :
    ∀ x ∈ S, omissions I b x < omissions I a x → I.card = omissions I a x + omissions I b x := by
  have hw := equal_width hab hS he hj hq
  have h : I.card * (∑ i ∈ I, (b i \ a i).card) =
      ∑ i ∈ I, ∑ j ∈ I, ((b i ∪ b j) \ (a i ∪ a j)).card := by
    rw [sum_const_nat he, sum_const_nat (m := I.card * d)
      (fun i hi => sum_const_nat (hw i hi))]
  rw [square_width hab hS, omissions_width hab hS, mul_sum] at h
  have hle : ∀ x ∈ S, I.card * (omissions I a x - omissions I b x) ≤
      (omissions I a x + omissions I b x) * (omissions I a x - omissions I b x) := by
    intro x hx
    by_cases hz : omissions I b x < omissions I a x
    · exact Nat.mul_le_mul_right _ (hq x hx hz)
    · simp [Nat.sub_eq_zero_of_le (le_of_not_gt hz)]
  intro x hx hz
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hz) ((sum_eq_sum_iff_of_le hle).mp h x hx)

theorem common_directions (hab : ∀ i ∈ I, a i ⊆ b i)
    (he : ∀ i ∈ I, (b i \ a i).card = d)
    (hj : ∀ i ∈ I, ∀ j ∈ I, ((b i ∪ b j) \ (a i ∪ a j)).card ≤ d)
    {k : ι} (hk : k ∈ I) (htop : ∀ i ∈ I, b i ⊆ b k)
    (hq : ∀ x ∈ b k, omissions I b x < omissions I a x → I.card ≤ omissions I a x + omissions I b x) :
    ∀ i ∈ I, b i \ a i = b k \ a k := by
  have hsame := equal_width hab htop he hj hq
  have havoid : ∀ x ∈ b k \ a k, ∀ i ∈ I, x ∉ a i := by
    intro x hx i hi
    have hh := hsame k hk i hi
    rw [union_eq_left.mpr (htop i hi)] at hh
    have hsub : b k \ (a k ∪ a i) ⊆ b k \ a k := sdiff_subset_sdiff Subset.rfl subset_union_left
    have h := eq_of_subset_of_card_le hsub ((he k hk).trans hh.symm).le
    rw [← h] at hx
    exact fun hxi => (mem_sdiff.mp hx).2 (mem_union_right _ hxi)
  intro i hi
  symm
  refine eq_of_subset_of_card_le ?_ ((he i hi).trans (he k hk).symm).le
  intro x hx
  have ha : omissions I a x = I.card := card_filter_eq_iff.mpr (havoid x hx)
  have hb : omissions I b x < I.card := by
    apply lt_of_le_of_ne (card_filter_le _ _)
    intro heq
    exact (card_filter_eq_iff.mp heq k hk) (mem_sdiff.mp hx).1
  have hsum := equal_omissions hab htop he hj hq x (mem_sdiff.mp hx).1 (hb.trans_eq ha.symm)
  have hbi : x ∈ b i := by
    by_contra hn
    have : 0 < omissions I b x := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hn⟩⟩
    omega
  exact mem_sdiff.mpr ⟨hbi, havoid x hx i hi⟩

end Frankl
