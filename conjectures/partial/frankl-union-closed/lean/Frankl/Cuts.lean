module

public import Frankl.Obstruction

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

theorem project_ne {y : α} (hy : 0 < degree (project F x) y) : y ≠ x := by
  rw [degree_pos, project_ground] at hy
  exact (mem_erase.mp hy).1

theorem Smallest.lower_pair (h : Smallest F) (hx : x ∈ ground F) {y : α}
    (hy : 0 < degree (lower F x) y) : 0 < degree (pairs F x) y := by
  obtain ⟨A, hA, hyA⟩ := mem_ground.mp (degree_pos.mp hy)
  obtain ⟨B, hb⟩ := h.has_pair hx
  obtain ⟨ha, hxA, _⟩ := mem_lower.mp hA
  exact degree_pos.mpr (mem_ground.mpr ⟨B ∪ A, pairs_absorb h.closed hb ha hxA,
    mem_union_right _ hyA⟩)

theorem Smallest.project_max (h : Smallest F) (hx : x ∈ ground F) :
    ∃ y, (∀ z, degree (project F x) z ≤ degree (project F x) y) ∧
      (project F x).card ≤ 2 * degree (project F x) y ∧
      degree (project F x) y + 1 < (project F x).card := by
  obtain ⟨w, hw, hw'⟩ := h.projection_witness hx
  have hwg : w ∈ ground (project F x) := by rwa [project_ground]
  obtain ⟨y, hy, hm⟩ := (ground (project F x)).exists_max_image (degree (project F x)) ⟨w, hwg⟩
  have hg : ∀ z, degree (project F x) z ≤ degree (project F x) y := by
    intro z
    by_cases hz : 0 < degree (project F x) z
    · exact hm z (degree_pos.mp hz)
    · omega
  have hyx := project_ne (degree_pos.mpr hy)
  have hc := project_card F x
  have hn := project_degree (mem_erase.mp hw).1 F
  have hd := hg w
  have hm' : (project F x).card ≤ 2 * degree (project F x) y := by omega
  have hl := lower_surplus h.toCounterexample hyx
  have hp := h.lower_pair hx (show 0 < degree (lower F x) y by omega)
  have hd' := project_degree hyx F
  have := h.small x
  have := h.small y
  have := pairs_le F x
  exact ⟨y, hg, hm', by omega⟩

theorem lower_joint (h : SupClosed (↑F : Set (Finset α))) {y : α} {T : Finset α}
    (ha : ∀ z ∈ T, degree (pairs F x) z < (pairs F x).card)
    (hb : ∀ B ∈ pairs F x, y ∈ B → T ⊆ B) :
    degree (lower F x) y ≤ (joint (project F x) T).card := by
  apply card_le_card
  intro A hA
  obtain ⟨hA', hyA⟩ := mem_filter.mp hA
  refine mem_joint.mpr ⟨lower_project _ _ hA', y, hyA, ?_⟩
  intro B hB hba hyB z hz
  obtain ⟨haB, hxB, _⟩ := mem_lower.mp (lower_down h hA' hB hba)
  obtain ⟨C, hC, hnc⟩ := exists_mem_notMem_of_card_lt_card (ha z hz)
  have hzC : z ∉ C := fun he => hnc (mem_filter.mpr ⟨hC, he⟩)
  have hzcb := hb (C ∪ B) (pairs_absorb h hC haB hxB) (mem_union_right _ hyB) hz
  exact (mem_union.mp hzcb).resolve_left hzC

theorem Smallest.cut (h : Smallest F) (hx : x ∈ ground F) :
    ∃ y c t, (∀ z, degree (project F x) z ≤ degree (project F x) y) ∧
      c < degree (project F x) y ∧
      c + degree (project F x) y + 1 = (project F x).card + t ∧
      (joint (project F x) (over (project F x) c)).card ≤ t ∧
      (∀ w ∈ over (project F x) c, degree (pairs F x) w < (pairs F x).card) ∧
      ∀ z, z ∈ over (project F x) c ∨ t < degree (lower F x) z →
        ∃ w ∈ over (project F x) c, ∃ B ∈ pairs F x, z ∈ B ∧ w ∉ B := by
  obtain ⟨y, hm, hy, hy'⟩ := h.project_max hx
  let r := (project F x).card - degree (project F x) y - 1
  let n := degree (project F x) y - r
  have hc := project_card F x
  have hr : 0 < r := by unfold r; omega
  have he : (project F x).card = 2 * r + 1 + n := by unfold n r; omega
  have hb : ∀ z, degree (project F x) z ≤ r + n := fun z => by
    have := hm z
    unfold n
    omega
  have hs : 2 * r + 1 < F.card := by unfold r; omega
  obtain ⟨t, ht, hj⟩ := h.obstruction (project_closed h.closed x) hr hs he hb
  let c := r + t
  have hd : c < degree (project F x) y := by unfold c; unfold n at ht; omega
  have heq : c + degree (project F x) y + 1 = (project F x).card + t := by unfold c r; omega
  have hyx := project_ne (show 0 < degree (project F x) y by omega)
  have hpy := project_degree hyx F
  have hsy := h.small y
  have ha : ∀ w ∈ over (project F x) c, degree (pairs F x) w < (pairs F x).card := by
    intro w hw
    have hw' := mem_over.mp hw
    have := project_degree (project_ne (show 0 < degree (project F x) w by omega)) F
    have := h.small w
    omega
  refine ⟨y, c, t, hm, hd, heq, hj, ha, ?_⟩
  intro z hz
  by_contra hn
  have hinc : ∀ B ∈ pairs F x, z ∈ B → over (project F x) c ⊆ B := by
    intro B hB hzB w hw
    by_contra hnw
    exact hn ⟨w, hw, B, hB, hzB, hnw⟩
  have hl := (lower_joint h.closed ha hinc).trans hj
  have hz' := mem_over.mp (hz.resolve_right hl.not_gt)
  have hzx := project_ne (show 0 < degree (project F x) z by omega)
  have hpz : degree (pairs F x) z ≤ degree (pairs F x) y := by
    apply card_le_card
    intro B hB
    obtain ⟨hB', hzB⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨hB', hinc B hB' hzB (mem_over.mpr hd)⟩
  have := lower_degree hzx F
  have := project_degree hzx F
  have := h.small x
  omega

theorem Smallest.incomparable (h : Smallest F) (hx : x ∈ ground F) :
    ∃ y z : α, (∃ A ∈ pairs F x, y ∈ A ∧ z ∉ A) ∧ (∃ B ∈ pairs F x, z ∈ B ∧ y ∉ B) ∧
      ∀ w, (∀ a, degree (project F x) a ≤ degree (project F x) w) →
        (project F x).card ≤ degree (project F x) y + degree (project F x) w ∧
        (project F x).card ≤ degree (project F x) z + degree (project F x) w := by
  obtain ⟨v, c, t, _, hv, he, _, _, hcut⟩ := h.cut hx
  obtain ⟨y, hy, hm⟩ := (over (project F x) c).exists_min_image (degree (pairs F x))
    ⟨v, mem_over.mpr hv⟩
  obtain ⟨z, hz, A, ha, hya, hza⟩ := hcut y (Or.inl hy)
  have he' : ∃ B ∈ pairs F x, z ∈ B ∧ y ∉ B := by
    by_contra hn
    have hss : (pairs F x).filter (fun B => z ∈ B) ⊂ (pairs F x).filter (fun B => y ∈ B) := by
      constructor
      · intro B hB
        obtain ⟨hB', hzB⟩ := mem_filter.mp hB
        exact mem_filter.mpr ⟨hB', Classical.byContradiction fun hny => hn ⟨B, hB', hzB, hny⟩⟩
      · intro hsub
        exact hza (mem_filter.mp (hsub (mem_filter.mpr ⟨ha, hya⟩))).2
    exact (hm z hz).not_gt (card_lt_card hss)
  have hyd := mem_over.mp hy
  have hzd := mem_over.mp hz
  refine ⟨y, z, ⟨A, ha, hya, hza⟩, he', ?_⟩
  intro w hw
  have := hw v
  omega

theorem Smallest.pair_bound (h : Smallest F) (hx : x ∈ ground F) :
    5 ≤ (pairs F x).card := by
  obtain ⟨y, c, t, hm, hy, _, _, _, hcut⟩ := h.cut hx
  obtain ⟨z, hz, A, ha, hya, hza⟩ := hcut y (Or.inl (mem_over.mpr hy))
  obtain ⟨_, _, B, hb, hzb, _⟩ := hcut z (Or.inl hz)
  have he : A ≠ A ∪ B := by
    intro he
    exact hza ((union_eq_left.mp he.symm) hzb)
  have hd : 1 < degree (pairs F x) y :=
    one_lt_card.mpr ⟨A, mem_filter.mpr ⟨ha, hya⟩, A ∪ B,
      mem_filter.mpr ⟨pairs_closed h.closed x ha hb, mem_union_left _ hya⟩, he⟩
  have := project_card F x
  have := project_degree (project_ne (show 0 < degree (project F x) y by omega)) F
  have := h.small y
  have hj : (project F x).card ≤ 2 * degree (project F x) y := by
    obtain ⟨w, _, hw, _⟩ := h.project_max hx
    have := (show ∀ z, degree (project F x) z ≤ degree (project F x) y from hm) w
    omega
  omega

end Frankl
