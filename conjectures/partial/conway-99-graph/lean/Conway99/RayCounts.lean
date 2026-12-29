module

public import Conway99.MixedLines

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary.Star

open Finset Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z a b u v w : V} {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [Fintype W]

variable (F : Star G x W)

noncomputable def blanks (y : V) := G.neighborFinset y \ F.active

noncomputable def holes (y : V) := (across G x \ F.active) ∩ G.neighborFinset y

omit [Fintype W] in
lemma hole_bound (m : y ∈ F.active) : (F.blanks y).card ≤ 2 + (F.holes y).card := by
  have b : F.blanks y ⊆ Diagonal.common G y x ∪ F.holes y := by
    intro z hz
    obtain ⟨e,n⟩ := mem_sdiff.mp hz
    have yz := (G.mem_neighborFinset _ _).mp e
    by_cases q : G.Adj x z
    · exact mem_union.mpr (Or.inl (mem_common.mpr ⟨yz,q⟩))
    have zx : x ≠ z := by
      intro t
      subst z
      exact (mem_across.mp (F.outer m)).2 yz.symm
    exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨mem_sdiff.mpr
      ⟨mem_across.mpr ⟨zx,q⟩,n⟩,e⟩))
  have g := (card_le_card b).trans (card_union_le _ _)
  rwa [two F.graph (reverse (F.outer m))] at g

lemma some_few (large : 4 ≤ Module.finrank (ZMod 3) W) : ∃ y ∈ F.active, (F.blanks y).card ≤ 3 := by
  have a : ∑ y ∈ F.active, (F.holes y).card ≤ (across G x \ F.active).card * 14 := by
    have b (y : V) : (F.holes y).card =
        ∑ z ∈ across G x \ F.active, if G.Adj z y then 1 else 0 := by
      rw [← card_filter]
      congr 1
      ext z
      simp [holes, _root_.SimpleGraph.adj_comm]
    simp_rw [b]
    rw [sum_comm]
    refine le_trans (sum_le_sum (g := fun _ => 14) ?_) (by simp)
    intro z _
    rw [← card_filter]
    have s : F.active.filter (G.Adj z) ⊆ G.neighborFinset z :=
      fun _ h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
    simpa [F.graph.regular z] using card_le_card s
  rw [card_sdiff_of_subset (show F.active ⊆ across G x from fun _ => F.outer),
    count_across F.graph] at a
  by_contra! h
  have b := sum_le_sum (s := F.active) (f := fun _ => 2) (g := fun y => (F.holes y).card)
    (fun y m => by have := F.hole_bound m; have := h y m; omega)
  rw [sum_const, smul_eq_mul] at b
  have := F.active_min (by omega)
  omega

omit [Fintype W] in
lemma opposite_count (y : V) : (G.neighborFinset y ∩ F.fiber (-F.ev y)).card ≤
    (F.blanks y).card := by
  classical
  let S := G.neighborFinset y ∩ F.fiber (-F.ev y)
  have e : ∀ z ∈ S, ∃ a ∈ F.blanks y, G.Adj z a := by
    intro z hz
    obtain ⟨m,n⟩ := mem_inter.mp hz
    have yz := (G.mem_neighborFinset _ _).mp m
    obtain ⟨a,ya,za⟩ := triangle F.graph yz
    have t := F.line yz ya za
    rw [F.mem_fiber.mp n, add_neg_cancel, zero_add] at t
    exact ⟨a,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ya, fun h => F.mem_active.mp h t⟩,za⟩
  choose! f hf af using e
  refine card_le_card_of_injOn f (fun z hz => hf z hz) ?_
  intro a ha b hb q
  exact unique F.graph ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hf a ha)).1)
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1) (af a ha).symm
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1) (by rw [q]; exact (af b hb).symm)

omit [Fintype W] in
lemma same_count (y : V) : (G.neighborFinset y ∩ F.fiber (F.ev y)).card + 1 ≤
    (F.fiber (F.ev y)).card := by
  have a : insert y (G.neighborFinset y ∩ F.fiber (F.ev y)) ⊆ F.fiber (F.ev y) :=
    insert_subset (F.mem_fiber.mpr rfl) inter_subset_right
  simpa using card_le_card a

omit [Fintype W] in
lemma ray_bound (y : V) : 14 ≤ 2 * (F.blanks y).card +
    (G.neighborFinset y ∩ F.fiber (F.ev y)).card + (F.rays y).card := by
  let B := F.blanks y
  let O := G.neighborFinset y ∩ F.fiber (-F.ev y)
  let E := G.neighborFinset y ∩ F.fiber (F.ev y)
  have b : G.neighborFinset y ⊆ B ∪ O ∪ E ∪ F.rays y := by
    intro z hz
    by_cases m : z ∈ F.active
    · by_cases d : F.dir y = F.dir z
      · rcases F.mem_dir.mp (F.dir_eq.mpr d.symm) with e|e
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
            (mem_inter.mpr ⟨hz,F.mem_fiber.mpr e⟩))))
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr
          (Or.inr (mem_inter.mpr ⟨hz,F.mem_fiber.mpr e⟩))))))
      exact mem_union.mpr (Or.inr (F.mem_rays.mpr ⟨(G.mem_neighborFinset _ _).mp hz,m,d⟩))
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr
      (Or.inl (mem_sdiff.mpr ⟨hz,m⟩))))))
  have h := (card_le_card b).trans (card_union_le _ _)
  rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, F.graph.regular y] at h
  have := card_union_le (B ∪ O) E
  have := card_union_le B O
  have k : O.card ≤ B.card := F.opposite_count y
  change 14 ≤ 2 * B.card + E.card + (F.rays y).card
  omega

variable (large : 4 ≤ Module.finrank (ZMod 3) W)
include large

lemma tight (m : y ∈ F.active) (b : (F.blanks y).card ≤ 3) :
    F.active.card = 84 ∧ (F.dir y).card = 4 := by
  have a := F.ray_bound y
  have h := F.same_count y
  have d := F.dir_max large m
  rw [F.size_dir m] at d
  obtain ⟨z,r⟩ := card_pos.mp (by omega : 0 < (F.rays y).card)
  obtain ⟨w,e⟩ := F.extend m r
  exact e.tight large

lemma full : F.active = across G x := by
  obtain ⟨y,m,b⟩ := F.some_few large
  have h := (F.tight large m b).1
  exact eq_of_subset_of_card_le (fun _ => F.outer) (by rw [h, count_across F.graph])

lemma all_four (m : y ∈ F.active) : (F.dir y).card = 4 := by
  have b := F.hole_bound m
  have h : F.holes y = ∅ := by simp [holes, F.full large]
  rw [h, card_empty] at b
  exact (F.tight large m (by omega)).2

end Conway99.Ternary.Star
