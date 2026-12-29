module

public import Conway99.PlaneGap

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary.Star

open Finset Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z a b u v w : V} {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [Fintype W]

variable (F : Star G x W)
open Plane
open scoped Classical
attribute [local instance] dualType

noncomputable def inactive := across G x \ F.active

noncomputable def contacts (l : Form W) := ∑ y ∈ F.fiber l, (F.holes y).card

omit [Fintype W] in
lemma mem_inactive : y ∈ F.inactive ↔ y ∈ across G x ∧ F.ev y = 0 := by
  simp only [inactive, mem_sdiff, F.mem_active, not_ne_iff]

omit [Fintype W] in
lemma mem_holes : z ∈ F.holes y ↔ z ∈ F.inactive ∧ G.Adj y z := by
  simp [holes,inactive]

omit [Fintype W] in
lemma inactive_eq : F.inactive.card + F.active.card = 84 := by
  rw [inactive, card_sdiff_of_subset (show F.active ⊆ across G x from fun _ => F.outer),
    count_across F.graph, Nat.sub_add_cancel F.active_max]

omit [Fintype W] in
lemma inactive_tips (m : y ∈ F.inactive) : tips G y x ⊆ F.inactive := by
  obtain ⟨p,q⟩ := F.mem_inactive.mp m
  intro z n
  have b := (mem_tips.mp n).1
  have g : x ≠ z := fun e => (mem_across.mp (reverse p)).2 (e ▸ b)
  exact F.mem_inactive.mpr ⟨mem_across.mpr ⟨g,tip_private F.graph (reverse p) n⟩,
    by rw [F.opposite n,q,neg_zero]⟩

omit [Fintype W] in
lemma inactive_pair (m : y ∈ F.inactive) : ∃ a ∈ F.inactive, ∃ b ∈ F.inactive, a ≠ b ∧ ¬ G.Adj a b := by
  have c := tips_card F.graph (reverse (F.mem_inactive.mp m).1)
  obtain ⟨a,b,p,e⟩ := card_eq_two.mp c
  have u : a ∈ tips G y x := by rw [e]; simp
  have v : b ∈ tips G y x := by rw [e]; simp
  refine ⟨a,F.inactive_tips m u,b,F.inactive_tips m v,p,fun ab => ?_⟩
  obtain ⟨ya,s,j,k⟩ := mem_tips.mp u
  have d := unique F.graph ya (mem_tips.mp v).1 ab (mem_common.mp j).1 k
  exact tip_private F.graph (reverse (F.mem_inactive.mp m).1) v (by rw [d]; exact (mem_common.mp j).2)

omit [Fintype W] in
lemma inactive_size (m : y ∈ F.inactive) : 3 ≤ F.inactive.card := by
  have b : insert y (tips G y x) ⊆ F.inactive := insert_subset m (F.inactive_tips m)
  have c := card_le_card b
  rw [card_insert_of_notMem (by simp),tips_card F.graph (reverse (F.mem_inactive.mp m).1)] at c
  exact c

omit [Fintype W] in
lemma hole_exchange :
    ∑ y ∈ F.active, (F.holes y).card = ∑ z ∈ F.inactive, (F.active.filter (G.Adj z)).card := by
  have b (y : V) : F.holes y = F.inactive.filter fun z => G.Adj z y := by
    ext z
    simp [F.mem_holes, _root_.SimpleGraph.adj_comm]
  simp_rw [b,card_filter]
  rw [sum_comm]

omit [Fintype W] in
lemma outer_degree (m : y ∈ F.inactive) :
    12 ≤ (F.active.filter (G.Adj y)).card + (F.holes y).card := by
  have s : G.neighborFinset y ⊆ Diagonal.common G x y ∪ F.active.filter (G.Adj y) ∪ F.holes y := by
    intro z n
    have yz := (G.mem_neighborFinset _ _).mp n
    by_cases q : G.Adj x z
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_common.mpr ⟨q,yz⟩))))
    by_cases k : z ∈ F.active
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨k,yz⟩))))
    have xz : x ≠ z := fun e => (mem_across.mp (F.mem_inactive.mp m).1).2 (by rw [e]; exact yz.symm)
    exact mem_union.mpr (Or.inr (F.mem_holes.mpr
      ⟨mem_sdiff.mpr ⟨mem_across.mpr ⟨xz,q⟩,k⟩,yz⟩))
  have b := (card_le_card s).trans (card_union_le _ _)
  have c := card_union_le (Diagonal.common G x y) (F.active.filter (G.Adj y))
  rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,F.graph.regular y] at b
  rw [two F.graph (F.mem_inactive.mp m).1] at c
  omega

omit [Fintype W] in
lemma hole_lower (m : 0 < F.inactive.card) (j : F.inactive.card ≤ 13) :
    (13 - F.inactive.card) * F.inactive.card < ∑ y ∈ F.active, (F.holes y).card := by
  have s (y : V) : F.holes y ⊆ F.inactive.erase y := by
    intro z hz
    obtain ⟨a,b⟩ := F.mem_holes.mp hz
    exact mem_erase.mpr ⟨b.ne.symm,a⟩
  have b : ∑ _y ∈ F.inactive, (13 - F.inactive.card) <
      ∑ y ∈ F.inactive, (F.active.filter (G.Adj y)).card := by
    apply sum_lt_sum
    · intro y n
      have := F.outer_degree n
      have := card_le_card (s y)
      have := card_erase_add_one n
      omega
    obtain ⟨z,k⟩ := card_pos.mp m
    obtain ⟨y,n,u,t,r,q⟩ := F.inactive_pair k
    have e := card_lt_card ((ssubset_iff_of_subset (s y)).mpr
      ⟨u,mem_erase.mpr ⟨r.symm,t⟩,fun h => q (F.mem_holes.mp h).2⟩)
    have := F.outer_degree n
    have := card_erase_add_one n
    have := F.inactive_eq
    refine ⟨y,n,?_⟩
    omega
  rw [F.hole_exchange, Nat.mul_comm]
  rwa [sum_const, smul_eq_mul] at b

lemma contacts_total :
    ∑ l ∈ points (Form W), F.contacts l = ∑ y ∈ F.active, (F.holes y).card := by
  have b (l : Form W) (m : l ∈ points (Form W)) :
      F.fiber l = F.active.filter (fun y => F.ev y = l) := by
    ext y
    simp only [F.mem_fiber,mem_filter,F.mem_active]
    exact (and_iff_right_of_imp fun e => by rw [e]; exact mem_points.mp m).symm
  unfold contacts
  rw [sum_congr rfl fun l m => by rw [b l m]]
  exact sum_fiberwise_of_maps_to (g := F.ev) (fun _ n => mem_points.mpr (F.mem_active.mp n)) _

end Conway99.Ternary.Star
