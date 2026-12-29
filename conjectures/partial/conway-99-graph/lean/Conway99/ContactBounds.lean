module

public import Conway99.InactiveSites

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

omit [Fintype W]

noncomputable def opposites (y : V) := G.neighborFinset y ∩ F.fiber (-F.ev y)

lemma mem_opposites : z ∈ F.opposites y ↔ G.Adj y z ∧ F.ev z = -F.ev y := by
  simp [opposites,F.mem_fiber]

lemma common_bound (h : G.IsSRGWith 99 14 1 2) (n : y ≠ z) :
    (Diagonal.common G y z).card ≤ 2 := by
  by_cases a : G.Adj y z
  · rw [one h a]; decide
  · rw [two h (mem_across.mpr ⟨n,a⟩)]

lemma common_pair (h : G.IsSRGWith 99 14 1 2) (n : y ≠ z) (m : a ≠ b)
    (ya : G.Adj y a) (za : G.Adj z a) (yb : G.Adj y b) (zb : G.Adj z b)
    (yu : G.Adj y u) (zu : G.Adj z u) : u = a ∨ u = b := by
  have p : ({a,b} : Finset V) ⊆ Diagonal.common G y z :=
    insert_subset (mem_common.mpr ⟨ya,za⟩) (singleton_subset_iff.mpr (mem_common.mpr ⟨yb,zb⟩))
  have q := eq_of_subset_of_card_le p (by rw [card_pair m]; exact common_bound h n)
  have f := mem_common.mpr ⟨yu,zu⟩
  rw [← q] at f
  simpa using f

lemma blank_lower (y : V) : (F.blanks y).card ≤ (F.opposites y).card := by
  have b : ∀ z ∈ F.blanks y, ∃ u ∈ F.opposites y, G.Adj z u := by
    intro z n
    obtain ⟨q,r⟩ := mem_sdiff.mp n
    have yz := (G.mem_neighborFinset _ _).mp q
    obtain ⟨u,yu,zu⟩ := triangle F.graph yz
    have p := F.line yz yu zu
    rw [not_iff_not.mpr F.mem_active, not_ne_iff] at r
    rw [r,add_zero] at p
    exact ⟨u,F.mem_opposites.mpr ⟨yu,eq_neg_of_add_eq_zero_right p⟩,zu⟩
  choose! f hf af using b
  refine card_le_card_of_injOn f (fun z hz => hf z hz) ?_
  intro a ha b hb q
  exact unique F.graph (F.mem_opposites.mp (hf a ha)).1
    ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp ha).1) (af a ha).symm
    ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hb).1) (by rw [q]; exact (af b hb).symm)

lemma hole_eq (m : y ∈ F.active) : (F.opposites y).card = 2 + (F.holes y).card := by
  have s : Diagonal.common G x y ∪ F.holes y ⊆ F.blanks y := by
    intro z n
    rcases mem_union.mp n with p|p
    · obtain ⟨xz,yz⟩ := mem_common.mp p
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr yz,fun a => F.mem_active.mp a (F.near xz)⟩
    obtain ⟨k,r⟩ := mem_inter.mp p
    exact mem_sdiff.mpr ⟨r,(mem_sdiff.mp k).2⟩
  have d : Disjoint (Diagonal.common G x y) (F.holes y) := by
    exact disjoint_left.mpr fun _ a b => (mem_across.mp (F.mem_inactive.mp (F.mem_holes.mp b).1).1).2
      (mem_common.mp a).1
  have u := card_le_card s
  rw [card_union_of_disjoint d,two F.graph (F.outer m)] at u
  exact le_antisymm ((F.opposite_count y).trans (F.hole_bound m)) (u.trans (F.blank_lower y))

omit [DecidableEq V] in
lemma fiber_active {l : Form W} (n : l ≠ 0) (m : y ∈ F.fiber l) : y ∈ F.active :=
  F.mem_active.mpr (by rw [F.mem_fiber.mp m]; exact n)

lemma opposite_sub {l : Form W} (m : y ∈ F.fiber l) : F.opposites y ⊆ F.fiber (-l) := by
  unfold opposites
  rw [F.mem_fiber.mp m]
  exact inter_subset_right

lemma hole_one {l : Form W} (n : l ≠ 0) (m : y ∈ F.fiber l) :
    2 + (F.holes y).card ≤ (F.fiber l).card := by
  have a := card_le_card (F.opposite_sub m)
  rwa [← F.balanced n,F.hole_eq (F.fiber_active n m)] at a

lemma opposite_inter {l : Form W} (n : l ≠ 0) (m : y ∈ F.fiber l) (k : z ∈ F.fiber l) :
    4 + (F.holes y).card + (F.holes z).card ≤
    (F.fiber l).card + (F.opposites y ∩ F.opposites z).card := by
  have a := card_le_card (union_subset (F.opposite_sub m) (F.opposite_sub k))
  rw [← F.balanced n] at a
  have b := card_union_add_card_inter (F.opposites y) (F.opposites z)
  rw [F.hole_eq (F.fiber_active n m), F.hole_eq (F.fiber_active n k)] at b
  omega

lemma opposite_common (y z : V) : F.opposites y ∩ F.opposites z ⊆ Diagonal.common G y z := by
  intro u m
  obtain ⟨a,b⟩ := mem_inter.mp m
  exact mem_common.mpr ⟨(F.mem_opposites.mp a).1, (F.mem_opposites.mp b).1⟩

lemma hole_two {l : Form W} (n : l ≠ 0) (m : y ∈ F.fiber l) (k : z ∈ F.fiber l) (e : y ≠ z) :
    2 + (F.holes y).card + (F.holes z).card ≤ (F.fiber l).card := by
  have := F.opposite_inter n m k
  have := (card_le_card (F.opposite_common y z)).trans (common_bound F.graph e)
  omega

lemma contacts_two {l : Form W} (n : l ≠ 0) (s : (F.fiber l).card = 2) : F.contacts l = 0 :=
  sum_eq_zero fun _ m => by have := F.hole_one n m; omega

lemma contacts_three {l : Form W} (n : l ≠ 0) (s : (F.fiber l).card = 3) : F.contacts l ≤ 1 := by
  by_cases c : ∃ y ∈ F.fiber l, 0 < (F.holes y).card
  · obtain ⟨y,m,r⟩ := c
    unfold contacts
    rw [sum_eq_single_of_mem y m (fun _ k e => by have := F.hole_two n k m e; omega)]
    have := F.hole_one n m
    omega
  push Not at c
  exact (sum_eq_zero fun y m => Nat.eq_zero_of_le_zero (c y m)).le.trans (by decide)

lemma contacts_four {l : Form W} (n : l ≠ 0) (s : (F.fiber l).card = 4) (q : 4 ≤ F.contacts l) :
    ∀ y ∈ F.fiber l, (F.holes y).card = 1 := by
  have b (y : V) (m : y ∈ F.fiber l) : (F.holes y).card ≤ 1 := by
    by_contra! p
    unfold contacts at q
    rw [sum_eq_single_of_mem y m (fun _ k e => by have := F.hole_two n k m e; omega)] at q
    have := F.hole_one n m
    omega
  intro y m
  by_contra e
  have g : F.contacts l < ∑ _y ∈ F.fiber l, 1 := sum_lt_sum b ⟨y,m,lt_of_le_of_ne (b y m) e⟩
  rw [sum_const, smul_eq_mul, s] at g
  omega

end Conway99.Ternary.Star
