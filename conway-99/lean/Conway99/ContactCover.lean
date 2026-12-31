module

public import Conway99.ContactLimit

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

structure Dense (l : Form W) : Prop where
  nonzero : l ≠ 0
  corners : F.inactive.card = 4
  shore : (F.fiber l).card = 4
  total : 4 ≤ F.contacts l

namespace Dense

variable {F} {l : Form W} (D : F.Dense l)
include D

lemma single (m : y ∈ F.fiber l) : (F.holes y).card = 1 :=
  F.contacts_four D.nonzero D.shore D.total y m

lemma disjoint (m : y ∈ F.fiber l) (k : z ∈ F.fiber l) (n : y ≠ z) :
    Disjoint (F.holes y) (F.holes z) := by
  have b := F.opposite_inter D.nonzero m k
  rw [D.single m, D.single k, D.shore] at b
  have e := eq_of_subset_of_card_le (F.opposite_common y z)
    ((common_bound F.graph n).trans (by omega))
  apply disjoint_left.mpr
  intro u r t
  obtain ⟨a,p⟩ := F.mem_holes.mp r
  have q := (F.mem_holes.mp t).2
  have j := mem_common.mpr ⟨p,q⟩
  rw [← e] at j
  have c := (F.mem_opposites.mp (mem_inter.mp j).1).2
  rw [(F.mem_inactive.mp a).2,F.mem_fiber.mp m,eq_comm,neg_eq_zero] at c
  exact D.nonzero c

lemma cover (m : z ∈ F.inactive) : ∃ y ∈ F.fiber l, G.Adj y z := by
  have b : (F.fiber l).biUnion F.holes ⊆ F.inactive := by
    intro u a
    obtain ⟨_,_,p⟩ := mem_biUnion.mp a
    exact (F.mem_holes.mp p).1
  have e := eq_of_subset_of_card_le b (by
    rw [D.corners,card_biUnion (fun _ a _ c => D.disjoint a c)]
    exact D.total)
  rw [← e] at m
  obtain ⟨y,k,p⟩ := mem_biUnion.mp m
  exact ⟨y,k,(F.mem_holes.mp p).2⟩

lemma triplet (m : y ∈ F.fiber l) : (F.opposites y).card = 3 := by
  rw [F.hole_eq (F.fiber_active D.nonzero m),D.single m]

lemma overlap (m : y ∈ F.fiber l) (n : z ∈ F.fiber l) :
    ∃ u ∈ F.opposites y, u ∈ tips G z x := by
  have b := card_le_card (union_subset (F.opposite_sub m) (F.tips_fiber n))
  rw [← F.balanced D.nonzero, D.shore] at b
  have q := card_union_add_card_inter (F.opposites y) (tips G z x)
  rw [D.triplet m, tips_card F.graph (reverse (F.outer (F.fiber_active D.nonzero n)))] at q
  obtain ⟨u,k⟩ := card_pos.mp (by omega : 0 < (F.opposites y ∩ tips G z x).card)
  exact ⟨u,mem_inter.mp k⟩

variable (c : labels G)
  (zero : ∀ y ∈ F.fiber l, ∀ p ∈ Diagonal.common G x y, c.val p = 0)
include zero

omit D in
lemma tip_value (m : y ∈ F.fiber l) (n : u ∈ tips G y x) : c.val u = -c.val y := by
  obtain ⟨yu,p,k,up⟩ := mem_tips.mp n
  obtain ⟨yp,xp⟩ := mem_common.mp k
  have b := line_sum c yu.symm up yp
  rw [zero y m p (mem_common.mpr ⟨xp,yp⟩),add_zero] at b
  exact eq_neg_of_add_eq_zero_left b

lemma opposite_value (m : y ∈ F.fiber l) (a : z ∈ F.inactive) (e : G.Adj y z)
    (j : c.val z = 0) (n : u ∈ F.opposites y) : c.val u = -c.val y := by
  obtain ⟨yu,r⟩ := F.mem_opposites.mp n
  obtain ⟨p,yp,up⟩ := triangle F.graph yu
  by_cases k : G.Adj x p
  · exact tip_value c zero m (mem_tips.mpr ⟨yu,p,mem_common.mpr ⟨yp,k⟩,up⟩)
  have f := F.line yu yp up
  rw [r,add_neg_cancel,zero_add] at f
  have xp : x ≠ p := fun w =>
    (mem_across.mp (F.outer (F.fiber_active D.nonzero m))).2 (by rw [w]; exact yp.symm)
  have t := card_le_one.mp (D.single m).le p (F.mem_holes.mpr
    ⟨F.mem_inactive.mpr ⟨mem_across.mpr ⟨xp,k⟩,f⟩,yp⟩) z (F.mem_holes.mpr ⟨a,e⟩)
  have b := line_sum c yu.symm up yp
  rw [t,j,add_zero] at b
  exact eq_neg_of_add_eq_zero_left b

lemma vanishing (a : z ∈ F.inactive) (j : c.val z = 0) :
    ∀ w ∈ F.inactive, c.val w = 0 := by
  obtain ⟨y,m,e⟩ := D.cover a
  have K (v : V) (q : v ∈ F.fiber l) : c.val v = c.val y := by
    obtain ⟨u,r,s⟩ := D.overlap m q
    exact neg_injective ((tip_value c zero q s).symm.trans (D.opposite_value c zero m a e j r))
  intro w b
  obtain ⟨v,n,f⟩ := D.cover b
  obtain ⟨u,vu,wu⟩ := triangle F.graph f
  have g := F.line f.symm wu vu
  rw [(F.mem_inactive.mp b).2,zero_add,F.mem_fiber.mp n] at g
  have t : u ∈ F.fiber (-l) := F.mem_fiber.mpr (eq_neg_of_add_eq_zero_right g)
  have p := tips_card F.graph (reverse (F.outer (F.fiber_active (neg_ne_zero.mpr D.nonzero) t)))
  obtain ⟨r,h⟩ := card_pos.mp (by omega : 0 < (tips G u x).card)
  have sr := F.tips_fiber t h
  rw [neg_neg] at sr
  have d := line_sum c vu f wu.symm
  rw [tip_value c zero sr (tip_swap h), K _ sr, K _ n, add_neg_cancel, zero_add] at d
  exact d

end Dense

end Conway99.Ternary.Star
