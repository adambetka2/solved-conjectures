module

public import Conway99.TipLinks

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

variable {l : Form W} (n : l ≠ 0) (s : (F.fiber l).card = 3)
include n s

lemma miss_card (m : y ∈ F.fiber l) :
    (F.fiber (-l) \ tips G y x).card = 1 := by
  rw [card_sdiff_of_subset (F.tips_fiber m),
    tips_card F.graph (reverse (F.outer (F.fiber_active n m))), ← F.balanced n,s]

lemma miss (m : y ∈ F.fiber l) : ∃ v ∈ F.fiber (-l), v ∉ tips G y x := by
  obtain ⟨v,p⟩ := card_pos.mp (by rw [F.miss_card n s m]; decide :
    0 < (F.fiber (-l) \ tips G y x).card)
  exact ⟨v,mem_sdiff.mp p⟩

lemma off_pair (m : y ∈ F.fiber l) (k : u ∈ F.fiber l) (d : y ≠ u)
    (b : v ∈ F.fiber (-l)) (e : v ∉ tips G y x) : v ∈ tips G u x := by
  have a := F.miss_card (neg_ne_zero.mpr n) ((F.balanced n).symm.trans s) b
  rw [neg_neg] at a
  by_contra r
  exact d (card_le_one.mp a.le _ (mem_sdiff.mpr ⟨m,fun j => e (tip_swap j)⟩)
    _ (mem_sdiff.mpr ⟨k,fun j => r (tip_swap j)⟩))

lemma no_three (large : 11 ≤ Module.finrank (ZMod 3) (labels G)) : False := by
  obtain ⟨y,u,w,yu,yw,uw,e⟩ := card_eq_three.mp s
  have a : y ∈ F.fiber l := by rw [e]; simp
  have b : u ∈ F.fiber l := by rw [e]; simp
  have c : w ∈ F.fiber l := by rw [e]; simp
  obtain ⟨v,r,m⟩ := F.miss n s a
  obtain ⟨t,i,j⟩ := F.miss n s b
  obtain ⟨z,g,k⟩ := F.miss n s c
  have yz := F.off_pair n s c a yw.symm g k
  have uz := F.off_pair n s c b uw.symm g k
  have uv := F.off_pair n s a b yu r m
  have wv := F.off_pair n s a c yw r m
  have wt := F.off_pair n s b c uw i j
  have yt := F.off_pair n s b a yu.symm i j
  have yp := F.outer (F.fiber_active n a)
  have up := F.outer (F.fiber_active n b)
  have wp := F.outer (F.fiber_active n c)
  have tz : t ≠ z := fun f => j (f.symm ▸ uz)
  have zv : z ≠ v := fun f => m (f ▸ yz)
  have zw : z ≠ w := fun f => neg_ne n ((F.mem_fiber.mp c).symm.trans (by
    rw [← f]; exact F.mem_fiber.mp g))
  exact TipLink.forbidden F.graph large (TipLink.make F.graph yp yz)
    (TipLink.make F.graph up uz).flip (TipLink.make F.graph up uv)
    (TipLink.make F.graph wp wv).flip (TipLink.make F.graph wp wt) (TipLink.make F.graph yp yt).flip
    yu yw.symm tz zv zw m k (fun r => j (tip_swap r))

end Conway99.Ternary.Star
