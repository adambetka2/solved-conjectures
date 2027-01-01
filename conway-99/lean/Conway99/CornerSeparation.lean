module

public import Conway99.CornerAxes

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

lemma same_parent (m : z ∈ F.inactive) (n : y ∈ F.active) (yz : G.Adj y z)
    (za : G.Adj z a) (xa : G.Adj x a) : ¬ G.Adj y a := by
  intro ya
  have t := mem_tips.mpr ⟨yz.symm,a,mem_common.mpr ⟨za,xa⟩,ya⟩
  exact F.mem_active.mp n (F.mem_inactive.mp (F.inactive_tips m t)).2

lemma other_parent (m : z ∈ F.inactive) (n : y ∈ F.active) (yz : G.Adj y z)
    (za : G.Adj z a) (xa : G.Adj x a) (xb : G.Adj x b) (ab : G.Adj a b)
    (cover : ∀ u ∈ F.inactive, G.Adj u a ∨ G.Adj u b) : ¬ G.Adj y b := by
  obtain ⟨v,t,va⟩ := F.tip_join za xa
  have s := tips_card F.graph (reverse (F.mem_inactive.mp m).1)
  obtain ⟨u,i,e⟩ := exists_mem_ne (by omega : 1 < (tips G z x).card) v
  have j := F.inactive_tips m i
  have zu := (mem_tips.mp i).1
  have g : ¬ G.Adj u a := fun ua => e (unique F.graph za zu ua.symm (mem_tips.mp t).1 va.symm)
  have ub := (cover u j).resolve_left g
  have zb : z ≠ b := fun e => (mem_across.mp (F.mem_inactive.mp m).1).2 (by rw [e]; exact xb)
  intro yb
  have au : a ≠ u := fun h => (mem_across.mp (F.mem_inactive.mp j).1).2 (by rw [← h]; exact xa)
  rcases common_pair F.graph zb au za ab.symm zu ub.symm yz.symm yb.symm with r|r
  · exact (mem_across.mp (F.outer n)).2 (by rw [r]; exact xa)
  · exact F.mem_active.mp n (by rw [r]; exact (F.mem_inactive.mp j).2)

lemma exterior_zero (k : F.inactive.card = 4) {c : labels G} (p : Axis G x a c)
    (m : z ∈ F.inactive) (za : G.Adj z a)
    (n : y ∈ F.active) (r : u ∈ F.holes y) (t : v ∈ Diagonal.common G x y) : c.val v = 0 := by
  obtain ⟨b,xb,ab,f⟩ := F.parent_cover k p m za
  obtain ⟨i,yu⟩ := F.mem_holes.mp r
  obtain ⟨xv,yv⟩ := mem_common.mp t
  have g : ¬ G.Adj y a ∧ ¬ G.Adj y b := by
    rcases f u i with e|e
    · exact ⟨F.same_parent i n yu e p.parent,F.other_parent i n yu e p.parent xb ab f⟩
    · exact ⟨F.other_parent i n yu e xb p.parent ab.symm (fun _ m => (f _ m).symm),
        F.same_parent i n yu e xb⟩
  apply p.away v xv
  · exact fun e => g.1 (by rw [e]; exact yv)
  exact fun av => g.2 (by rw [unique F.graph p.parent xb ab xv av]; exact yv)

namespace Dense

variable {F} {l : Form W} (D : F.Dense l)
include D

lemma exterior {c : labels G} (p : Axis G x a c) (m : z ∈ F.inactive) (za : G.Adj z a) :
    ∀ y ∈ F.fiber l, ∀ b ∈ Diagonal.common G x y, c.val b = 0 := by
  intro y e b t
  obtain ⟨u,r⟩ := card_pos.mp (by rw [D.single e]; decide : 0 < (F.holes y).card)
  exact F.exterior_zero D.corners p m za (F.fiber_active D.nonzero e) r t

lemma parent_zero (m : z ∈ F.inactive) (c : labels G)
    (zero : ∀ y ∈ F.fiber l, ∀ b ∈ Diagonal.common G x y, c.val b = 0)
    (e : c.val z = 0) (t : a ∈ Diagonal.common G x z) : c.val a = 0 := by
  obtain ⟨xa,za⟩ := mem_common.mp t
  obtain ⟨v,i,va⟩ := F.tip_join za xa
  have q := line_sum c (mem_tips.mp i).1 za va
  rwa [e,D.vanishing c zero m e _ (F.inactive_tips m i),zero_add,zero_add] at q

lemma exclude (large : 11 ≤ Module.finrank (ZMod 3) (labels G)) : False := by
  obtain ⟨z,m⟩ := card_pos.mp (by rw [D.corners]; decide : 0 < F.inactive.card)
  obtain ⟨a,b,n,e⟩ := card_eq_two.mp (two F.graph (F.mem_inactive.mp m).1)
  have i : a ∈ Diagonal.common G x z := by rw [e]; simp
  have j : b ∈ Diagonal.common G x z := by rw [e]; simp
  obtain ⟨xa,za⟩ := mem_common.mp i
  obtain ⟨xb,zb⟩ := mem_common.mp j
  obtain ⟨c,p⟩ := free_axis F.graph large xa
  obtain ⟨g,q⟩ := free_axis F.graph large xb
  have h := D.exterior p m za
  have k := D.exterior q m zb
  by_cases r : c.val z = 0
  · exact one_ne_zero (p.value.symm.trans (D.parent_zero m c h r i))
  let t := g.val z / c.val z
  let f : labels G := g - t • c
  have v (w : V) : f.val w = g.val w - t * c.val w := rfl
  have w : f.val z = 0 := by rw [v,show t * c.val z = g.val z from div_mul_cancel₀ _ r,sub_self]
  have o (y : V) (s : y ∈ F.fiber l) (u : V) (d : u ∈ Diagonal.common G x y) :
      f.val u = 0 := by rw [v,h y s u d,k y s u d,mul_zero,sub_zero]
  have b' := D.parent_zero m f o w j
  rw [v,F.away_parent p m za zb xb n,q.value,mul_zero,sub_zero] at b'
  exact one_ne_zero b'

end Dense

end Conway99.Ternary.Star
