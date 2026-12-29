module

public import Conway99.FreeAxes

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

include F in
lemma tip_join (zp : G.Adj z a) (xp : G.Adj x a) :
    ∃ v ∈ tips G z x, G.Adj v a := by
  obtain ⟨v,zv,pv⟩ := triangle F.graph zp
  exact ⟨v,mem_tips.mpr ⟨zv,a,mem_common.mpr ⟨zp,xp⟩,pv.symm⟩,pv.symm⟩

lemma tips_apart (m : z ∈ F.inactive) (j : u ∈ tips G z x) (k : v ∈ tips G z x)
    : ¬ G.Adj u v := by
  obtain ⟨zu,a,r,s⟩ := mem_tips.mp j
  intro uv
  have b := unique F.graph zu (mem_tips.mp k).1 uv (mem_common.mp r).1 s
  exact tip_private F.graph (reverse (F.mem_inactive.mp m).1) k (by rw [b]; exact (mem_common.mp r).2)

lemma adjacent_tips (k : F.inactive.card = 4) (m : z ∈ F.inactive)
    (j : u ∈ tips G z x) (t : v ∈ tips G z x) (n : u ≠ v) :
    ∃ w ∈ tips G u x, w ∈ tips G v x ∧ w ≠ z := by
  have h := F.tips_apart m j t
  have r : Disjoint (tips G u x ∪ tips G v x) ({u,v} : Finset V) := by
    refine disjoint_left.mpr fun y e f => ?_
    simp only [mem_insert,mem_singleton] at f
    rcases f with rfl|rfl
    · rcases mem_union.mp e with b|b
      · exact (mem_tips.mp b).1.ne rfl
      · exact h (mem_tips.mp b).1.symm
    · rcases mem_union.mp e with b|b
      · exact h (mem_tips.mp b).1
      · exact (mem_tips.mp b).1.ne rfl
  have a := F.inactive_tips m j
  have b := F.inactive_tips m t
  have q := card_le_card (union_subset (union_subset (F.inactive_tips a) (F.inactive_tips b))
    (insert_subset a (singleton_subset_iff.mpr b)))
  rw [card_union_of_disjoint r,card_pair n,k] at q
  have c := card_union_add_card_inter (tips G u x) (tips G v x)
  rw [tips_card F.graph (reverse (F.mem_inactive.mp a).1),
    tips_card F.graph (reverse (F.mem_inactive.mp b).1)] at c
  obtain ⟨w,r',d⟩ := exists_mem_ne (by omega : 1 < (tips G u x ∩ tips G v x).card) z
  exact ⟨w,(mem_inter.mp r').1,(mem_inter.mp r').2,d⟩

lemma away_parent {c : labels G} (p : Axis G x a c) (m : z ∈ F.inactive)
    (za : G.Adj z a) (zb : G.Adj z b) (xb : G.Adj x b) (ab : a ≠ b) : c.val b = 0 :=
  p.away b xb ab (Diagonal.independent F.graph (F.mem_inactive.mp m).1
    (mem_common.mpr ⟨p.parent,za⟩) (mem_common.mpr ⟨xb,zb⟩))

lemma corner_mate (k : F.inactive.card = 4) {c : labels G} (p : Axis G x a c)
    (m : z ∈ F.inactive) (za : G.Adj z a) (v' : v ∈ tips G z x) (va : G.Adj v a) :
    ∃ b, G.Adj x b ∧ G.Adj a b ∧ ∃ u ∈ F.inactive, ∃ w ∈ F.inactive,
      u ≠ w ∧ G.Adj u b ∧ G.Adj w b := by
  have s := tips_card F.graph (reverse (F.mem_inactive.mp m).1)
  obtain ⟨u,j,n⟩ := exists_mem_ne (by omega : 1 < (tips G z x).card) v
  obtain ⟨w,i,o,r⟩ := F.adjacent_tips k m j v' n
  obtain ⟨zu,h,d,uh⟩ := mem_tips.mp j
  obtain ⟨zh,xh⟩ := mem_common.mp d
  obtain ⟨uw,b,t,wb⟩ := mem_tips.mp i
  obtain ⟨ub,xb⟩ := mem_common.mp t
  obtain ⟨vw,g,f,wg⟩ := mem_tips.mp o
  obtain ⟨vg,xg⟩ := mem_common.mp f
  have zv := (mem_tips.mp v').1
  have vm := F.inactive_tips m v'
  have um := F.inactive_tips m (mem_tips.mpr ⟨zu,h,d,uh⟩)
  have wm := F.inactive_tips vm (mem_tips.mpr ⟨vw,g,f,wg⟩)
  have ah : a ≠ h := fun e => n (unique F.graph za zu (by rw [e]; exact uh.symm) zv va.symm)
  have ag : a ≠ g := fun e => r (unique F.graph va vw (by rw [e]; exact wg.symm) zv.symm za.symm)
  have ch := F.away_parent p m za zh xh ah
  have cg := F.away_parent p vm va vg xg ag
  have l₁ := line_sum c zv za va
  have l₂ := line_sum c zu zh uh
  have l₃ := line_sum c vw vg wg
  have l₄ := line_sum c uw ub wb
  have e : c.val b = -1 := by
    rw [ch] at l₂
    rw [cg] at l₃
    rw [p.value] at l₁
    linear_combination l₄ - l₂ - l₃ + l₁
  exact ⟨b,xb,p.negative xb e,u,um,w,wm,uw.ne,ub,wb⟩

lemma parent_cover (k : F.inactive.card = 4) {c : labels G} (p : Axis G x a c)
    (m : z ∈ F.inactive) (za : G.Adj z a) :
    ∃ b, G.Adj x b ∧ G.Adj a b ∧ ∀ u ∈ F.inactive, G.Adj u a ∨ G.Adj u b := by
  obtain ⟨v,v',va⟩ := F.tip_join za p.parent
  obtain ⟨b,xb,ab,u,i,w,j,n,ub,wb⟩ := F.corner_mate k p m za v' va
  have q (y : V) (hy : y ∈ F.inactive) (ya : G.Adj y a) (yb : G.Adj y b) : False :=
    Diagonal.independent F.graph (F.mem_inactive.mp hy).1
      (mem_common.mpr ⟨p.parent,ya⟩) (mem_common.mpr ⟨xb,yb⟩) ab
  have d : Disjoint ({z,v} : Finset V) {u,w} := by
    have r := F.inactive_tips m v'
    simp [show u ≠ z from fun e => q z m za (by rw [← e]; exact ub),
      show w ≠ z from fun e => q z m za (by rw [← e]; exact wb),
      show u ≠ v from fun e => q v r va (by rw [← e]; exact ub),
      show w ≠ v from fun e => q v r va (by rw [← e]; exact wb)]
  have b' : ({z,v} : Finset V) ∪ {u,w} = F.inactive := by
    apply eq_of_subset_of_card_le
    · exact union_subset (insert_subset m (singleton_subset_iff.mpr (F.inactive_tips m v')))
        (insert_subset i (singleton_subset_iff.mpr j))
    rw [card_union_of_disjoint d,k,card_pair n,card_pair (mem_tips.mp v').1.ne]
  refine ⟨b,xb,ab,fun y hy => ?_⟩
  rw [← b'] at hy
  simp only [mem_union,mem_insert,mem_singleton] at hy
  rcases hy with (rfl|rfl)|(rfl|rfl)
  · exact Or.inl za
  · exact Or.inl va
  · exact Or.inr ub
  · exact Or.inr wb

end Conway99.Ternary.Star
