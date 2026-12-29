module

public import Conway99.StarDirections

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary.Star

open Finset Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z a b u v w : V} {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [Fintype W]

variable (F : Star G x W)

noncomputable def rays (y : V) : Finset V :=
  (G.neighborFinset y ∩ F.active).filter fun z => F.dir y ≠ F.dir z

omit [Fintype W] in
lemma mem_rays : z ∈ F.rays y ↔ G.Adj y z ∧ z ∈ F.active ∧ F.dir y ≠ F.dir z := by
  simp [rays, and_assoc]

structure Mixed (y z a : V) : Prop where
  left : y ∈ F.active
  mid : z ∈ F.active
  right : a ∈ F.active
  edge : G.Adj y z
  side : G.Adj y a
  base : G.Adj z a
  lm : F.dir y ≠ F.dir z
  lr : F.dir y ≠ F.dir a
  mr : F.dir z ≠ F.dir a

variable {F}

omit [Fintype W] in
lemma Mixed.zero (d : F.Mixed y z a) {t : W} (hy : F.ev y t = 0) (hz : F.ev z t = 0) :
    F.ev a t = 0 := F.line_zero t d.edge d.side d.base hy hz

variable (F)

omit [Fintype W] [DecidableEq V] in
lemma same_label (yz : G.Adj y z) (ya : G.Adj y a) (za : G.Adj z a)
    (e : F.ev z = F.ev y) : F.ev a = F.ev y := by
  have t := F.line yz ya za
  rw [e, twice] at t
  exact neg_add_eq_zero.mp t |>.symm

omit [Fintype W] in
lemma different (yz : G.Adj y z) (ya : G.Adj y a) (za : G.Adj z a) (n : z ∈ F.active)
    (q : F.dir y ≠ F.dir z) : F.dir y ≠ F.dir a := by
  intro t
  rcases F.mem_dir.mp (F.dir_eq.mpr t.symm) with e|e
  · exact q (F.dir_eq.mp (F.mem_dir.mpr (Or.inl (F.same_label ya yz za.symm e)))).symm
  · have s := F.line ya yz za.symm
    rw [e, add_neg_cancel, zero_add] at s
    exact F.mem_active.mp n s

omit [Fintype W] in
lemma extend (m : y ∈ F.active) (r : z ∈ F.rays y) : ∃ a, F.Mixed y z a := by
  obtain ⟨yz,n,q⟩ := F.mem_rays.mp r
  obtain ⟨a,ya,za⟩ := triangle F.graph yz
  refine ⟨a,m,n,?_,yz,ya,za,q,F.different yz ya za n q,F.different yz.symm za ya m q.symm⟩
  apply F.mem_active.mpr
  intro ea
  have e := F.line yz ya za
  rw [ea, add_zero] at e
  exact q (F.dir_eq.mp (F.mem_dir.mpr (Or.inr (eq_neg_of_add_eq_zero_left e))))

noncomputable def sites (y z a : V) := F.dir y ∪ (F.dir z ∪ F.dir a)

variable {F}

omit [Fintype W] in
lemma Mixed.size (d : F.Mixed y z a) : (F.sites y z a).card =
    (F.dir y).card + ((F.dir z).card + (F.dir a).card) := by
  rw [sites, card_union_of_disjoint (disjoint_union_right.mpr ⟨F.disjoint d.lm,
    F.disjoint d.lr⟩), card_union_of_disjoint (F.disjoint d.mr)]

omit [Fintype W] in
lemma Mixed.sub (d : F.Mixed y z a) : F.sites y z a ⊆ F.active :=
  union_subset (F.dir_sub d.left) (union_subset (F.dir_sub d.mid) (F.dir_sub d.right))

omit [Fintype W] in
lemma Mixed.kill (d : F.Mixed y z a) {t : W} (hy : F.ev y t = 0) (hz : F.ev z t = 0) :
    ∀ b ∈ F.sites y z a, F.ev b t = 0 := by
  intro b hb
  rcases mem_union.mp hb with e|e
  · exact F.dir_zero t hy _ e
  rcases mem_union.mp e with w|w
  · exact F.dir_zero t hz _ w
  exact F.dir_zero t (d.zero hy hz) _ w

omit [Fintype W] in
lemma Mixed.lower (d : F.Mixed y z a) : 12 ≤ (F.sites y z a).card := by
  rw [d.size]
  have := F.dir_min d.left
  have := F.dir_min d.mid
  have := F.dir_min d.right
  omega

lemma Mixed.tight (d : F.Mixed y z a) (large : 4 ≤ Module.finrank (ZMod 3) W) :
    F.active.card = 84 ∧ (F.dir y).card = 4 := by
  have b := F.two_left large y z d.sub (fun _ => d.kill)
  rw [d.size] at b
  have := F.active_max
  have := F.dir_min d.left
  have := F.dir_min d.mid
  have := F.dir_min d.right
  omega

end Conway99.Ternary.Star
