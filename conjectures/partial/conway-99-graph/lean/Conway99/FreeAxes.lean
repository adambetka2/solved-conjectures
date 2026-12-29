module

public import Conway99.ContactCover

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

open Diagonal

variable {x y z p q a b : V}

structure Axis (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x p : V) (c : labels G) : Prop where
  center : c.val x = 0
  parent : G.Adj x p
  value : c.val p = 1
  away : ∀ y, G.Adj x y → p ≠ y → ¬ G.Adj p y → c.val y = 0

namespace Axis

variable {c : labels G}

lemma mate (s : Axis G x p c) (xa : G.Adj x a) (pa : G.Adj p a) : c.val a = -1 := by
  have z := line_sum c xa s.parent pa.symm
  rw [s.center,zero_add,s.value] at z
  exact eq_neg_of_add_eq_zero_left z

lemma unit (s : Axis G x p c) (xa : G.Adj x a) (v : c.val a = 1) : p = a := by
  by_contra e
  by_cases k : G.Adj p a
  · have z := s.mate xa k
    rw [v] at z
    exact (by decide : (1 : ZMod 3) ≠ -1) z
  exact one_ne_zero (v.symm.trans (s.away _ xa e k))

lemma negative (s : Axis G x p c) (xa : G.Adj x a) (v : c.val a = -1) : G.Adj p a := by
  by_contra k
  by_cases e : p = a
  · subst a
    exact (by decide : (1 : ZMod 3) ≠ -1) (s.value.symm.trans v)
  exact (neg_ne_zero.mpr one_ne_zero) (v.symm.trans (s.away _ xa e k))

end Axis

variable (h : G.IsSRGWith 99 14 1 2) (large : 11 ≤ Module.finrank (ZMod 3) (labels G))
include h large

lemma full_dimension (x : V) : Module.finrank (ZMod 3) (starKernel G x) = 3 := by
  obtain ⟨S,n,k⟩ := sampling h x
  have a := Submodule.finrank_mono k
  have b := (LinearMap.range (restrictLabels G S)).finrank_le
  rw [Module.finrank_pi, Fintype.card_coe] at b
  have := (restrictLabels G S).finrank_range_add_finrank_ker
  have := star_dimension h x
  omega

lemma lift_star (x : V) (g : V → ZMod 3)
    (t : ∀ y u, G.Adj x y → G.Adj x u → G.Adj y u → g x + g y + g u = 0) :
    ∃ c : labels G, ∀ y ∈ insert x (G.neighborFinset x), c.val y = g y := by
  obtain ⟨S,m,r⟩ := star_sample h x
  have k : LinearMap.ker (restrictLabels G S) ≤ starKernel G x := fun c a =>
    restrict_zero.mpr (r c.val (fun _ _ => line_sum c) (restrict_zero.mp a))
  have a := (Submodule.finrank_mono k).trans (star_dimension h x)
  have f : Function.Surjective (restrictLabels G S) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have b := (LinearMap.range (restrictLabels G S)).finrank_le
    rw [Module.finrank_pi,Fintype.card_coe] at b ⊢
    have := (restrictLabels G S).finrank_range_add_finrank_ker
    omega
  obtain ⟨c,e⟩ := f fun y => g y.val
  have z (y u : V) (xy : G.Adj x y) (xu : G.Adj x u) (yu : G.Adj y u) :
      c.val x - g x + (c.val y - g y) + (c.val u - g u) = 0 := by
    rw [sub_add_sub_comm,sub_add_sub_comm,line_sum c xy xu yu,t y u xy xu yu,sub_zero]
  have v (y : V) (n : y ∈ S) : c.val y - g y = 0 := sub_eq_zero.mpr (congrFun e ⟨y,n⟩)
  exact ⟨c,fun y n => sub_eq_zero.mp (r (fun u => c.val u - g u) z v y n)⟩

lemma free_axis (m : G.Adj x p) : ∃ c : labels G, Axis G x p c := by
  obtain ⟨q,xq,pq⟩ := triangle h m
  let g (y : V) : ZMod 3 := if y = p then 1 else if y = q then -1 else 0
  have u : g x = 0 := by simp [g,m.ne,xq.ne]
  have t (y a : V) (xy : G.Adj x y) (xa : G.Adj x a) (ya : G.Adj y a) : g x + g y + g a = 0 := by
    rw [u,zero_add]
    by_cases e : y = p
    · subst y
      rw [unique h m xa ya xq pq]
      simp [g,pq.ne.symm]
    by_cases d : y = q
    · subst y
      rw [unique h xq xa ya m pq.symm]
      simp [g,pq.ne.symm]
    have b : a ≠ p := by
      rintro rfl
      exact d (unique h m xy ya.symm xq pq)
    have j : a ≠ q := by
      rintro rfl
      exact e (unique h xq xy ya.symm m pq.symm)
    simp [g,e,d,b,j]
  obtain ⟨c,a⟩ := lift_star h large x g t
  refine ⟨c,(a x (mem_insert_self _ _)).trans u, m, ?_, ?_⟩
  · rw [a p (by simp [m])]
    simp [g]
  · intro y xy py ny
    have v : y ≠ q := fun b => ny (by rw [b]; exact pq)
    rw [a y (by simp [xy])]
    simp [g,py.symm,v]

end Conway99.Ternary
