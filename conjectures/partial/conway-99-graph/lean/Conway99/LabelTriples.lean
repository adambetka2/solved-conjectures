module

public import Conway99.CornerSeparation

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

open Diagonal Plane

variable {x y z a b : V}

variable (h : G.IsSRGWith 99 14 1 2) (large : 11 ≤ Module.finrank (ZMod 3) (labels G))
include h large

lemma full_plane (x : V) :
    (localStar h x).active = across G x ∧
    ∃ l : Form (starKernel G x), l ≠ 0 ∧ ((localStar h x).fiber l).card = 3 := by
  classical
  let F := localStar h x
  rcases F.plane_alternative (full_dimension h large x) with ⟨s,r⟩|⟨k,l,n,r,m⟩
  · have j := eq_of_subset_of_card_le (show F.active ⊆ across G x from fun _ => F.outer)
      (by rw [count_across h, s])
    exact ⟨j,r⟩
  · exact False.elim ((show F.Dense l from ⟨n,k,r,m⟩).exclude large)

lemma triple_edge (n : y ≠ z)
    (t : ∀ c : labels G, c.val y + c.val z + c.val a = 0) : G.Adj y z := by
  by_contra e
  have b := two h (mem_across.mpr ⟨n,e⟩)
  obtain ⟨x,m⟩ := card_pos.mp (by omega : 0 < (Diagonal.common G y z).card)
  obtain ⟨yx,zx⟩ := mem_common.mp m
  let F := localStar h x
  have a0 : F.ev a = 0 := by
    refine LinearMap.ext fun c => ?_
    have q := t c.val
    change F.ev y c + F.ev z c + F.ev a c = 0 at q
    simpa [F.near yx.symm,F.near zx.symm] using q
  obtain ⟨g,p⟩ := free_axis h large yx.symm
  obtain ⟨f,q⟩ := free_axis h large zx.symm
  have u := t g
  have v := t f
  rw [p.value,p.away _ zx.symm n e,add_zero] at u
  rw [q.value,q.away _ yx.symm n.symm (fun b => e b.symm),zero_add] at v
  have xa : G.Adj x a := by
    by_contra r
    have d : x ≠ a := by
      intro k
      rw [← k,p.center,add_zero] at u
      exact one_ne_zero u
    have j : a ∈ F.active := by rw [(full_plane h large x).1]; exact mem_across.mpr ⟨d,r⟩
    exact F.mem_active.mp j a0
  exact n (unique h xa yx.symm (p.negative xa (eq_neg_of_add_eq_zero_right u)).symm
    zx.symm (q.negative xa (eq_neg_of_add_eq_zero_right v)).symm)

lemma triple_complete (n : y ≠ z) (m : y ≠ a) (k : z ≠ a)
    (t : ∀ c : labels G, c.val y + c.val z + c.val a = 0) :
    G.Adj y z ∧ G.Adj y a ∧ G.Adj z a := by
  refine ⟨triple_edge h large n t,triple_edge h large m (a := z) ?_,
    triple_edge h large k (a := y) ?_⟩
  · intro c
    rw [add_right_comm,t]
  intro c
  rw [add_comm _ (c.val y),← add_assoc,t]

end Conway99.Ternary
