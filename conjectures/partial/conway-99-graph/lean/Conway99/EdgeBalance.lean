module

public import Conway99.KernelLoad

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z : Matrix V V ℚ} {x y z u v : V}

lemma star_path_balance (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (f : ℚ → ℚ) (neg : ∀ a, f (-a) = -f a) (x z : V) :
    (∑ y ∈ Diagonal.common G x z, f (X x y + X y z)) +
      (if G.Adj x z then f (X x z) else 0) =
    if x = z then ∑ y ∈ G.neighborFinset x, f (2 * X x y) else 0 := by
  have s : X.IsSymm := p.1.1
  by_cases e : x = z
  · subst z
    have q : Diagonal.common G x x = G.neighborFinset x := by
      ext w
      simp [Diagonal.mem_common]
    rw [q, ite_eq_left rfl, ite_eq_right (G.loopless.irrefl x), add_zero]
    refine sum_congr rfl fun y _ => ?_
    rw [s.apply x y, two_mul]
  rw [ite_eq_right e]
  by_cases a : G.Adj x z
  · obtain ⟨y,xy,zy⟩ := Diagonal.triangle h a
    have t := edge_triangle h p xy a zy.symm
    rw [s.apply x z] at t
    rw [ite_eq_left a, triangle_common h a xy zy, sum_singleton,
      show X x y + X y z = -X x z by linarith, neg, neg_add_cancel]
  obtain ⟨u,v,c⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨e,a⟩)
  have t := shift_square h p.1 c
  rw [show shift G X = 0 from p.2, Matrix.zero_apply, s.apply v z, s.apply x v] at t
  rw [ite_eq_right a, add_zero, c.parents h, sum_pair c.2.1,
    show X x u + X u z = -(X x v + X v z) by linarith, neg, neg_add_cancel]

omit [DecidableEq V] in
lemma neighbor_expand (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (f : V → ℚ) :
    ∑ y ∈ G.neighborFinset x, f y = ∑ y, if G.Adj x y then f y else 0 := by
  rw [← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

lemma two_step_sum (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) (f : V → V → ℚ) :
    ∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset y, f y z =
    ∑ z, ∑ y ∈ Diagonal.common G x z, f y z := by
  simp_rw [show ∀ y, ∑ z ∈ G.neighborFinset y, f y z =
    ∑ z, if G.Adj y z then f y z else 0 from fun y => neighbor_expand G y (f y)]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have e : Diagonal.common G x z = (G.neighborFinset x).filter (fun y => G.Adj y z) := by
    ext y
    simp only [Diagonal.mem_common, mem_filter, _root_.SimpleGraph.mem_neighborFinset]
    exact and_congr_right fun _ => ⟨fun h => h.symm, fun h => h.symm⟩
  rw [e, sum_filter]

theorem edge_balance (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (f : ℚ → ℚ) (neg : ∀ a, f (-a) = -f a) (x : V) :
    (∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset y, f (X x y + X y z)) +
      ∑ y ∈ G.neighborFinset x, f (X x y) =
    ∑ y ∈ G.neighborFinset x, f (2 * X x y) := by
  have t := sum_congr (s₁ := (univ : Finset V)) rfl fun z _ => star_path_balance h p f neg x z
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ x)] at t
  rw [two_step_sum, neighbor_expand G x (fun y => f (X x y))]
  exact t

omit [DecidableEq V] in
lemma neighbor_flip (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℚ) :
    (∑ x, ∑ y ∈ G.neighborFinset x, f x y) = ∑ y, ∑ x ∈ G.neighborFinset y, f x y := by
  simp_rw [neighbor_expand G]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases a : G.Adj x y
  · rw [ite_eq_left a, ite_eq_left a.symm]
  rw [ite_eq_right a, ite_eq_right (show ¬ G.Adj y x from fun b => a b.symm)]

omit [DecidableEq V] in
theorem edge_balance_total (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (f : ℚ → ℚ) (neg : ∀ a, f (-a) = -f a) :
    (∑ y, ∑ x ∈ G.neighborFinset y, ∑ z ∈ G.neighborFinset y, f (X y x + X y z)) +
      ∑ y, ∑ x ∈ G.neighborFinset y, f (X y x) =
    ∑ y, ∑ x ∈ G.neighborFinset y, f (2 * X y x) := by
  classical
  have t := sum_congr (s₁ := (univ : Finset V)) rfl fun x _ => edge_balance h p f neg x
  rw [sum_add_distrib, neighbor_flip G
    (fun x y => ∑ z ∈ G.neighborFinset y, f (X x y + X y z))] at t
  refine Eq.trans ?_ t
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
  rw [Matrix.IsSymm.apply p.1.1 j i]

end Conway99.Correspondence
