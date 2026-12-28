module

public import Conway99.ExchangeEnergy
public import Conway99.Diagonal

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
variable {P : V → V → ℤ} {x u y v z : V}

structure TriangleWeights (G : _root_.SimpleGraph V) (P : V → V → ℤ) : Prop where
  support : ∀ {i j}, ¬ G.Adj i j → P i j = 0
  next : ∀ {i j k}, G.Adj i j → G.Adj j k → G.Adj k i → P i j = P j k

def signedPart (P : V → V → ℤ) (x y : V) := P x y - P y x

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma TriangleWeights.turn_sign (t : TriangleWeights G P) (xu : G.Adj x u)
    (xv : G.Adj x v) (uv : G.Adj u v) : signedPart P x u + signedPart P x v = 0 := by
  unfold signedPart
  linarith [t.next xv.symm xu uv,t.next xu.symm xv uv.symm]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma TriangleWeights.off (t : TriangleWeights G P) (e : ¬ G.Adj x u) :
    signedPart P x u = 0 := by
  rw [signedPart,t.support e,t.support (fun q => e q.symm),sub_zero]

lemma TriangleWeights.balanced (t : TriangleWeights G P) (h : G.IsSRGWith 99 14 1 2)
    (x : V) : ∑ u, signedPart P x u = 0 := by
  let f (u v : V) := if G.Adj x u ∧ G.Adj x v ∧ G.Adj u v then signedPart P x u else 0
  have E (u : V) : ∑ v, f u v = signedPart P x u := by
    by_cases q : G.Adj x u
    · obtain ⟨v,xv,uv⟩ := Diagonal.triangle h q
      rw [sum_eq_single_of_mem v (mem_univ _) ?_]
      · simp [f,q,xv,uv]
      intro z _ ne
      refine ite_eq_right ?_
      exact fun a => ne (Diagonal.unique h q a.2.1 a.2.2 xv uv)
    simp [f,q,t.off q]
  have F (u v : V) : f u v + f v u = 0 := by
    by_cases q : G.Adj x u ∧ G.Adj x v ∧ G.Adj u v
    · simp [f,q.1,q.2.1,q.2.2,q.2.2.symm,t.turn_sign q.1 q.2.1 q.2.2]
    have q' : ¬ (G.Adj x v ∧ G.Adj x u ∧ G.Adj v u) := fun b => q ⟨b.2.1,b.1,b.2.2.symm⟩
    simp only [f,ite_eq_right q,ite_eq_right q',add_zero]
  have z : ∑ u, ∑ v, (f u v + f v u) = 0 := by simp [F]
  rw [sum_congr rfl fun u _ => sum_add_distrib, sum_add_distrib,
    sum_comm (f := fun u v => f v u)] at z
  simp_rw [E] at z
  omega

lemma TriangleWeights.diagonal (t : TriangleWeights G P) (h : G.IsSRGWith 99 14 1 2)
    (x : V) : change G P x x = 0 := by
  have a (k : V) : edge G x k * P k x - P x k * edge G k x = -signedPart P x k := by
    rw [Rigidity.symm (G := G) k x]
    by_cases e : G.Adj x k
    · simp [edge,e,signedPart]
    simp [edge,e,t.off e]
  simp only [change,a,sum_neg_distrib,t.balanced h,neg_zero]

omit [DecidableEq V] in
lemma TriangleWeights.edge_zero (t : TriangleWeights G P) (xy : G.Adj x y) :
    change G P x y = 0 := by
  apply sum_eq_zero
  intro u _
  by_cases e : G.Adj x u
  · by_cases d : G.Adj u y
    · simp [edge,e,d,t.next e d xy.symm]
    simp [edge,d,t.support d]
  simp [edge,e,t.support e]

lemma TriangleWeights.sum_common (t : TriangleWeights G P) (x y : V) :
    change G P x y = ∑ u ∈ Diagonal.common G x y, (P u y - P x u) := by
  unfold change
  rw [← sum_filter_of_ne (p := fun i => G.Adj x i ∧ G.Adj y i) ?_]
  · have c : univ.filter (fun i => G.Adj x i ∧ G.Adj y i) = Diagonal.common G x y := by
      ext; simp
    rw [c]
    apply sum_congr rfl
    intro i hi
    have d := Diagonal.mem_common.mp hi
    simp [edge,d.1,d.2.symm]
  intro i _ ne
  constructor
  · by_contra q
    exact ne (by simp [edge,q,t.support q])
  · by_contra q
    have e : ¬ G.Adj i y := fun v => q v.symm
    exact ne (by simp [edge,e,t.support e])

def circuit (G : _root_.SimpleGraph V) (x u y v : V) : Prop :=
  x ≠ y ∧ u ≠ v ∧ G.Adj x u ∧ G.Adj u y ∧ G.Adj y v ∧ G.Adj v x

instance circuitDec (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x u y v : V) :
    Decidable (circuit G x u y v) := by unfold circuit; infer_instance

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma circuit.rot (q : circuit G x u y v) : circuit G u y v x :=
  ⟨q.2.1,q.1.symm,q.2.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2,q.2.2.1⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma circuit.rev (q : circuit G x u y v) : circuit G x v y u :=
  ⟨q.1,q.2.1.symm,q.2.2.2.2.2.symm,q.2.2.2.2.1.symm,q.2.2.2.1.symm,q.2.2.1.symm⟩

lemma circuit.missing (q : circuit G x u y v) (h : G.IsSRGWith 99 14 1 2) :
    ¬ G.Adj x y := by
  obtain ⟨_,m,a,b,c,d⟩ := q
  exact fun e => m (Diagonal.unique h e a b.symm d.symm c)

lemma circuit.parents (q : circuit G x u y v) (h : G.IsSRGWith 99 14 1 2) :
    Diagonal.common G x y = {u,v} := by
  have z := Diagonal.two h (Diagonal.mem_across.mpr ⟨q.1,q.missing h⟩)
  obtain ⟨_,m,a,b,c,d⟩ := q
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (Diagonal.mem_common.mpr ⟨a,b.symm⟩)
      (singleton_subset_iff.mpr (Diagonal.mem_common.mpr ⟨d.symm,c⟩))
  · rw [z,card_pair m]

def difference (P : V → V → ℤ) (x u y v : V) := P x u - P v y

lemma circuit.value (q : circuit G x u y v) (h : G.IsSRGWith 99 14 1 2)
    (t : TriangleWeights G P) :
    change G P x y = difference P u y v x - difference P x u y v := by
  rw [t.sum_common,q.parents h,sum_pair q.2.1]
  unfold difference
  ring

end Conway99.Transport
