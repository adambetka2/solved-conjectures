module

public import Conway99.StarBands

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

namespace ShortWord

variable {x y : V} {c : V → ZMod 3} (F : ShortWord G x c)

def parent (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (c : V → ZMod 3) (i : ℤ) (y : V) : ℤ := if G.Adj x y ∧ shift G c 0 y = i then 1 else 0

def band (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (c : V → ZMod 3) (i : ℤ) (y : V) : ℤ :=
  if x ≠ y ∧ ¬G.Adj x y ∧ c y = 0 ∧ shift G c 0 y = i then 1 else 0

include F

lemma partition (y : V) :
    root x y + parent G x c 2 y + band G x c 4 y + band G x c 3 y + parent G x c 3 y =
      color c 0 y ∧
    parent G x c 2 y + parent G x c 3 y = Rigidity.edge G x y ∧
    2 * parent G x c 2 y + 3 * parent G x c 3 y = Rigidity.edge G x y * shift G c 0 y ∧
    band G x c 4 y = shift G c 0 y - 3 * color c 0 y + parent G x c 2 y - 3 * root x y := by
  by_cases e : x = y
  · subst y
    simp [F.root_shift, F.center, root, parent, band, color, Rigidity.edge]
  by_cases m : G.Adj x y
  · rcases F.parent_band m with t|t <;>
      simp [root, parent, band, color, Rigidity.edge, e, m, F.near y m, t]
  by_cases b : c y = 0
  · rcases F.outer_band e m b with t|t <;>
      simp [root, parent, band, color, Rigidity.edge, e, m, b, t]
  simp [root, parent, band, color, Rigidity.edge, e, m, b, shift_else b]

lemma totals :
    ∑ y, parent G x c 2 y = 6 ∧ ∑ y, parent G x c 3 y = 8 ∧
    ∑ y, band G x c 3 y = 24 := by
  have a := sum_congr (s₁ := univ) rfl fun y _ => (F.partition y).1
  have b := sum_congr (s₁ := univ) rfl fun y _ => (F.partition y).2.1
  have u := sum_congr (s₁ := univ) rfl fun y _ => (F.partition y).2.2.1
  have v := sum_congr (s₁ := univ) rfl fun y _ => (F.partition y).2.2.2
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, F.parent_sum, root_sum,
    Rigidity.degree F.graph] at a b u v
  have t := F.zeros
  have e := F.moments.1
  unfold size at t
  unfold deviation at e
  refine ⟨?_,?_,?_⟩ <;> linarith

omit F in
lemma sum_root (y : V) : (G.adjMatrix ℤ *ᵥ root x) y = Rigidity.edge G x y := by
  simp [root, Matrix.mulVec, dotProduct, mul_ite, Rigidity.edge, _root_.SimpleGraph.adjMatrix_apply,
    G.adj_comm]

lemma sum_parents (m : G.Adj x y) : (G.adjMatrix ℤ *ᵥ Rigidity.edge G x) y = 1 := by
  have a := Rigidity.pair F.graph y x
  rw [Rigidity.edge, ite_eq_right m.ne.symm, ite_eq_left m.symm] at a
  change (∑ z, Rigidity.edge G y z * Rigidity.edge G x z) = 1
  simp_rw [Rigidity.symm (G := G) y, Rigidity.symm (G := G) x]
  linarith

lemma high_neighbors (b : c y = 0) :
    (G.adjMatrix ℤ *ᵥ band G x c 4) y =
      12 - 3 * shift G c 0 y + (G.adjMatrix ℤ *ᵥ parent G x c 2) y - 3 * Rigidity.edge G x y := by
  have q := sum_congr (s₁ := G.neighborFinset y) rfl fun z _ => (F.partition z).2.2.2
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at q
  simp_rw [← G.adjMatrix_mulVec_apply] at q
  rw [q, F.residual_all, internal F.line F.graph 0 b, sum_root]
  ring

lemma parent_low (m : G.Adj x y) (d : shift G c 0 y = 2) :
    3 ≤ (G.adjMatrix ℤ *ᵥ band G x c 4) y := by
  rw [F.high_neighbors (F.near y m), d, Rigidity.edge, ite_eq_left m, G.adjMatrix_mulVec_apply]
  have z : 0 ≤ ∑ t ∈ G.neighborFinset y, parent G x c 2 t :=
    sum_nonneg fun t _ => by unfold parent; split <;> norm_num
  omega

lemma parent_high (m : G.Adj x y) (d : shift G c 0 y = 3) :
    5 ≤ (G.adjMatrix ℤ *ᵥ band G x c 3) y := by
  have q := sum_congr (s₁ := G.neighborFinset y) rfl fun z _ => (F.partition z).1
  have a := sum_congr (s₁ := G.neighborFinset y) rfl fun z _ => (F.partition z).2.1
  simp only [sum_add_distrib] at q a
  simp_rw [← G.adjMatrix_mulVec_apply] at q a
  rw [sum_root, internal F.line F.graph 0 (F.near y m), F.high_neighbors (F.near y m),
    Rigidity.edge, ite_eq_left m, d] at q
  rw [F.sum_parents m] at a
  have z : 0 ≤ (G.adjMatrix ℤ *ᵥ parent G x c 3) y := by
    rw [G.adjMatrix_mulVec_apply]
    exact sum_nonneg fun t _ => by unfold parent; split <;> norm_num
  omega

lemma low_band (m : ¬G.Adj x y) (b : c y = 0) (d : shift G c 0 y = 3) :
    3 ≤ (G.adjMatrix ℤ *ᵥ band G x c 4) y := by
  rw [F.high_neighbors b, d, Rigidity.edge, ite_eq_right m, G.adjMatrix_mulVec_apply]
  have z : 0 ≤ ∑ t ∈ G.neighborFinset y, parent G x c 2 t :=
    sum_nonneg fun t _ => by unfold parent; split <;> norm_num
  omega

lemma root_edges : traffic G (root x) (parent G x c 2) +
    traffic G (parent G x c 3) (root x) = 14 := by
  rw [traffic_symm G _ (root x), traffic, traffic]
  simp only [root, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte,
    G.adjMatrix_mulVec_apply, ← sum_add_distrib, fun y => (F.partition y).2.1]
  rw [sum_congr rfl (g := fun _ => 1) (fun y hy => by
    simp [Rigidity.edge, show G.Adj x y by simpa using hy])]
  simp [F.graph.regular x]

theorem impossible : False := by
  have t := pentagon_cut F.graph F.line (r := root x) (a := parent G x c 2)
    (b := parent G x c 3) (l := band G x c 3) (y := band G x c 4) (by
      intro z
      refine ⟨?_,?_,?_,?_,?_,(F.partition z).1⟩ <;>
        first | (unfold root; split <;> norm_num) | (unfold parent; split <;> norm_num) |
          (unfold band; split <;> norm_num))
  rw [traffic_symm G (band G x c 4), traffic_symm G (band G x c 3) (parent G x c 3)] at t
  have a : 3 * ∑ y, parent G x c 2 y ≤ traffic G (parent G x c 2) (band G x c 4) := by
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    unfold parent
    split
    · rename_i b
      simpa only [one_mul, mul_one] using F.parent_low b.1 b.2
    simp
  have b : 5 * ∑ y, parent G x c 3 y ≤ traffic G (parent G x c 3) (band G x c 3) := by
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    unfold parent
    split
    · rename_i a
      simpa only [one_mul, mul_one] using F.parent_high a.1 a.2
    simp
  have d : 3 * ∑ y, band G x c 3 y ≤ traffic G (band G x c 3) (band G x c 4) := by
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    simp only [band]
    split
    · rename_i e
      exact (by simpa only [one_mul, mul_one] using F.low_band e.2.1 e.2.2.1 e.2.2.2)
    simp
  have q := deviation_eq G c 0
  rw [F.moments.1,F.zeros] at q
  rw [F.totals.1] at a
  rw [F.totals.2.1] at b
  rw [F.totals.2.2] at d
  linarith only [a,b,d,t,q,F.root_edges]

end ShortWord

end Conway99.Ternary
