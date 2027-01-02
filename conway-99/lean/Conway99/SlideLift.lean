module

public import Conway99.SlidePoles

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Diagonal Module Rigidity CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ} {i j x y z u v : V} {T : Finset V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V

lemma Slide.pole_entry (p : Slide G X) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) (i : V) :
    poleVector G X {x,y,z} (slideEdge G X x y) i =
      (if x = i then slideEdge G X x y else 0) +
      (if y = i then slideEdge G X x i else 0) +
      (if z = i then slideEdge G X x i else 0) +
      A i x * X i y + (A i y + A i z) * X i x := by
  let T : Finset V := {x,y,z}
  let g := poleVector G X T (slideEdge G X x y)
  have t : G.IsNClique 3 T := _root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨e,a,b⟩
  by_cases u : x = i
  · subst i
    simp [poleVector,p.diag,p.edge e,e.ne.symm,a.ne.symm]
  by_cases v : y = i
  · subst i
    simp [poleVector,p.diag,p.edge e.symm,e.ne,b.ne.symm]
  by_cases w : z = i
  · subst i
    simp [poleVector,p.edge a.symm,p.edge b.symm,a.ne,b.ne,p.triangle h e a b]
  have n : i ∉ T := by simp [T,Ne.symm u,Ne.symm v,Ne.symm w]
  have l (k j : V) (hk : k ∈ T) (hj : j ∈ T) (kj : k ≠ j) :
      A i k * X i j = A i k * g i := by
    by_cases q : G.Adj i k
    · exact congrArg (A i k * ·) (p.pole_near t hk hj kj n q.symm).symm
    rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right q,zero_mul,zero_mul]
  have r : A i x + A i y + A i z = if i ∈ triangleFringe G T then 1 else 0 := by
    have d : A i x + A i y + A i z = ((hit G T i : ℤ) : ℚ) := by
      rw [hit,show T = {x,y,z} by rfl,sum_insert (by simp [e.ne,a.ne]),
        sum_insert (by simp [b.ne]),sum_singleton]
      simp only [Rigidity.edge,_root_.SimpleGraph.adjMatrix_apply,add_assoc]
      push_cast
      rfl
    rw [d,fringe_mark h t]
    simp [mark,n]
  rw [ite_eq_right u,ite_eq_right v,ite_eq_right w,zero_add,zero_add,zero_add,add_mul,
    l x y (by simp [T]) (by simp [T]) e.ne,l y x (by simp [T]) (by simp [T]) e.ne.symm,
    l z x (by simp [T]) (by simp [T]) a.ne.symm,← add_mul,← add_mul,← add_assoc,r]
  by_cases m : i ∈ triangleFringe G T
  · rw [ite_eq_left m,one_mul]
  rw [ite_eq_right m,zero_mul]
  exact pole_out X n m

lemma Slide.pole_triangle (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (i : V) :
    (A *ᵥ poleVector G X (line G x y) (slideEdge G X x y)) i =
      3 * poleVector G X (line G x y) (slideEdge G X x y) i + slideEdge G X x y := by
  obtain ⟨z,a,b⟩ := Diagonal.triangle h e
  have t : G.IsNClique 3 (line G x y) := by
    rw [line_eq h e a b]
    exact _root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨e,a,b⟩
  exact p.pole_lift h t (p.pole_value h t (by simp [line]) (by simp [line]) e.ne) i

lemma Slide.pole_column (p : Slide G X) (h : G.IsSRGWith 99 14 1 2) (i x : V) :
    ∑ y ∈ G.neighborFinset x, poleVector G X (line G x y) (slideEdge G X x y) i =
      4 * slideLift G X i x := by
  have a : ∑ y ∈ G.neighborFinset x, poleVector G X (line G x y) (slideEdge G X x y) i =
      ∑ y ∈ G.neighborFinset x,
      ((if x = i then slideEdge G X x y else 0) +
      (if y = i then slideEdge G X x i else 0) +
      (if mate h x y = i then slideEdge G X x i else 0) +
      A i x * X i y + (A i y + A i (mate h x y)) * X i x) := by
    refine sum_congr rfl fun y m => ?_
    have e : G.Adj x y := by simpa using m
    obtain ⟨b,c⟩ := mate_adj h e
    rw [line_eq h e b c]
    exact p.pole_entry h e b c i
  have b := mate_near h (fun j => if j = i then slideEdge G X x i else 0) x
  have c := mate_near h (A i) x
  unfold Conway99.Correspondence.near at b c
  rw [a,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,b,
    ← mul_sum,← sum_mul,sum_add_distrib,c,sum_ite_irrel,p.near h,sum_const_zero,
    ← _root_.SimpleGraph.mul_adjMatrix_apply,← _root_.SimpleGraph.mul_adjMatrix_apply]
  simp only [sum_ite_eq',_root_.SimpleGraph.mem_neighborFinset]
  by_cases n : x = i
  · subst x
    simp [p.diag,p.diagonal]
  rw [ite_eq_right n]
  by_cases e : G.Adj x i
  · rw [ite_eq_left e,_root_.SimpleGraph.adjMatrix_apply,ite_eq_left e.symm,p.edge e.symm,
      p.adjacent e.symm,(slide_edge_symm G X).apply i x,p.edge_val h e.symm]
    ring
  have ne : ¬ G.Adj i x := fun f => e f.symm
  have s : (A * A) i x = 2 := by
    rw [adjMatrix_sq_rat h]
    simp [Ne.symm n,_root_.SimpleGraph.adjMatrix_apply,ne,onesMatrix]
  rw [ite_eq_right e,s,_root_.SimpleGraph.adjMatrix_apply,ite_eq_right ne,
    slide_far X (Ne.symm n) ne]
  ring

theorem slide_extension : SlideExtension := by
  intro V _ _ G _ h X p i x
  let g (y : V) := poleVector G X (line G x y) (slideEdge G X x y)
  have a : ∑ y ∈ G.neighborFinset x, ((G.adjMatrix ℚ) *ᵥ g y) i =
      ∑ y ∈ G.neighborFinset x, (3 * g y i + slideEdge G X x y) := by
    refine sum_congr rfl fun y m => ?_
    exact p.pole_triangle h (by simpa using m) i
  simp only [g,_root_.SimpleGraph.adjMatrix_mulVec_apply] at a
  rw [sum_comm] at a
  simp_rw [p.pole_column h] at a
  rw [← mul_sum,sum_add_distrib,← mul_sum,p.pole_column h,p.near h,
    ← _root_.SimpleGraph.adjMatrix_mul_apply] at a
  linarith

end Conway99.Correspondence
