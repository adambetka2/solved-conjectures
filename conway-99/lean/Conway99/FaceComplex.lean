module

public import Conway99.FaceGradient

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {n d : ℕ} {R : Type*} [CommRing R] {X Y W : Matrix V V R} {i j u v : V}

local notation "A" => G.adjMatrix R

lemma face_triangle_set (h : G.IsSRGWith n d 1 2)
    (a : G.Adj i j) (b : G.Adj j u) (c : G.Adj u i) :
    common G i j = {u} := by
  symm
  apply eq_of_subset_of_card_le
  · exact singleton_subset_iff.mpr (mem_common.mpr ⟨c.symm,b⟩)
  · rw [card_common,h.of_adj i j a,card_singleton]

lemma face_square_set (h : G.IsSRGWith n d 1 2) (q : circuit G i u j v) :
    ¬ G.Adj i j ∧ common G i j = {u,v} := by
  have a : u ∈ common G i j := mem_common.mpr ⟨q.2.2.1,q.2.2.2.1.symm⟩
  have b : v ∈ common G i j := mem_common.mpr ⟨q.2.2.2.2.2.symm,q.2.2.2.2.1⟩
  have z : ¬ G.Adj i j := by
    intro e
    rw [face_triangle_set h e q.2.2.2.1.symm q.2.2.1.symm,mem_singleton] at b
    exact q.2.1 b.symm
  refine ⟨z,Eq.symm (eq_of_subset_of_card_le
    (insert_subset a (singleton_subset_iff.mpr b)) ?_)⟩
  rw [card_common,h.of_not_adj q.1 z,card_pair q.2.1]

lemma face_lift_value (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → R) :
    (G.adjMatrix R * diagonal f * G.adjMatrix R) i j = ∑ w ∈ common G i j, f w := by
  rw [_root_.SimpleGraph.mul_adjMatrix_apply,common,inter_comm,← filter_mem_eq_inter,sum_filter]
  simp [Matrix.mul_diagonal,_root_.SimpleGraph.adjMatrix_apply]

lemma face_lift_off (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → R) (a : i ≠ j) :
    faceLift G f i j = f i + f j + ∑ w ∈ common G i j, f w := by
  simp only [faceLift,Matrix.sub_apply,Matrix.add_apply,Matrix.of_apply,face_lift_value,
    Matrix.diagonal_apply_ne _ a,sub_zero]


theorem face_lift_entries (h : G.IsSRGWith n d 1 2) (f : V → R) :
    FaceEntries G (faceLift G f) := by
  refine ⟨⟨?_,fun i => ?_,fun i u j v q => ?_⟩,fun i j u a b c => ?_⟩
  · ext i j
    rw [Matrix.transpose_apply]
    by_cases a : i = j
    · rw [a]
    rw [face_lift_off G f (Ne.symm a),face_lift_off G f a,add_comm (f j),common_symm G j i]
  · simp only [faceLift,Matrix.sub_apply,Matrix.add_apply,face_lift_value]
    simp [common,_root_.SimpleGraph.adjMatrix_mulVec_apply,two_mul]
  · rw [face_lift_off G f q.1,face_lift_off G f q.2.1,(face_square_set h q).2,
      (face_square_set h q.rot).2,sum_pair q.2.1,sum_pair q.1.symm]
    abel
  · rw [face_lift_off G f a.ne,face_lift_off G f b.ne,face_triangle_set h a b c,
      face_triangle_set h b c a,sum_singleton,sum_singleton]
    abel

theorem face_gradient_iff (h : G.IsSRGWith n d 1 2)
    (b : R) (unit : b * (((d : R) - 1)^2 + 1) = (2 : R))
    (g : V → R) :
    (∃ Y : Matrix V V R, FaceEntries G Y ∧ A * Y - Y * A = faceFar G g) ↔
      ∃ s : V → R, faceDiff (faceOperator G d g) - faceDiff g = (2 : R) • faceDiff s := by
  constructor
  · rintro ⟨Y,y,c⟩
    exact ⟨faceRows Y,face_obstruction h y.symm g c⟩
  · rintro ⟨s,t⟩
    let f := g + b • (A *ᵥ s - ((d : R) - 1) • s)
    refine ⟨faceLift G f,face_lift_entries h f,?_⟩
    rw [face_lift_commute h]
    apply face_far_congr
    rw [face_operator_twice h b unit g s,← t,sub_sub_cancel]


lemma face_perimeter_value (z : ∀ ⦃i j⦄, ¬ G.Adj i j → W i j = 0) (a : i ≠ j) :
    facePerimeter G W i j = W i j + ∑ w ∈ common G i j, (W i w + W w j) := by
  have t : ∑ w ∈ common G i j, W w j = ∑ w ∈ G.neighborFinset i, W w j := by
    refine sum_subset inter_subset_left fun w m r => z fun e => r ?_
    exact mem_common.mpr ⟨by simpa using m,e.symm⟩
  have u : ∑ w ∈ common G i j, W i w = ∑ w ∈ G.neighborFinset j, W i w := by
    refine sum_subset inter_subset_right fun w m r => z fun e => r ?_
    exact mem_common.mpr ⟨e,by simpa using m⟩
  simp only [facePerimeter,Matrix.sub_apply,Matrix.add_apply,Matrix.diagonal_apply_ne _ a,
    _root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply,
    sum_add_distrib,t,u]
  abel

lemma face_perimeter_diag (s : W.IsSymm) (z : ∀ ⦃i j⦄, ¬ G.Adj i j → W i j = 0) (i : V) :
    facePerimeter G W i i = 0 := by
  have t : ∑ j ∈ G.neighborFinset i, W i j = faceRows W i :=
    sum_subset (subset_univ _) fun j _ b => z (by simpa using b)
  have u : ∑ j ∈ G.neighborFinset i, W j i = faceRows W i :=
    (sum_congr rfl fun j _ => s.apply i j).trans t
  simp only [facePerimeter,Matrix.sub_apply,Matrix.add_apply,Matrix.diagonal_apply_eq,
    _root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply,
    t,u,Pi.smul_apply,smul_eq_mul,two_mul,z (G.loopless.irrefl i),add_zero,sub_self]


theorem face_complex (h : G.IsSRGWith n d 1 2) (s : W.IsSymm)
    (z : ∀ ⦃i j⦄, ¬ G.Adj i j → W i j = 0) :
    FaceEntries G (facePerimeter G W) ∧
      A * facePerimeter G W - facePerimeter G W * A = faceFar G ((2 : R) • faceRows W) := by
  refine ⟨⟨⟨?_,face_perimeter_diag s z,fun i u j v q => ?_⟩,fun i j u a b c => ?_⟩,
    face_perimeter_closed h s⟩
  · have a : (A).IsSymm := G.isSymm_adjMatrix
    unfold Matrix.IsSymm facePerimeter
    rw [transpose_sub,transpose_add,transpose_add,transpose_mul,transpose_mul,s.eq,a.eq,
      diagonal_transpose,add_comm (W * A)]
  · rw [face_perimeter_value z q.1,face_perimeter_value z q.2.1,(face_square_set h q).2,
      (face_square_set h q.rot).2,sum_pair q.2.1,sum_pair q.1.symm,z (face_square_set h q).1,
      z (face_square_set h q.rot).1,s.apply i u,s.apply j v]
    abel
  · rw [face_perimeter_value z a.ne,face_perimeter_value z b.ne,face_triangle_set h a b c,
      face_triangle_set h b c a,sum_singleton,sum_singleton,s.apply i j,s.apply u j]
    abel

theorem face_binary (h : G.IsSRGWith n d 1 2)
    (g : V → ZMod 2) :
    (∃ Y : Matrix V V (ZMod 2), FaceEntries G Y ∧
        G.adjMatrix (ZMod 2) * Y - Y * G.adjMatrix (ZMod 2) = faceFar G g) ↔
      faceDiff (faceOperator G d g) = faceDiff g := by
  have two : (2 : ZMod 2) = 0 := by decide
  rw [face_gradient_iff h (0 : ZMod 2) (by rw [zero_mul,two])]
  simp [two,sub_eq_zero]

end Conway99.Correspondence
