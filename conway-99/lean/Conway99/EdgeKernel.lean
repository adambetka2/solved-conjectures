module

public import Conway99.TriangleArrival
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ} {x y z u v : V}

def shift (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) where
  toFun X := G.adjMatrix ℚ * X + X * G.adjMatrix ℚ + X
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add]

def symSpace (V : Type*) : Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | X.IsSymm}
  add_mem' := fun {X Y} (p : X.IsSymm) (q : Y.IsSymm) => p.add q
  zero_mem' := Matrix.isSymm_zero
  smul_mem' := fun c X (p : X.IsSymm) => p.smul c

def closeSpace (G : _root_.SimpleGraph V) : Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | X.IsSymm ∧ ∀ ⦃i j⦄, i ≠ j → ¬G.Adj i j → X i j = 0}
  add_mem' := by
    rintro X Y ⟨p,h⟩ ⟨q,k⟩
    exact ⟨p.add q,fun i j n e => by rw [Matrix.add_apply,h n e,k n e,add_zero]⟩
  zero_mem' := ⟨Matrix.isSymm_zero,fun _ _ _ _ => rfl⟩
  smul_mem' := by
    rintro c X ⟨p,h⟩
    exact ⟨p.smul c,fun i j n e => by rw [Matrix.smul_apply,h n e,smul_zero]⟩

def edgeKernel (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  closeSpace G ⊓ LinearMap.ker (shift G)

def mixed (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  symSpace V ⊓ LinearMap.ker (shift G)

omit [DecidableEq V] in
lemma shift_apply (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ) :
    shift G X = G.adjMatrix ℚ * X + X * G.adjMatrix ℚ + X := rfl

omit [DecidableEq V] in
lemma shift_symm (s : X.IsSymm) : (shift G X).IsSymm := by
  rw [shift_apply, Matrix.IsSymm, transpose_add, transpose_add, transpose_mul, transpose_mul,
    s.eq, TriangleForest.adjMatrix_transpose, add_comm (X * _)]

lemma shift_centered (h : G.IsSRGWith 99 14 1 2) (e : shift G X = 0) :
    X * onesMatrix V = 0 := by
  let B := (1/29 : ℚ) • projOne V + (1/18 : ℚ) • projE G + (1/11 : ℚ) • projF G
  have inv : B * G.adjMatrix ℚ + (15 : ℚ) • B = 1 := by
    unfold B
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      projOne_mul_adjMatrix h, projE_mul_adjMatrix h, projF_mul_adjMatrix h,
      ← projOne_add_projE_add_projF (G := G)]
    module
  have r := congrArg (fun M => M * onesMatrix V) e
  rw [shift_apply, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    adjMatrix_mul_ones h, Matrix.mul_smul, Matrix.zero_mul] at r
  have t := congrArg (fun M => B * M) r
  calc
    X * onesMatrix V = (B * G.adjMatrix ℚ + (15 : ℚ) • B) * (X * onesMatrix V) := by
      rw [inv, Matrix.one_mul]
    _ = 0 := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_zero] at t
      convert t using 1
      module

omit [DecidableEq V] in
lemma symm_adj (s : X.IsSymm) (x y : V) :
    (G.adjMatrix ℚ * X) y x = (X * G.adjMatrix ℚ) x y := by
  change (G.adjMatrix ℚ * X)ᵀ x y = _
  rw [transpose_mul, s.eq, TriangleForest.adjMatrix_transpose]

lemma close_row (p : X ∈ closeSpace G) (x : V) :
    (X * onesMatrix V) x x = (X * G.adjMatrix ℚ) x x + X x x := by
  rw [_root_.SimpleGraph.mul_adjMatrix_apply, Matrix.mul_apply]
  simp only [onesMatrix, Matrix.of_apply, mul_one]
  rw [add_comm, ← sum_insert (by simp : x ∉ G.neighborFinset x)]
  symm
  refine sum_subset (subset_univ _) ?_
  intro u _ m
  simp only [mem_insert, _root_.SimpleGraph.mem_neighborFinset, not_or] at m
  exact p.2 (Ne.symm m.1) m.2

lemma edge_diagonal (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (x : V) :
    X x x = 0 ∧ ∑ u ∈ G.neighborFinset x, X x u = 0 := by
  have e : shift G X = 0 := p.2
  have l := congrArg (fun M => M x x) (shift_centered h e)
  rw [close_row p.1, _root_.SimpleGraph.mul_adjMatrix_apply, Matrix.zero_apply] at l
  have t := congrArg (fun M => M x x) e
  simp only [shift_apply, Matrix.add_apply, symm_adj (G := G) p.1.1,
    _root_.SimpleGraph.mul_adjMatrix_apply, Matrix.zero_apply] at t
  constructor <;> linarith

lemma close_common (p : X ∈ closeSpace G) (w : G.Adj x y → X x x = 0) :
    (X * G.adjMatrix ℚ) x y = ∑ u ∈ Diagonal.common G x y, X x u := by
  rw [_root_.SimpleGraph.mul_adjMatrix_apply]
  symm
  refine sum_subset (inter_subset_right (s₁ := G.neighborFinset x)) ?_
  intro u m n
  have b := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
  by_cases e : x = u
  · subst u
    exact w b.symm
  exact p.2 e fun a => n (Diagonal.mem_common.mpr ⟨a,b⟩)

lemma triangle_common (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    Diagonal.common G x y = {z} := by
  ext i
  rw [Diagonal.mem_common, mem_singleton]
  exact ⟨fun p => Diagonal.unique h e p.1 p.2 a b, fun t => t.symm ▸ ⟨a,b⟩⟩

lemma edge_triangle (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    X x y + X y z + X z x = 0 := by
  have q : shift G X = 0 := p.2
  have r := congrArg (fun M => M x y) q
  rw [shift_apply, Matrix.add_apply, Matrix.add_apply, Matrix.zero_apply,
    symm_adj (G := G) p.1.1, close_common p.1 (fun _ => (edge_diagonal h p y).1),
    close_common p.1 (fun _ => (edge_diagonal h p x).1),
    triangle_common h e a b, triangle_common h e.symm b a, sum_singleton, sum_singleton] at r
  rw [Matrix.IsSymm.apply p.1.1 x z]
  linarith

lemma shift_square (h : G.IsSRGWith 99 14 1 2) (p : X ∈ closeSpace G)
    (q : circuit G x u y v) :
    shift G X x y = X x u + X u y + X y v + X v x := by
  rw [shift_apply, Matrix.add_apply, Matrix.add_apply, symm_adj (G := G) p.1,
    close_common p (fun e => (q.missing h e.symm).elim),
    close_common p (fun e => (q.missing h e).elim),
    q.parents h, q.rot.rot.parents h, sum_pair q.2.1, sum_pair q.2.1.symm,
    p.2 q.1 (q.missing h), Matrix.IsSymm.apply p.1 u y, Matrix.IsSymm.apply p.1 x v]
  ring

lemma edge_exterior (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    (∑ u ∈ exterior G x y z, X x u) = -X x y - X x z := by
  have m : y ∈ G.neighborFinset x := by simpa using e
  have n : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨b.ne.symm, by simpa using a⟩
  unfold exterior
  linarith [sum_erase_add _ (X x) m, sum_erase_add _ (X x) n, (edge_diagonal h p x).2]

def onDarts (G : _root_.SimpleGraph V) : Matrix V V ℚ →ₗ[ℚ] (G.Dart → ℚ) where
  toFun X a := X a.fst a.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma edge_action (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    (parallel G).adjMatrix ℚ *ᵥ onDarts G X = (-11 : ℚ) • onDarts G X := by
  funext a
  obtain ⟨z,i,j⟩ := Diagonal.triangle h a.adj
  have s : ∑ b ∈ (parallel G).neighborFinset a,
      (X a.fst a.snd + X a.snd b.snd + X b.fst b.snd + X a.fst b.fst) = 0 := by
    refine sum_eq_zero fun b m => ?_
    have q := square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
    have t : shift G X = 0 := p.2
    have r := shift_square h p.1 q
    rw [t, Matrix.zero_apply, Matrix.IsSymm.apply p.1.1 b.fst b.snd,
      Matrix.IsSymm.apply p.1.1 a.fst b.fst] at r
    exact r.symm
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree, parallel_degree h, nsmul_eq_mul,
    parallel_sum (a := a) h i j, parallel_sum_snd (a := a) h i j,
    edge_exterior h p a.adj i j, edge_exterior h p a.adj.symm j i,
    Matrix.IsSymm.apply p.1.1 a.fst a.snd] at s
  have c := edge_triangle h p a.adj i j
  rw [Matrix.IsSymm.apply p.1.1 a.fst z] at c
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ b ∈ (parallel G).neighborFinset a, X b.fst b.snd) = -11 * X a.fst a.snd
  push_cast at s
  linarith

theorem edge_kernel_bound (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (edgeKernel G) ≤ 13 := by
  let f := (onDarts G).domRestrict (edgeKernel G)
  refine rotation_bound (folded G) (rotation h) (turn_thrice h) (folded_sq h)
    (folded_consecutive h) (dart_count h) f ?_ (fun u =>
      folded_action (onDarts G u.val) (fun a => Matrix.IsSymm.apply u.property.1.1 a.fst a.snd)
        (edge_action h u.property)) ?_
  · apply (injective_iff_map_eq_zero _).mpr
    intro w e
    apply Subtype.ext
    ext x y
    by_cases q : x = y
    · subst y
      exact (edge_diagonal h w.property x).1
    by_cases r : G.Adj x y
    · exact congrFun e ⟨(x,y),r⟩
    exact w.property.1.2 q r
  · intro w a
    change w.val a.fst a.snd + w.val a.snd (mate h a.fst a.snd) +
      w.val (turn h (turn h a)).fst (turn h (turn h a)).snd = 0
    rw [turn_twice]
    exact edge_triangle h w.property a.adj (mate_adj h a.adj).1 (mate_adj h a.adj).2

end Conway99.Correspondence
