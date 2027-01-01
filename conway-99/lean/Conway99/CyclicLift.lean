module

public import Conway99.EdgeLift

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : Corners G} {Y W : Matrix V V ℚ} {x y z : V}

lemma edge_trace (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G) (X : Matrix V V ℚ) :
    (X * W).trace = ∑ L : Face G, ∑ i ∈ L.val, ∑ j ∈ L.val, X i j * W j i := by
  let f (i j : V) := X i j * W j i
  have t (i j : V) : f i j = ∑ L : Face G, if i ∈ L.val then
      (if j ∈ L.val then f i j else 0) else 0 := by
    calc
      f i j = (∑ L : Face G, (singleTriangle L.val i j : ℚ)) * f i j := by
        rw [← Int.cast_sum, faces_cover h, Rigidity.edge]
        by_cases e : G.Adj i j
        · simp [e]
        simp [e,f,p.2 (fun a : G.Adj j i => e a.symm)]
      _ = _ := by
        rw [sum_mul]
        apply sum_congr rfl
        intro L _
        by_cases e : i = j
        · subst j
          simp [singleTriangle,f,p.2 (by simp : ¬G.Adj i i)]
        by_cases m : i ∈ L.val <;> simp [singleTriangle,m,e]
  change (∑ i, ∑ j, f i j) = _
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => t i j]
  simp_rw [sum_comm (t := (univ : Finset (Face G)))]
  apply sum_congr rfl
  intro L _
  have u (g : V → ℚ) : (∑ i ∈ L.val, g i) = ∑ i, if i ∈ L.val then g i else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp only [u]
  refine sum_congr rfl fun i _ => ?_
  by_cases m : i ∈ L.val <;> simp [m,f]

omit [DecidableEq V] in
lemma skew_adj (p : W ∈ skewEdges G) (x y : V) :
    (G.adjMatrix ℚ * W) x y = -(W * G.adjMatrix ℚ) y x := by
  change (G.adjMatrix ℚ * W)ᵀ y x = _
  rw [transpose_mul, p.1, TriangleForest.adjMatrix_transpose, Matrix.neg_mul, Matrix.neg_apply]

lemma skew_triangle (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    (W * G.adjMatrix ℚ) x y = W x z := by
  rw [_root_.SimpleGraph.mul_adjMatrix_apply, sum_eq_single_of_mem z (by simpa using b)]
  intro k m n
  exact p.2 fun l => n (Diagonal.unique h e l (by simpa using m) a b)

lemma same_turn (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G)
    (q : Opposed G (commutator G W)) (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    W x y = W y z := by
  have t := q.edge a
  rw [commutator_apply, Matrix.sub_apply, skew_adj p, skew_triangle h p a.symm b.symm e,
    skew_triangle h p a e b.symm, skew_apply p y z] at t
  linarith

omit [DecidableEq V] in
lemma square_skew (s : Y ∈ squareSpace G) (e : G.Adj x y) :
    (Y * G.adjMatrix ℚ) y x = -(Y * G.adjMatrix ℚ) x y := by
  have t : shift G Y = 0 := s.2.2
  have p : Opposed G Y := s.1
  have u := congrArg (fun M => M x y) t
  rw [shift_apply, Matrix.add_apply, Matrix.add_apply, symm_adj p.symm, p.edge e, add_zero,
    Matrix.zero_apply] at u
  exact eq_neg_of_add_eq_zero_left u

lemma cyclic_trace (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G)
    (q : Opposed G (commutator G W)) (s : Y ∈ primitive c) :
    (Y * G.adjMatrix ℚ * W).trace = 0 := by
  rw [edge_trace h p]
  apply sum_eq_zero
  intro L _
  obtain ⟨i,j,k⟩ := c.sides L
  have u : curl c Y = 0 := s.2
  have t := congrFun u L
  change (Y * G.adjMatrix ℚ) (c.x L) (c.y L) + (Y * G.adjMatrix ℚ) (c.y L) (c.z L) +
    (Y * G.adjMatrix ℚ) (c.z L) (c.x L) = 0 at t
  have d (v : V) : W v v = 0 := p.2 (by simp)
  rw [c.points]
  simp only [sum_insert, mem_insert, mem_singleton, i.ne, j.ne, k.ne, or_self, not_false_eq_true,
    sum_singleton, d, mul_zero, zero_add, add_zero]
  rw [skew_apply p (c.x L) (c.y L),skew_apply p (c.y L) (c.z L),skew_apply p (c.z L) (c.x L),
    square_skew s.1 i,square_skew s.1 k,square_skew s.1 j.symm,← same_turn h p q k i.symm j.symm,
    ← same_turn h p q i j k]
  linear_combination -2 * W (c.x L) (c.y L) * t

lemma cyclic_perpendicular (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G)
    (q : Opposed G (commutator G W)) (s : Y ∈ primitive c) :
    (Y * commutator G W).trace = 0 := by
  have v : Y.IsSymm := s.1.2.1
  have t := cyclic_trace h p q s
  rw [commutator_apply, Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, t,
    ← Matrix.mul_assoc, ← trace_transpose (Y * W * _), transpose_mul, transpose_mul,
    TriangleForest.adjMatrix_transpose, p.1, v.eq, Matrix.neg_mul, Matrix.mul_neg,
    trace_neg, ← Matrix.mul_assoc, trace_mul_cycle, t]
  ring

lemma cyclic_zero (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G)
    (s : commutator G W ∈ primitive c) : commutator G W = 0 := by
  have q : Opposed G (commutator G W) := s.1.1
  apply eq_zero_of_trace_squares
  rw [q.symm.eq]
  exact cyclic_perpendicular h p q s

def remainder (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℚ × Matrix V V ℚ →ₗ[ℚ] Matrix V V ℚ :=
  (commutator G).comp (LinearMap.snd _ _ _) - LinearMap.fst _ _ _

def liftPairs (c : Corners G) : Submodule ℚ (Matrix V V ℚ × Matrix V V ℚ) :=
  (primitive c).prod (skewEdges G) ⊓ (closeSpace G).comap (remainder G)

def liftable (c : Corners G) : Submodule ℚ (Matrix V V ℚ) :=
  (liftPairs c).map (LinearMap.fst _ _ _)

lemma liftable_iff (Y : Matrix V V ℚ) : Y ∈ liftable c ↔ Y ∈ primitive c ∧
    ∃ W ∈ skewEdges G, ∀ ⦃i j⦄, i ≠ j → ¬G.Adj i j → commutator G W i j = Y i j := by
  constructor
  · rintro ⟨⟨X,W⟩,p,rfl⟩
    refine ⟨p.1.1,W,p.1.2,fun i j n e => ?_⟩
    have r : commutator G W - X ∈ closeSpace G := p.2
    exact sub_eq_zero.mp (r.2 n e)
  rintro ⟨s,W,p,t⟩
  refine ⟨(Y,W), ⟨⟨s,p⟩,?_⟩,rfl⟩
  change commutator G W - Y ∈ closeSpace G
  have v : Y.IsSymm := s.1.2.1
  exact ⟨(commutator_symm p).sub v,fun i j n e => sub_eq_zero.mpr (t n e)⟩

theorem lift_rank (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    Module.finrank ℚ (liftable c) ≤ Module.finrank ℚ (edgeKernel G) := by
  let f := LinearMap.fst ℚ (Matrix V V ℚ) (Matrix V V ℚ)
  have s : (liftPairs c).map (remainder G) ≤ edgeKernel G := by
    rintro _ ⟨⟨Y,W⟩,p,rfl⟩
    exact lift_remainder h (W := W) (Y := Y) p.1.2 p.1.1.1 p.2
  have k : liftPairs c ⊓ LinearMap.ker (remainder G) ≤ liftPairs c ⊓ LinearMap.ker f := by
    rintro ⟨Y,W⟩ ⟨p,m⟩
    have e : commutator G W = Y := sub_eq_zero.mp (show commutator G W - Y = 0 from m)
    have t : Y ∈ primitive c := p.1.1
    have r : W ∈ skewEdges G := p.1.2
    refine ⟨p,?_⟩
    change Y = 0
    rw [← e]
    exact cyclic_zero h r (e.symm ▸ t : commutator G W ∈ primitive c)
  have a := Submodule.finrank_mono s
  have b := Submodule.finrank_mono k
  have d := restrict_rank (liftPairs c) (remainder G)
  have e := restrict_rank (liftPairs c) f
  change Module.finrank ℚ ((liftPairs c).map f) ≤ _
  omega

theorem lift_codimension (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    Module.finrank ℚ (liftable c) + 41 ≤ Module.finrank ℚ (primitive c) := by
  have u := lift_rank h c
  have k := edge_kernel_bound h
  have s := primitive_dimension h c
  omega

theorem no_edge_lift (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    ∃ Y ∈ primitive c, Y ≠ 0 ∧ ∀ W : Matrix V V ℚ, Wᵀ = -W →
      (∀ ⦃i j⦄, ¬G.Adj i j → W i j = 0) →
      ∃ i j, i ≠ j ∧ ¬G.Adj i j ∧ (G.adjMatrix ℚ * W - W * G.adjMatrix ℚ) i j ≠ Y i j := by
  have u : ¬ primitive c ≤ liftable c := by
    intro l
    have t := Submodule.finrank_mono l
    have a := lift_codimension h c
    omega
  obtain ⟨Y,p,n⟩ := Set.not_subset.mp u
  refine ⟨Y,p,fun e => n (e.symm ▸ (liftable c).zero_mem),?_⟩
  intro W w k
  by_contra! e
  exact n ((liftable_iff Y).mpr ⟨p,W,⟨w,k⟩,fun i j => e i j⟩)

end Conway99.Correspondence
