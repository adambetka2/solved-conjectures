module

public import Conway99.LocalColumns

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ} {c : Corners G}

def ColumnRecovery : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] (H : _root_.SimpleGraph U) [DecidableRel H.Adj],
    H.IsSRGWith 99 14 1 2 → ∀ (d : Corners H) (x : U),
      Set.InjOn (columnShift H x (-4)) (residual d : Set (Matrix U U ℚ))

theorem residual_collision (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (x : V) :
    ∃ X ∈ residual c, X ≠ 0 ∧ columnShift G x (-4) X = 0 := by
  have n : eigenColumns G (residual c) x (-4) ≠ ⊥ := by
    intro e
    have d := (residual_columns h c x).2
    rw [e,finrank_bot] at d
    omega
  obtain ⟨X,p,q⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  exact ⟨X,p.1,q,p.2⟩

theorem recovery_iff_nonexistence : ColumnRecovery ↔ Transport.nonexistence := by
  constructor
  · intro f g
    obtain ⟨H,d,h⟩ := conway99Problem_iff_exists_isSRGWith.mp g
    obtain ⟨c⟩ := corners_exist H
    obtain ⟨X,p,n,e⟩ := residual_collision h c 0
    exact n (f H h c 0 p (residual c).zero_mem (e.trans (map_zero _).symm))
  · intro n V _ _ G _ h
    exact (n (conway99Problem_of_isConway99
      ((isStronglyRegular_iff_isSRGWith (SimpleGraph.ofMathlib G) 99 14 1 2).mpr h))).elim

variable {x i j k y : V} {M : Matrix V V ℚ} {r : ℚ}

lemma shifted_column_zero (h : G.IsSRGWith 99 14 1 2) (p : Balanced G X)
    (a : 2 * r + 1 ≠ 0) (e : G.adjMatrix ℚ * X - r • X = 0) : X = 0 := by
  have t := sub_eq_zero.mp e
  have u := congrArg transpose t
  rw [transpose_mul, p.symm.eq, TriangleForest.adjMatrix_transpose, transpose_smul, p.symm.eq] at u
  ext i j
  rw [Matrix.zero_apply]
  by_cases m : j ∈ Diagonal.across G i
  · obtain ⟨y,z,q⟩ := circuit_of_across h m
    have f := p.equal q
    rw [shift_apply,t,u, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,p.square q] at f
    rw [p.square q, neg_eq_zero]
    apply (mul_eq_zero.mp (show (2*r+1) * X y z = 0 by linarith)).resolve_left a
  by_cases n : i = j
  · subst j; exact p.diag i
  exact p.edge (by_contra fun b => m (Diagonal.mem_across.mpr ⟨n,b⟩))

lemma projected_symmetry (p : X.IsSymm) (r : ℚ) :
    let M := G.adjMatrix ℚ * X - r • X
    (M * G.adjMatrix ℚ - r • M).IsSymm := by
  dsimp only
  rw [show G.adjMatrix ℚ * X - r • X = (G.adjMatrix ℚ - r • (1 : Matrix V V ℚ)) * X by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]]
  rw [show ∀ N : Matrix V V ℚ, N * G.adjMatrix ℚ - r • N =
    N * (G.adjMatrix ℚ - r • (1 : Matrix V V ℚ)) from fun N => by
      rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]]
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_sub, TriangleForest.adjMatrix_transpose,
    transpose_smul, transpose_one, p.eq, Matrix.mul_assoc]

lemma star_center (x : V) (r : ℚ) (a : r + 1 ≠ 0)
    (p : (M * G.adjMatrix ℚ - r • M).IsSymm)
    (s : ∀ i, ∑ j, M i j = 0)
    (z : ∀ i, M x i = 0) (w : ∀ i j, j ∈ Diagonal.across G x → M i j = 0) (y : V) :
    M y x = 0 := by
  have f := p.apply x y
  simp only [Matrix.sub_apply, _root_.SimpleGraph.mul_adjMatrix_apply, Matrix.smul_apply,
    smul_eq_mul,z,sum_const_zero] at f
  have u : M y x + ∑ j ∈ G.neighborFinset x, M y j = 0 := by
    rw [← sum_insert (by simp : x ∉ G.neighborFinset x), ← s y]
    refine sum_subset (subset_univ _) ?_
    intro j _ n
    simp only [mem_insert, _root_.SimpleGraph.mem_neighborFinset, not_or] at n
    exact w y j (Diagonal.mem_across.mpr ⟨Ne.symm n.1,n.2⟩)
  exact (mul_eq_zero.mp (show (r + 1) * M y x = 0 by linarith)).resolve_left a

lemma star_product (w : ∀ i j, ¬ G.Adj x j → M i j = 0) (i j : V) :
    (M * G.adjMatrix ℚ) i j = ∑ u ∈ Diagonal.common G x j, M i u := by
  rw [_root_.SimpleGraph.mul_adjMatrix_apply]
  symm
  refine sum_subset (inter_subset_right (s₁ := G.neighborFinset x)) ?_
  intro u m n
  exact w i u fun e => n (Diagonal.mem_common.mpr ⟨e,by simpa using m⟩)

lemma star_triangle (h : G.IsSRGWith 99 14 1 2) (w : ∀ i j, ¬ G.Adj x j → M i j = 0)
    (b : G.Adj x i) (d : G.Adj x k) (t : G.Adj i k) (y : V) :
    (M * G.adjMatrix ℚ) y i = M y k := by
  rw [star_product w]
  exact sum_eq_single_of_mem k (Diagonal.mem_common.mpr ⟨d,t⟩) fun j m n =>
    (n (Diagonal.unique h b (Diagonal.mem_common.mp m).1 (Diagonal.mem_common.mp m).2 d t)).elim

lemma star_square (h : G.IsSRGWith 99 14 1 2) (b : G.Adj x i) (d : G.Adj x j)
    (n : i ≠ j) (e : ¬ G.Adj i j) : ∃ y, circuit G x i y j := by
  obtain ⟨u,v,t,a,f,g,k,q⟩ := two_parents h n e
  by_cases r : x = u
  · subst u; exact ⟨v,t,n,b,g,k.symm,d.symm⟩
  exact ⟨u,r,n,b,a,f.symm,d.symm⟩

lemma star_ratio (h : G.IsSRGWith 99 14 1 2)
    (w : ∀ i j, ¬ G.Adj x j → M i j = 0)
    (p : (M * G.adjMatrix ℚ - r • M).IsSymm)
    (z : ∀ ⦃i j⦄, G.Adj i j → M i j = 0) (s : ∀ i, M i i = 0)
    (b : G.Adj x i) (d : G.Adj x k) (t : G.Adj i k)
    (u : G.Adj x j) (n : i ≠ j) (e : ¬ G.Adj i j) :
    M k j = -r * M i j := by
  obtain ⟨y,q⟩ := star_square h b u n e
  have g (a : V) : (M * G.adjMatrix ℚ) a y = M a i + M a j := by
    rw [star_product w,q.parents h,sum_pair n]
  have f := p.apply i y
  have l := p.apply k y
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_triangle h w b d t,
    star_triangle h w d b t.symm,g,s,z t.symm,z q.2.2.2.1.symm,w i y (q.missing h),
    w k y (q.missing h)] at f l
  linear_combination -l - r * f

lemma star_rows (h : G.IsSRGWith 99 14 1 2)
    (w : ∀ i j, ¬ G.Adj x j → M i j = 0)
    (p : (M * G.adjMatrix ℚ - r • M).IsSymm)
    (z : ∀ ⦃i j⦄, G.Adj i j → M i j = 0) (s : ∀ i, M i i = 0)
    (a : r ^ 2 ≠ 1) (b : G.Adj x i) (j : V) : M i j = 0 := by
  by_cases u : G.Adj x j
  · by_cases n : i = j
    · subst j; exact s i
    by_cases e : G.Adj i j
    · exact z e
    obtain ⟨k,d,t⟩ := Diagonal.triangle h b
    have m : k ≠ j := by rintro rfl; exact e t
    have o : ¬ G.Adj k j := fun l => n (Diagonal.unique h d b t.symm u l)
    have g := star_ratio h w p z s b d t u n e
    have f := star_ratio h w p z s d b t.symm u m o
    rw [g] at f
    exact (mul_eq_zero.mp (show (r ^ 2 - 1) * M i j = 0 by linarith)).resolve_left (sub_ne_zero.mpr a)
  exact w i j u

theorem star_vanishing (h : G.IsSRGWith 99 14 1 2) (x : V)
    (a : r ^ 2 ≠ 1) (p : (M * G.adjMatrix ℚ - r • M).IsSymm)
    (e : ∀ i, ∑ j, M i j = 0)
    (z : ∀ ⦃i j⦄, G.Adj i j → M i j = 0) (s : ∀ i, M i i = 0)
    (v : ∀ i j, j ∈ Diagonal.across G x → M i j = 0) : M = 0 := by
  have f (i : V) : M x i = 0 := by
    by_cases q : x = i
    · subst i; exact s x
    by_cases b : G.Adj x i
    · exact z b
    exact v _ _ (Diagonal.mem_across.mpr ⟨q,b⟩)
  have w (i j : V) (b : ¬ G.Adj x j) : M i j = 0 := by
    by_cases q : x = j
    · subst j
      exact star_center x r (by intro l; apply a; rw [show r = -1 by linarith]; norm_num) p e f v i
    exact v _ _ (Diagonal.mem_across.mpr ⟨q,b⟩)
  have g {i k : V} (b : G.Adj x i) (d : G.Adj x k) (t : G.Adj i k) (y : V) :
      M y k = r * M y i := by
    have l := p.apply i y
    have u : (M * G.adjMatrix ℚ) i y = 0 := by
      rw [_root_.SimpleGraph.mul_adjMatrix_apply]
      exact sum_eq_zero fun j _ => star_rows h w p z s a b j
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, star_triangle h w b d t, u, star_rows h w p z s a b y] at l
    linarith
  ext y i
  rw [Matrix.zero_apply]
  by_cases b : G.Adj x i
  · obtain ⟨k,d,t⟩ := Diagonal.triangle h b
    have l := g d b t.symm y
    rw [g b d t y] at l
    exact (mul_eq_zero.mp (show (r ^ 2 - 1) * M y i = 0 by linarith)).resolve_left (sub_ne_zero.mpr a)
  exact w _ _ b

lemma balanced_from_across (h : G.IsSRGWith 99 14 1 2) (x : V) (p : Balanced G X)
    (a : r ^ 2 ≠ 1) (b : 2 * r + 1 ≠ 0)
    (v : ∀ j ∈ Diagonal.across G x, columnShift G j r X = 0) : X = 0 := by
  refine shifted_column_zero h p b (star_vanishing h x a (projected_symmetry p.symm r) ?_ ?_ ?_ ?_)
  · intro i
    have l := p.toOpposed.balanced h p.edge_sum
    have f : (G.adjMatrix ℚ * X - r • X) * onesMatrix V = 0 := by
      rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,l,Matrix.mul_zero,smul_zero,sub_zero]
    simpa only [Matrix.mul_apply,onesMatrix,Matrix.of_apply,mul_one,Matrix.zero_apply] using
      congrArg (fun N => N i i) f
  · intro i j m
    rw [Matrix.sub_apply, Matrix.smul_apply, p.edge m, smul_zero, symm_adj p.symm, p.edge_sum m.symm, sub_zero]
  · intro i
    rw [Matrix.sub_apply, Matrix.smul_apply, p.diag, smul_zero, sub_zero, symm_adj p.symm,
      _root_.SimpleGraph.mul_adjMatrix_apply]
    exact sum_eq_zero fun j m => p.edge (by simpa using m)
  · intro i j m
    exact congrFun (v j m) i

theorem across_recovery (h : G.IsSRGWith 99 14 1 2) (x : V)
    (a : r ^ 2 ≠ 1) (b : 2 * r + 1 ≠ 0)
    (p : Balanced G X) (q : Balanced G Y)
    (e : ∀ j ∈ Diagonal.across G x, columnShift G j r X = columnShift G j r Y) :
    X = Y := by
  refine sub_eq_zero.mp (balanced_from_across (r := r) h x ((balancedSpace G).sub_mem p q) a b ?_)
  intro j m
  rw [map_sub, e j m, sub_self]

theorem residual_separation (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (x : V) :
    ∃ X ∈ residual c, columnShift G x (-4) X = 0 ∧
      ∀ y, ∃ j ∈ Diagonal.across G y, columnShift G j (-4) X ≠ 0 := by
  obtain ⟨X,p,n,d⟩ := residual_collision h c x
  refine ⟨X,p,d,fun y => ?_⟩
  by_contra! e
  exact n (balanced_from_across (r := -4) h y
    ⟨residual_signs h p,fun _ _ => residual_edge h p,fun _ _ _ _ => residual_equal h p⟩
    (by norm_num) (by norm_num) e)

lemma residual_balanced (h : G.IsSRGWith 99 14 1 2) (p : X ∈ residual c) :
    Balanced G X :=
  ⟨residual_signs h p,fun _ _ => residual_edge h p,fun _ _ _ _ => residual_equal h p⟩

lemma balanced_decomposition (h : G.IsSRGWith 99 14 1 2) (p : Balanced G X) :
    shift G (shift G X) + commutator G (commutator G X) = (49 : ℚ) • X := by
  have t := p.toOpposed.balanced h p.edge_sum
  have u := congrArg transpose t
  rw [transpose_mul, onesMatrix_transpose, p.symm.eq, transpose_zero] at u
  let A := G.adjMatrix ℚ
  have a : A * (A * X) = (12 : ℚ) • X - A * X := by
    rw [← Matrix.mul_assoc,show A * A = _ from adjMatrix_sq_rat h, Matrix.add_mul, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, u, smul_zero, add_zero]
  have b : X * (A * A) = (12 : ℚ) • X - X * A := by
    rw [show A * A = _ from adjMatrix_sq_rat h,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.mul_one,Matrix.mul_smul,t,smul_zero,add_zero]
  simp only [shift_apply, commutator_apply, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc, ← show A = G.adjMatrix ℚ from rfl, a, b]
  module

lemma residual_commuting (h : G.IsSRGWith 99 14 1 2) (p : X ∈ residual c)
    (e : commutator G X = 0) : X = 0 := by
  have z := residual_balanced h p
  have t := balanced_decomposition h z
  rw [e,map_zero,add_zero] at t
  obtain ⟨B,q,f⟩ := residual_shift h p
  have b := vanishing_pair z.diag z.edge q
  have s : (X * shift G (shift G X)).trace = (shift G (shift G X) * B).trace := by
    rw [shift_pairing, ← shift_pairing X (shift G X), ← f]
  apply eq_zero_of_trace_squares
  rw [t, Matrix.mul_smul, Matrix.smul_mul, trace_smul, trace_smul, b, smul_zero, smul_eq_mul] at s
  rw [z.symm.eq]
  linarith

omit [DecidableEq V] in
lemma bracket_energy (p : X.IsSymm) :
    (X * commutator G (commutator G X)).trace =
      (commutator G X * (commutator G X)ᵀ).trace := by
  have t : (commutator G X)ᵀ = - commutator G X := by
    rw [commutator_apply, transpose_sub, transpose_mul, transpose_mul, p.eq,
      TriangleForest.adjMatrix_transpose, neg_sub]
  rw [t, Matrix.mul_neg, trace_neg, commutator_apply (commutator G X),
    Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm _ (G.adjMatrix ℚ),
    ← Matrix.mul_assoc, ← trace_sub, ← Matrix.sub_mul, ← neg_sub, Matrix.neg_mul, trace_neg]
  rfl

lemma residual_strict (h : G.IsSRGWith 99 14 1 2) (p : X ∈ residual c) (n : X ≠ 0) :
    (shift G X * shift G X).trace < 49 * (X * X).trace := by
  have z := residual_balanced h p
  have a := congrArg (fun M => (X * M).trace) (balanced_decomposition h z)
  rw [Matrix.mul_add, trace_add, ← shift_pairing X, bracket_energy z.symm, Matrix.mul_smul,
    trace_smul, smul_eq_mul] at a
  have f : 0 < (commutator G X * (commutator G X)ᵀ).trace :=
    lt_of_le_of_ne (trace_squares_nonneg _) fun e =>
      n (residual_commuting h p (eq_zero_of_trace_squares e.symm))
  linarith

def columnPair (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℚ) (i j : V) :
    ℚ := columnShift G i (-4) X j + columnShift G j (-4) X i

omit [DecidableEq V] in
lemma pair_shift (p : X.IsSymm) (i j : V) :
    columnPair G X i j = shift G X i j + 7 * X i j := by
  change (G.adjMatrix ℚ * X - (-4 : ℚ) • X) j i + (G.adjMatrix ℚ * X - (-4 : ℚ) • X) i j = _
  rw [shift_apply, Matrix.add_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, p.apply i j, symm_adj p i j]
  ring

theorem residual_sign_change (h : G.IsSRGWith 99 14 1 2) (p : X ∈ residual c) (n : X ≠ 0) :
    ∃ i u j v, circuit G i u j v ∧ columnPair G X i j * columnPair G X u v < 0 := by
  by_contra! e
  have z := residual_balanced h p
  have f (i j : V) : 49 * (X i j * X j i) ≤ shift G X i j * shift G X j i := by
    rw [z.symm.apply i j,(shift_symm z.symm).apply i j]
    by_cases m : j ∈ Diagonal.across G i
    · obtain ⟨u,v,q⟩ := circuit_of_across h m
      have l := e i u j v q
      rw [pair_shift z.symm,pair_shift z.symm, ← z.equal q, z.square q] at l
      rw [z.square q]
      linarith
    have d : X i j = 0 := by
      by_cases a : i = j
      · subst j; exact z.diag i
      exact z.edge (by_contra fun b => m (Diagonal.mem_across.mpr ⟨a,b⟩))
    rw [d,zero_mul,mul_zero]
    exact mul_self_nonneg _
  apply (residual_strict h p n).not_ge
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => f i j

theorem edge_detection (h : G.IsSRGWith 99 14 1 2) (p : X ∈ residual c) (n : X ≠ 0) :
    ∃ i j, G.Adj i j ∧ columnShift G i (-4) X ≠ 0 ∧ columnShift G j (-4) X ≠ 0 := by
  obtain ⟨i,u,j,v,q,s⟩ := residual_sign_change h p n
  have t {a b : V} (e : columnPair G X a b ≠ 0) :
      columnShift G a (-4) X ≠ 0 ∨ columnShift G b (-4) X ≠ 0 := by
    by_contra! l
    exact e (by simp [columnPair,l.1,l.2])
  obtain ⟨_,_,a,b,d,f⟩ := q
  rcases t (left_ne_zero_of_mul (ne_of_lt s)) with l | l <;>
    rcases t (right_ne_zero_of_mul (ne_of_lt s)) with k | k
  · exact ⟨i,u,a,l,k⟩
  · exact ⟨i,v,f.symm,l,k⟩
  · exact ⟨j,u,b.symm,l,k⟩
  · exact ⟨j,v,d,l,k⟩

theorem cover_recovery (h : G.IsSRGWith 99 14 1 2) (S : Set V)
    (a : ∀ ⦃i j⦄, G.Adj i j → i ∈ S ∨ j ∈ S)
    (p : X ∈ residual c) (q : Y ∈ residual c)
    (e : ∀ i ∈ S, columnShift G i (-4) X = columnShift G i (-4) Y) : X = Y := by
  by_contra n
  obtain ⟨i,j,b,f,g⟩ := edge_detection h ((residual c).sub_mem p q) (sub_ne_zero.mpr n)
  rcases a b with l | l
  · exact f (by rw [map_sub,e i l,sub_self])
  exact g (by rw [map_sub,e j l,sub_self])

end Conway99.Correspondence
