module

public import Conway99.BalancedSurplus

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

noncomputable def tip (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : V := mate h a.fst a.snd

lemma tip_left (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : G.Adj a.fst (tip h a) :=
  (mate_adj h a.adj).1

lemma tip_right (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : G.Adj a.snd (tip h a) :=
  (mate_adj h a.adj).2

lemma tip_flip (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : tip h a.symm = tip h a :=
  mate_eq h a.adj.symm (tip_right h a) (tip_left h a)

lemma tip_turn (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : tip h (turn h a) = a.fst :=
  mate_eq h (turn h a).adj a.adj.symm (tip_left h a).symm

lemma tip_missing (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a b) :
    ¬ G.Adj a.fst (tip h b) := by
  intro e
  have t := square_iff.mp p
  have m : tip h b ∈ Diagonal.common G a.fst b.snd := Diagonal.mem_common.mpr ⟨e,tip_right h b⟩
  rw [t.parents h,mem_insert,mem_singleton] at m
  exact t.rot.missing h ((m.resolve_right (tip_left h b).ne.symm) ▸ (tip_left h b).symm)

lemma tip_separate (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a b) :
    a.fst ≠ tip h b :=
  fun e => (square_iff.mp p).missing h (e.symm ▸ (tip_right h b).symm)

lemma tip_inert (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a b) :
    ¬ G.Adj a.snd (tip h b) := by
  simpa only [tip_flip] using! tip_missing h (parallel_symm p)

lemma tip_clear (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a b) :
    a.snd ≠ tip h b := by
  simpa only [tip_flip] using! tip_separate h (parallel_symm p)

lemma two_comm (a b : G.Dart) : twoSteps G a b = twoSteps G b a := by
  have t : (twoSteps G).IsSymm := by
    rw [Matrix.IsSymm, twoSteps, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_one, ((parallel G).isSymm_adjMatrix (α := ℚ)).eq]
  exact t.apply b a

omit [Fintype V] in
lemma once_flip (a b : G.Dart) : once a b.symm = once a b := by
  simp only [once,_root_.SimpleGraph.Dart.symm_symm,add_comm]

omit [Fintype V] in
lemma once_reverse (a b : G.Dart) : once a.symm b.symm = once a b := by
  simp only [once, parallel_reverse]

omit [Fintype V] in
lemma once_comm (a b : G.Dart) : once a b = once b a := by
  have s (d e : G.Dart) : (parallel G).adjMatrix ℚ d e = (parallel G).adjMatrix ℚ e d :=
    ((parallel G).isSymm_adjMatrix (α := ℚ)).apply e d
  rw [once,once,s a b,← parallel_reverse a b.symm,_root_.SimpleGraph.Dart.symm_symm,s a.symm b]

lemma twice_comm (a b : G.Dart) : twice a b = twice b a := by
  rw [twice,twice,two_comm a b,← two_reverse a b.symm,_root_.SimpleGraph.Dart.symm_symm,
    two_comm a.symm b]

omit [Fintype V] in
lemma once_nonneg (a b : G.Dart) : 0 ≤ once a b := by
  simp only [once,_root_.SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

lemma twice_nonneg (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) : 0 ≤ twice a b :=
  add_nonneg (steps_entries h a b).1 (steps_entries h a b.symm).1

lemma once_parallel (h : G.IsSRGWith 99 14 1 2) (p : (parallel G).Adj a b) :
    once a b = 1 := by
  have n : ¬ (parallel G).Adj a b.symm :=
    fun q => (square_iff.mp q).missing h (square_iff.mp p).2.2.2.2.2.symm
  simp [once,p,n]

omit [Fintype V] in
lemma once_ne (e : once a b ≠ 0) : (parallel G).Adj a b ∨ (parallel G).Adj a b.symm := by
  by_contra! p
  exact e (by simp [once,p.1,p.2])

lemma once_dots (a : G.Dart) (f : G.Dart → ℚ) (s : ∀ b, f b.symm = f b) :
    ∑ b, once a b * f b = 2 * ∑ b ∈ (parallel G).neighborFinset a, f b := by
  have t := reverse_sum (fun b => (parallel G).adjMatrix ℚ a b * f b)
  simp_rw [s] at t
  simp only [once,add_mul,sum_add_distrib,t,← two_mul]
  exact congrArg (2 * ·) (_root_.SimpleGraph.adjMatrix_mulVec_apply _ _ _)

lemma twice_dots (a : G.Dart) (f : G.Dart → ℚ) (s : ∀ b, f b.symm = f b) :
    ∑ b, twice a b * f b = 2 * ∑ b, twoSteps G a b * f b := by
  have t := reverse_sum (fun b => twoSteps G a b * f b)
  simp_rw [s] at t
  simp only [twice,add_mul,sum_add_distrib,t,← two_mul]

noncomputable def tipContact (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) : ℚ :=
  G.adjMatrix ℚ (tip h a) (tip h b)

noncomputable def tipLoad (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) : ℚ :=
  G.adjMatrix ℚ (tip h a) b.fst + G.adjMatrix ℚ (tip h a) b.snd

noncomputable def otherTurns (h : G.IsSRGWith 99 14 1 2)
    (f : G.Dart → ℚ) (b : G.Dart) : ℚ := f (turn h b) + f (turn h (turn h b))

lemma turns_flip (h : G.IsSRGWith 99 14 1 2) {f : G.Dart → ℚ}
    (s : ∀ b, f b.symm = f b) (b : G.Dart) :
    otherTurns h f b.symm = otherTurns h f b := by
  rw [otherTurns,otherTurns,← bend_twice h b.symm,← bend_twice h b,s,s,bend_turn,
    ← bend_turn h b.symm,_root_.SimpleGraph.Dart.symm_symm,add_comm]

noncomputable def allStarts (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) : ℚ :=
  once a b + once (turn h a) b + once (turn h (turn h a)) b

end Conway99.Correspondence
