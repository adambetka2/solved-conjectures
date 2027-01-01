module

public import Conway99.BalancedFaces

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest CornerForms

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

variable {X Y : Matrix V V ℚ}

noncomputable def triad (h : G.IsSRGWith 99 14 1 2) (f : G.Dart → ℚ) (a : G.Dart) :=
  f a + f (turn h a) + f (turn h (turn h a))

lemma triad_fixed (h : G.IsSRGWith 99 14 1 2) (f : G.Dart → ℚ) (a : G.Dart) :
    triad h f (turn h a) = triad h f a := by
  rw [triad,triad,turn_thrice]
  ring

lemma triad_pair (h : G.IsSRGWith 99 14 1 2) (f g : G.Dart → ℚ) :
    ∑ a, triad h f a * triad h g a = 3 * ∑ a, triad h f a * g a := by
  have t := Equiv.sum_comp (rotation h) (fun a => triad h f a * g a)
  have s := Equiv.sum_comp (rotation h) (fun a => triad h f a * g (turn h a))
  simp only [show ∀ a, rotation h a = turn h a from fun _ => rfl,triad_fixed] at t s
  change (∑ a, triad h f a * (g a + g (turn h a) + g (turn h (turn h a)))) = _
  simp only [mul_add,sum_add_distrib,s,t]
  ring

def dartHead (G : _root_.SimpleGraph V) (f : V → ℚ) (a : G.Dart) := f a.fst

omit [DecidableEq V] in
lemma head_dot (X : Matrix V V ℚ) (f : V → ℚ) :
    ∑ a, onDarts G X a * dartHead G f a =
      ∑ i, (X * G.adjMatrix ℚ) i i * f i := by
  change (∑ a : G.Dart, X a.fst a.snd * f a.fst) = _
  rw [dart_totals G (fun i j => X i j * f i)]
  simp only [_root_.SimpleGraph.mul_adjMatrix_apply,sum_mul]

omit [DecidableEq V] in
lemma head_square (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    ∑ a, dartHead G f a ^ 2 = 14 * ∑ i, f i ^ 2 := by
  unfold dartHead
  rw [dart_totals G (fun i _ => f i ^ 2)]
  simp only [sum_const,nsmul_eq_mul,_root_.SimpleGraph.card_neighborFinset_eq_degree,
    show ∀ x, G.degree x = 14 from h.regular,Nat.cast_ofNat,mul_sum]

lemma head_adjacent (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    ∑ a, dartHead G f (turn h (turn h a)) * dartHead G f a =
      ∑ a, dartHead G f (turn h a) * dartHead G f a := by
  have t := Equiv.sum_comp (rotation h)
    (fun a => dartHead G f (turn h (turn h a)) * dartHead G f a)
  simp only [show ∀ a, rotation h a = turn h a from fun _ => rfl,turn_thrice] at t
  rw [← t]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq V] in
lemma head_reverse (s : X.IsSymm) (f : V → ℚ) :
    ∑ a : G.Dart, X a.fst a.snd * f a.snd =
      ∑ a : G.Dart, X a.fst a.snd * f a.fst := by
  have t := reverse_sum (fun a : G.Dart => X a.fst a.snd * f a.fst)
  change (∑ a : G.Dart, X a.snd a.fst * f a.snd) = _ at t
  simp_rw [s.apply] at t
  exact t

lemma close_step (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ closeSpace G)
    {k : V} (e : G.Adj i j) (f : G.Adj i k) (g : G.Adj j k) :
    (Y * G.adjMatrix ℚ) i j = Y i i + Y i k := by
  rw [_root_.SimpleGraph.mul_adjMatrix_apply,← sum_pair f.ne (f := Y i)]
  symm
  refine sum_subset ?_ ?_
  · simpa only [insert_subset_iff,singleton_subset_iff,_root_.SimpleGraph.mem_neighborFinset]
      using And.intro e.symm g
  intro u m n
  have b : G.Adj j u := by simpa using m
  simp only [mem_insert,mem_singleton,not_or] at n
  exact p.2 (Ne.symm n.1) fun c => n.2 (Diagonal.unique h e c b f g)

lemma triad_shift (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ closeSpace G)
    (a : G.Dart) : triad h (onDarts G Y) a =
      shift G Y a.fst a.snd - Y a.fst a.fst - Y a.snd a.snd := by
  obtain ⟨e,f⟩ := mate_adj h a.adj
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj p.1,close_step h p a.adj e f,
    close_step h p a.adj.symm f e,triad]
  change Y a.fst a.snd + Y a.snd (mate h a.fst a.snd) +
    Y (turn h (turn h a)).fst (turn h (turn h a)).snd = _
  rw [turn_twice]
  change Y a.fst a.snd + Y a.snd (mate h a.fst a.snd) +
    Y (mate h a.fst a.snd) a.fst = _
  rw [Matrix.IsSymm.apply p.1 a.fst (mate h a.fst a.snd)]
  ring

lemma trace_darts (p : Y ∈ closeSpace G) (s : X.IsSymm) :
    (Y * X).trace = ∑ i, Y i i * X i i + ∑ a : G.Dart, Y a.fst a.snd * X a.fst a.snd := by
  rw [dart_totals G (fun i j => Y i j * X i j),← sum_add_distrib]
  unfold Matrix.trace
  refine sum_congr rfl ?_
  intro i _
  rw [diag_apply,Matrix.mul_apply,
    ← sum_insert (s := G.neighborFinset i) (a := i) (f := fun j => Y i j * X i j) (by simp)]
  simp_rw [s.apply i]
  symm
  refine sum_subset (subset_univ _) ?_
  intro j _ n
  simp only [mem_insert,_root_.SimpleGraph.mem_neighborFinset,not_or] at n
  rw [p.2 (Ne.symm n.1) n.2,zero_mul]

lemma close_zero_row (p : Y ∈ closeSpace G) (r : Y * onesMatrix V = 0) (i : V) :
    (Y * G.adjMatrix ℚ) i i = -Y i i ∧ shift G Y i i = -Y i i := by
  have t := congrArg (fun M => M i i) r
  rw [close_row p,Matrix.zero_apply] at t
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,symm_adj p.1]
  constructor <;> linarith

lemma triad_trace (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ closeSpace G)
    (r : Y * onesMatrix V = 0) :
    3 * (Y * shift G Y).trace =
      (∑ a, triad h (onDarts G Y) a ^ 2) - 9 * ∑ i, Y i i ^ 2 := by
  have s (i : V) := close_zero_row p r i
  have e := head_dot (G := G) Y (fun i => Y i i)
  simp only [fun i => (s i).1,neg_mul,← sq,sum_neg_distrib] at e
  change (∑ a : G.Dart, Y a.fst a.snd * Y a.fst a.fst) = -∑ i, Y i i ^ 2 at e
  have d := head_reverse (G := G) p.1 (fun i => Y i i)
  have f := triad_pair h (onDarts G Y) (onDarts G Y)
  simp only [← sq,triad_shift h p] at f
  have z : (∑ a, triad h (onDarts G Y) a ^ 2) =
      3 * ∑ a : G.Dart, Y a.fst a.snd *
        (shift G Y a.fst a.snd - Y a.fst a.fst - Y a.snd a.snd) := by
    simp only [triad_shift h p]
    rw [f]
    exact congrArg (fun q : ℚ => 3 * q) (sum_congr rfl fun _ _ => mul_comm _ _)
  rw [trace_darts p (shift_symm p.1),z]
  simp only [fun i => (s i).2,mul_neg,← sq,sum_neg_distrib,mul_sub,sum_sub_distrib,d,e]
  ring

lemma triad_diagonal (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ closeSpace G)
    (r : Y * onesMatrix V = 0)
    (n : ∀ i, (shift G Y * G.adjMatrix ℚ) i i = -4 * shift G Y i i) :
    let w := triad h (onDarts G Y)
    let d := triad h (dartHead G (fun i => Y i i))
    2 * (∑ a, w a * d a) + (∑ a, d a ^ 2) = -18 * ∑ i, Y i i ^ 2 := by
  let f := dartHead G (fun i => Y i i)
  have s (i : V) := close_zero_row p r i
  have e := head_dot (G := G) (shift G Y) (fun i => Y i i)
  simp only [n,fun i => (s i).2,mul_neg,neg_mul,neg_neg,mul_assoc,← sq,← mul_sum] at e
  change (∑ a, shift G Y a.fst a.snd * f a) = 4 * ∑ i, Y i i ^ 2 at e
  have t (a : G.Dart) : triad h (onDarts G Y) a = shift G Y a.fst a.snd - f a - f (turn h a) :=
    triad_shift h p a
  change 2 * (∑ a, triad h (onDarts G Y) a * triad h f a) +
    (∑ a, triad h f a ^ 2) = _
  rw [triad_pair,show (∑ a, triad h f a ^ 2) = 3 * ∑ a, triad h f a * f a by
    simpa only [sq] using triad_pair h f f]
  have u : ∑ a, f (turn h (turn h a)) * f a = ∑ a, f (turn h a) * f a := head_adjacent h _
  have g : ∑ a, f a ^ 2 = 14 * ∑ i, Y i i ^ 2 := head_square h _
  simp only [t]
  simp only [triad,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,← sq,e,u,g]
  ring

theorem triangle_squares (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ closeSpace G)
    (r : Y * onesMatrix V = 0)
    (n : ∀ i, (shift G Y * G.adjMatrix ℚ) i i = -4 * shift G Y i i) :
    let w := triad h (onDarts G Y)
    let d := triad h (dartHead G (fun i => Y i i))
    6 * (Y * shift G Y).trace = ∑ a, (w a ^ 2 + (w a + d a) ^ 2) := by
  have t := triad_trace h p r
  have e := triad_diagonal h p r n
  dsimp only at e ⊢
  simp only [add_sq,sum_add_distrib,mul_assoc,← mul_sum]
  linarith

theorem negative_shift_zero (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ closeSpace G)
    (n : shift G Y * G.adjMatrix ℚ = (-4 : ℚ) • shift G Y) : shift G Y = 0 := by
  have s := shift_symm (G := G) p.1
  have e : shift G (shift G Y) = (-7 : ℚ) • shift G Y := by
    have d := congrArg transpose n
    rw [transpose_mul,TriangleForest.adjMatrix_transpose,s.eq,transpose_smul,s.eq] at d
    rw [shift_apply G (shift G Y),d,n]
    module
  have f : shift G Y * onesMatrix V = 0 := by
    have b := congrArg (fun M => M * onesMatrix V) n
    rw [Matrix.mul_assoc,Matrix.smul_mul,adjMatrix_mul_ones h,Matrix.mul_smul] at b
    ext i j
    have d := congrArg (fun M => M i j) b
    simp only [Matrix.smul_apply,smul_eq_mul] at d
    rw [Matrix.zero_apply]
    linarith
  have r : Y * onesMatrix V = 0 := by
    have a := shift_centered h (X := Y + (1/7 : ℚ) • shift G Y) (by
      rw [map_add,map_smul,e,smul_smul]
      module)
    rwa [Matrix.add_mul,Matrix.smul_mul,f,smul_zero,add_zero] at a
  have m := triangle_squares h p r (by
    intro i
    rw [n,Matrix.smul_apply,smul_eq_mul])
  have t : 0 ≤ 6 * (Y * shift G Y).trace := by
    rw [m]
    exact sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have g := shift_pairing (G := G) Y (shift G Y)
  rw [e,Matrix.mul_smul,trace_smul,smul_eq_mul] at g
  apply eq_zero_of_trace_squares
  rw [s.eq]
  linarith only [g,t,symmetric_trace s]

end Conway99.Correspondence
