module

public import Conway99.StepCoincidences
public import Conway99.EdgeNine

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart}

local notation "P" => _root_.SimpleGraph.adjMatrix ℚ (parallel G)
local notation "E" => flipSum G

def bentSteps (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix G.Dart G.Dart ℚ :=
  Matrix.of fun a b => twoSteps G a b * (firstContact a b + firstContact a.symm b.symm)

local notation "N" => bentSteps G

omit [Fintype V] [DecidableEq V] in
lemma first_cases (a b : G.Dart) : firstContact a b = 0 ∧ ¬ G.Adj a.fst b.fst ∨
    firstContact a b = 1 ∧ G.Adj a.fst b.fst := by
  unfold firstContact
  rw [_root_.SimpleGraph.adjMatrix_apply]
  by_cases e : G.Adj a.fst b.fst <;> simp [e]

lemma bent_apply (a b : G.Dart) :
    N a b = twoSteps G a b * (firstContact a b + firstContact a.symm b.symm) := rfl

lemma bent_nonneg (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) : 0 ≤ N a b := by
  refine mul_nonneg (steps_entries h a b).1 ?_
  rcases first_cases a b with ⟨p,_⟩|⟨p,_⟩ <;> rcases first_cases a.symm b.symm with ⟨q,_⟩|⟨q,_⟩ <;>
    rw [p,q] <;> norm_num

lemma bent_transpose : (N)ᵀ = N := by
  ext a b
  rw [transpose_apply,bent_apply,bent_apply,two_comm b a,first_comm b a,first_comm b.symm a.symm]

lemma bent_reverse (a b : G.Dart) : N a.symm b.symm = N a b := by
  simp only [bent_apply,two_reverse,_root_.SimpleGraph.Dart.symm_symm]
  ring

lemma bent_flip : N * E = E * N := by
  ext a b
  rw [flip_right,flip_left,← bent_reverse a.symm b,_root_.SimpleGraph.Dart.symm_symm]

lemma bent_row (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) : ∑ b, N a b = 24 := by
  simp only [bent_apply,mul_add,sum_add_distrib,two_first h,two_second h]
  norm_num

lemma bent_near (h : G.IsSRGWith 99 14 1 2) (n : N a b ≠ 0) :
    twoSteps G a b.symm = 0 ∧ twoSteps G a b = 1 := by
  have k : twoSteps G a b ≠ 0 := fun e => n (by rw [bent_apply,e,zero_mul])
  have near : twoSteps G a b ≤ 1 ∧ twoSteps G a b.symm = 0 := by
    rcases first_cases a b with ⟨p,_⟩|⟨_,p⟩
    · rcases first_cases a.symm b.symm with ⟨q,_⟩|⟨_,q⟩
      · exact (n (by rw [bent_apply,p,q]; norm_num)).elim
      have l := near_bound h q
      have m := near_reverse h q
      rw [two_reverse] at l m
      exact ⟨l,m⟩
    exact ⟨near_bound h p,near_reverse h p⟩
  refine ⟨near.2,?_⟩
  obtain ⟨m,e⟩ := steps_nat h a b
  rw [e] at k near ⊢
  have u : m ≤ 1 := by exact_mod_cast near.1
  have v : m ≠ 0 := fun z => k (by rw [z]; norm_num)
  exact_mod_cast (by omega : m = 1)

lemma bent_product (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    N a b * twice a b = N a b := by
  by_cases n : N a b = 0
  · rw [n,zero_mul]
  obtain ⟨p,q⟩ := bent_near h n
  rw [twice,p,q]
  ring

lemma parallel_bent (a b : G.Dart) :
    N a b * P a b = 2 * (twoSteps G a b * P a b) := by
  by_cases p : (parallel G).Adj a b
  · have w := square_iff.mp p
    have f : firstContact a b = 1 := by
      rcases first_cases a b with ⟨_,q⟩|⟨q,_⟩
      · exact (q w.2.2.2.2.2.symm).elim
      exact q
    have g : firstContact a.symm b.symm = 1 := by
      rcases first_cases a.symm b.symm with ⟨_,q⟩|⟨q,_⟩
      · exact (q w.2.2.2.1).elim
      exact q
    rw [bent_apply,f,g]
    ring
  rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right p]
  ring

lemma steps_parallel (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    twoSteps G a b * P a b.symm = 0 := by
  by_cases p : (parallel G).Adj a b.symm
  · have w := square_iff.mp p
    have t := near_reverse h (a := a) (b := b.symm) w.2.2.2.2.2.symm
    rw [_root_.SimpleGraph.Dart.symm_symm] at t
    rw [t,zero_mul]
  rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right p,mul_zero]

lemma fold_pairs (X Y : Matrix G.Dart G.Dart ℚ) (p : Yᵀ * E = E * Yᵀ) :
    foldTrace E (X * Yᵀ) = ∑ a, ∑ b, X a b * (Y * E) a b := by
  have e : (X * Yᵀ * E).trace = ∑ a, ∑ b, X a b * (Yᵀ * E) b a := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply (M := X)]
  rw [foldTrace,e]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [p,← transpose_apply (E * Yᵀ),transpose_mul,transpose_transpose,flip_transpose]

lemma steps_total (h : G.IsSRGWith 99 14 1 2) :
    ∑ a : G.Dart, ∑ b, twoSteps G a b * P a b = returnMass G / 2 := by
  have e := fold_pairs (twoSteps G) P (by rw [parallel_transpose,parallel_flip])
  rw [parallel_transpose] at e
  have s : twoSteps G * P = P * (P * P) - (12 : ℚ) • P := by
    rw [twoSteps,Matrix.sub_mul,Matrix.mul_assoc,Matrix.smul_mul,Matrix.one_mul]
  rw [s,fold_sub,fold_smul,fold_parallel h,fold_cube h] at e
  simp only [flip_right,mul_add,steps_parallel h,add_zero] at e
  linarith

lemma fold_bent (h : G.IsSRGWith 99 14 1 2) : foldTrace E N = 0 := by
  have t : foldTrace E N = foldTrace E (N * (1 : Matrix G.Dart G.Dart ℚ)ᵀ) := by
    rw [transpose_one,Matrix.mul_one]
  rw [t,fold_pairs _ _ (by rw [transpose_one,Matrix.one_mul,Matrix.mul_one])]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  rw [Matrix.one_mul,flipSum,of_apply]
  by_cases p : b = a
  · subst p
    rw [bent_apply,two_diagonal h]; ring
  by_cases q : b = a.symm
  · subst q
    have z : twoSteps G a a.symm = 0 := by
      by_contra n
      exact path_cross h n rfl
    rw [bent_apply,z]; ring
  rw [ite_eq_right p,ite_eq_right q]
  ring

lemma fold_bent_square (h : G.IsSRGWith 99 14 1 2) : foldTrace E (N * (P * P)) = 33264 := by
  have e := fold_pairs N (twoSteps G) (by rw [steps_transpose,steps_flip])
  rw [steps_transpose] at e
  have s : N * twoSteps G = N * (P * P) - (12 : ℚ) • N := by
    rw [twoSteps,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
  rw [s,fold_sub,fold_smul,fold_bent h] at e
  simp only [← twice_matrix,bent_product h,bent_row h,sum_const,card_univ,dart_count h,
    nsmul_eq_mul] at e
  norm_num at e
  linarith

lemma fold_bent_parallel (h : G.IsSRGWith 99 14 1 2) : foldTrace E (N * P) = returnMass G := by
  have e := fold_pairs N P (by rw [parallel_transpose,parallel_flip])
  rw [parallel_transpose] at e
  have z (a b : G.Dart) : N a b * P a b.symm = 0 := by
    rw [bent_apply,mul_right_comm,steps_parallel h,zero_mul]
  simp only [flip_right,mul_add,z,add_zero,parallel_bent,← mul_sum,steps_total h] at e
  linarith

lemma fold_bent_twice (h : G.IsSRGWith 99 14 1 2) :
    foldTrace E (N * N) ≤ 33264 + returnMass G := by
  have e := fold_pairs N N (by rw [bent_transpose,bent_flip])
  rw [bent_transpose] at e
  have z (a b : G.Dart) : N a b * (N * E) a b ≤ N a b + 2 * (twoSteps G a b * P a b) := by
    rw [flip_right]
    by_cases n : N a b = 0
    · rw [n]
      have := mul_nonneg (steps_entries h a b).1 (parallel_nonneg a b)
      linarith
    obtain ⟨p,q⟩ := bent_near h n
    have k : twoSteps G a b ≠ 0 := by rw [q]; norm_num
    rw [bent_apply a b.symm,p,zero_mul,add_zero,bent_apply,q]
    rcases first_cases a b with ⟨f,_⟩|⟨f,i⟩ <;> rcases first_cases a.symm b.symm with ⟨g,_⟩|⟨g,j⟩ <;>
      rw [f,g]
    · have := parallel_nonneg a b; linarith
    · have := parallel_nonneg a b; linarith
    · have := parallel_nonneg a b; linarith
    · rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_left (contact_square h k i j)]
      norm_num
  rw [e]
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => z a b).trans (le_of_eq ?_)
  simp only [sum_add_distrib,bent_row h,← mul_sum,steps_total h,sum_const,card_univ,dart_count h,
    nsmul_eq_mul]
  norm_num
  ring

lemma fold_bent_cube (h : G.IsSRGWith 99 14 1 2) :
    23 * returnMass G ≤ foldTrace E (N * (P * (P * P))) := by
  have n : 0 ≤ foldTrace E (N * (twoSteps G * P - (11 : ℚ) • P)) := by
    refine fold_nonneg (product_nonneg (bent_nonneg h) fun a b => ?_)
    rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    exact sub_nonneg.mpr (three_steps h a b)
  have s : N * (twoSteps G * P - (11 : ℚ) • P) = N * (P * (P * P)) - (23 : ℚ) • (N * P) := by
    simp only [twoSteps,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_assoc]
    module
  rw [s,fold_sub,fold_smul,fold_bent_parallel h] at n
  linarith

lemma fold_bent_turn (h : G.IsSRGWith 99 14 1 2) :
    foldTrace E (N * (turnSum h * P)) ≤ bendMass h / 2 := by
  have e := pair_fold N (P * turnSum h) (turned_commute h)
  rw [turned_transpose] at e
  have t : dartPair (N * E) (P * turnSum h * E) ≤ bendMass h := by
    rw [← bend_mass_right h]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    beta_reduce
    rw [← turns_matrix]
    have o : 0 ≤ otherTurns h (once a) b := add_nonneg (once_nonneg _ _) (once_nonneg _ _)
    by_cases v : otherTurns h (once a) b = 0
    · rw [v,mul_zero,mul_zero]
    have w : once a b = 0 := by
      by_contra u
      exact v (turn_once h a b u)
    refine mul_le_mul_of_nonneg_right ?_ o
    have one (c : G.Dart) (z : ¬ (parallel G).Adj a c) : N a c ≤ twoSteps G a c := by
      by_cases k : twoSteps G a c = 0
      · rw [bent_apply,k,zero_mul]
      have s := (steps_entries h a c).1
      rw [bent_apply]
      rcases first_cases a c with ⟨f,_⟩|⟨f,i⟩ <;> rcases first_cases a.symm c.symm with ⟨g,_⟩|⟨g,j⟩ <;>
        rw [f,g]
      · linarith
      · linarith
      · linarith
      · exact (z (contact_square h k i j)).elim
    have x : ¬ (parallel G).Adj a b := fun z => by rw [once_parallel h z] at w; exact one_ne_zero w
    have y : ¬ (parallel G).Adj a b.symm := fun z => by
      rw [← once_flip,once_parallel h z] at w; exact one_ne_zero w
    rw [flip_right,twice]
    exact add_le_add (one b x) (one b.symm y)
  linarith

lemma strip_one (h : G.IsSRGWith 99 14 1 2) (d a : G.Dart) :
    ∑ b, P d a * P d b * firstContact a b = P d a := by
  by_cases p : (parallel G).Adj d a
  · have t := first_neighbor h (a := a) (d := d) p.symm
    have u : P d a = 1 := by rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_left p]
    rw [u]
    simp only [one_mul]
    rw [← t]
    exact _root_.SimpleGraph.adjMatrix_mulVec_apply (parallel G) d (firstContact a)
  have u : P d a = 0 := by rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right p]
  simp only [u,zero_mul,sum_const_zero]

lemma strip_row (h : G.IsSRGWith 99 14 1 2) (w : G.Dart → ℚ) (d : G.Dart) :
    ∑ a, ∑ b, P d a * P d b * firstContact a b * (w a + w b + 11/6 * w d)^2 =
      2 * ∑ a, P d a * w a^2 + 121/36 * w d^2 * ∑ a, P d a + 22/3 * w d * ∑ a, P d a * w a +
        2 * ∑ a, ∑ b, P d a * P d b * firstContact a b * (w a * w b) := by
  have l (g : G.Dart → ℚ) : ∑ a, ∑ b, P d a * P d b * firstContact a b * g a = ∑ a, P d a * g a :=
    sum_congr rfl fun a _ => by rw [← sum_mul,strip_one h]
  have r (g : G.Dart → ℚ) : ∑ a, ∑ b, P d a * P d b * firstContact a b * g b = ∑ a, P d a * g a := by
    rw [sum_comm,← l g]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [first_comm b a]
    ring
  have e : ∑ a, ∑ b, P d a * P d b * firstContact a b * (w a + w b + 11/6 * w d)^2 =
      ∑ a, ∑ b, P d a * P d b * firstContact a b * w a^2 +
      ∑ a, ∑ b, P d a * P d b * firstContact a b * w b^2 +
      121/36 * w d^2 * (∑ a, ∑ b, P d a * P d b * firstContact a b * 1) +
      11/3 * w d * (∑ a, ∑ b, P d a * P d b * firstContact a b * w a) +
      11/3 * w d * (∑ a, ∑ b, P d a * P d b * firstContact a b * w b) +
      2 * ∑ a, ∑ b, P d a * P d b * firstContact a b * (w a * w b) := by
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [e,l fun a => w a^2,r fun a => w a^2,l fun _ => 1,l w,r w]
  simp only [mul_one]
  ring

lemma strip_form (h : G.IsSRGWith 99 14 1 2) (w : G.Dart → ℚ) (e : P *ᵥ w = (-11 : ℚ) • w) :
    49/6 * ∑ a, w a^2 ≤ ∑ a, ∑ b, w a * (twoSteps G a b * firstContact a b) * w b := by
  have n : 0 ≤ ∑ d, ∑ a, ∑ b, P d a * P d b * firstContact a b * (w a + w b + 11/6 * w d)^2 := by
    refine sum_nonneg fun d _ => sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg
      (mul_nonneg (mul_nonneg (parallel_nonneg _ _) (parallel_nonneg _ _)) ?_) (sq_nonneg _)
    rcases first_cases a b with ⟨p,_⟩|⟨p,_⟩ <;> linarith
  have one (d : G.Dart) : ∑ a, P d a = 12 := by
    have t : (P *ᵥ fun _ => (1 : ℚ)) d = 12 := by
      rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,sum_const,
        _root_.SimpleGraph.card_neighborFinset_eq_degree,parallel_degree h]
      norm_num
    simpa [mulVec,dotProduct] using t
  have sy (a b : G.Dart) : P a b = P b a := ((parallel G).isSymm_adjMatrix (α := ℚ)).apply b a
  have two (d : G.Dart) : ∑ a, P d a * w a = -11 * w d := congrFun e d
  have sq : ∑ d, ∑ a, P d a * w a^2 = 12 * ∑ a, w a^2 := by
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_mul]
    simp only [sy _ a,one]
  have cr : ∑ d, ∑ a, ∑ b, P d a * P d b * firstContact a b * (w a * w b) =
      ∑ a, ∑ b, w a * (twoSteps G a b * firstContact a b) * w b := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have t : ∑ d, P d a * P d b = twoSteps G a b + if a = b then 12 else 0 := by
      rw [twoSteps,Matrix.sub_apply,Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply]
      simp only [sy _ a,smul_eq_mul]
      split_ifs <;> ring
    rw [← sum_mul,← sum_mul,t]
    by_cases i : a = b
    · subst i
      have z : firstContact a a = 0 := by simp [firstContact]
      rw [z]; ring
    rw [ite_eq_right i]
    ring
  simp only [strip_row h,one,two,sum_add_distrib,← mul_sum,sq,cr] at n
  have x : ∑ d, 121/36 * w d^2 * 12 = 121/3 * ∑ a, w a^2 := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have y : ∑ d, 22/3 * w d * (-11 * w d) = -242/3 * ∑ a, w a^2 := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [x,y] at n
  linarith

theorem bent_form (h : G.IsSRGWith 99 14 1 2) (w : G.Dart → ℚ) (e : P *ᵥ w = (-11 : ℚ) • w)
    (s : ∀ a, w a.symm = w a) : 49/3 * ∑ a, w a^2 ≤ ∑ a, ∑ b, w a * N a b * w b := by
  have t := strip_form h w e
  have r : ∑ a : G.Dart, ∑ b : G.Dart, w a * (twoSteps G a b * firstContact a.symm b.symm) * w b =
      ∑ a, ∑ b, w a * (twoSteps G a b * firstContact a b) * w b := by
    rw [← reverse_sum fun a : G.Dart => ∑ b : G.Dart,
      w a * (twoSteps G a b * firstContact a.symm b.symm) * w b]
    refine sum_congr rfl fun a _ => ?_
    rw [← reverse_sum fun b : G.Dart =>
      w a.symm * (twoSteps G a.symm b * firstContact a.symm.symm b.symm) * w b]
    exact sum_congr rfl fun b _ => by
      simp only [_root_.SimpleGraph.Dart.symm_symm,two_reverse,s]
  have u : ∑ a, ∑ b, w a * N a b * w b =
      ∑ a : G.Dart, ∑ b : G.Dart, w a * (twoSteps G a b * firstContact a b) * w b +
      ∑ a : G.Dart, ∑ b : G.Dart, w a * (twoSteps G a b * firstContact a.symm b.symm) * w b := by
    simp only [← sum_add_distrib,bent_apply]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [u,r]
  linarith

end Conway99.Correspondence
