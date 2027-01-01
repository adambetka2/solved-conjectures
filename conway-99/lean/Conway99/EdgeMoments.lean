module

public import Conway99.EdgeWords
public import Conway99.TurnedRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

def flipSum (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix G.Dart G.Dart ℚ :=
  Matrix.of fun a b => (if b = a then 1 else 0) + if b = a.symm then 1 else 0

noncomputable def turnSum (h : G.IsSRGWith 99 14 1 2) : Matrix G.Dart G.Dart ℚ :=
  Matrix.of fun a b => (if b = turn h a then 1 else 0) + if b = turn h (turn h a) then 1 else 0

local notation "P" => _root_.SimpleGraph.adjMatrix ℚ (parallel G)
local notation "E" => flipSum G

lemma flip_right (X : Matrix G.Dart G.Dart ℚ) (a b : G.Dart) :
    (X * E) a b = X a b + X a b.symm := by
  have s (d : G.Dart) : (b = d.symm) = (d = b.symm) := by
    rw [eq_iff_iff]
    exact ⟨fun e => by rw [e,_root_.SimpleGraph.Dart.symm_symm],
      fun e => by rw [e,_root_.SimpleGraph.Dart.symm_symm]⟩
  simp [Matrix.mul_apply,flipSum,mul_add,sum_add_distrib,s]

lemma flip_left (X : Matrix G.Dart G.Dart ℚ) (a b : G.Dart) :
    (E * X) a b = X a b + X a.symm b := by
  simp [Matrix.mul_apply,flipSum,add_mul,sum_add_distrib]

lemma turn_left (h : G.IsSRGWith 99 14 1 2) (X : Matrix G.Dart G.Dart ℚ) (a b : G.Dart) :
    (turnSum h * X) a b = X (turn h a) b + X (turn h (turn h a)) b := by
  simp [Matrix.mul_apply,turnSum,add_mul,sum_add_distrib]

lemma turn_right (h : G.IsSRGWith 99 14 1 2) {I : Type*} (X : Matrix I G.Dart ℚ) (a : I)
    (b : G.Dart) : (X * turnSum h) a b = X a (turn h b) + X a (turn h (turn h b)) := by
  have s (d : G.Dart) : (b = turn h d) = (d = turn h (turn h b)) := by
    rw [eq_iff_iff]
    exact ⟨fun e => by rw [e,turn_thrice],fun e => by rw [e,turn_thrice]⟩
  have t (d : G.Dart) : (b = turn h (turn h d)) = (d = turn h b) := by
    rw [eq_iff_iff]
    exact ⟨fun e => by rw [e,turn_thrice],fun e => by rw [e,turn_thrice]⟩
  simp only [Matrix.mul_apply,turnSum,of_apply,mul_add,sum_add_distrib,t]
  simp only [s,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  exact add_comm (X a (turn h (turn h b))) (X a (turn h b))

lemma turn_symm (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    turn h a.symm = (turn h (turn h a)).symm := by
  rw [← bend_twice,_root_.SimpleGraph.Dart.symm_symm,← bend_turn,
    _root_.SimpleGraph.Dart.symm_symm]

omit [Fintype V] in
lemma flip_transpose : Eᵀ = E := by
  ext a b
  rw [transpose_apply,flipSum,of_apply,of_apply]
  congr 1
  · simp only [eq_comm]
  · congr 1
    rw [eq_iff_iff]
    exact ⟨fun e => by rw [e,_root_.SimpleGraph.Dart.symm_symm],
      fun e => by rw [e,_root_.SimpleGraph.Dart.symm_symm]⟩

lemma flip_twice : E * E = (2 : ℚ) • E := by
  ext a b
  rw [flip_right,Matrix.smul_apply]
  have t := congrFun (congrFun (flip_transpose (G := G)) b) a
  simp only [flipSum,of_apply,smul_eq_mul]
  have s : (b.symm = a) = (b = a.symm) := by
    rw [eq_iff_iff]
    exact ⟨fun e => by rw [← e,_root_.SimpleGraph.Dart.symm_symm],
      fun e => by rw [e,_root_.SimpleGraph.Dart.symm_symm]⟩
  have u : (b.symm = a.symm) = (b = a) := by
    rw [eq_iff_iff]
    exact ⟨fun e => _root_.SimpleGraph.Dart.symm_involutive.injective e,fun e => by rw [e]⟩
  simp only [s,u]
  ring

lemma parallel_flip : P * E = E * P := by
  ext a b
  rw [flip_right,flip_left,← parallel_reverse a.symm b,_root_.SimpleGraph.Dart.symm_symm]

lemma turn_flip (h : G.IsSRGWith 99 14 1 2) : turnSum h * E = E * turnSum h := by
  ext a b
  rw [turn_left,turn_right]
  have s (d : G.Dart) : flipSum G d b = flipSum G b d :=
    congrFun (congrFun (flip_transpose (G := G)) b) d
  simp only [flipSum,of_apply] at s ⊢
  have u : (turn h b = a) = (b = turn h (turn h a)) := by
    rw [eq_iff_iff]
    exact ⟨fun e => by rw [← e,turn_thrice],fun e => by rw [e,turn_thrice]⟩
  have v : (turn h (turn h b) = a) = (b = turn h a) := by
    rw [eq_iff_iff]
    exact ⟨fun e => by rw [← e,turn_thrice],fun e => by rw [e,turn_thrice]⟩
  have x : (turn h b = a.symm) = (b = (turn h a).symm) := by
    rw [eq_iff_iff]
    refine ⟨fun e => ?_,fun e => ?_⟩
    · have r := congrArg (fun d => turn h (turn h d)) e
      rw [turn_thrice,turn_symm,turn_symm,turn_thrice] at r
      exact r
    · rw [e,turn_symm,turn_thrice]
  have y : (turn h (turn h b) = a.symm) = (b = (turn h (turn h a)).symm) := by
    rw [eq_iff_iff]
    refine ⟨fun e => ?_,fun e => ?_⟩
    · have r := congrArg (turn h) e
      rwa [turn_thrice,turn_symm] at r
    · rw [e,← turn_symm,turn_thrice]
  simp only [u,v,x,y]
  ring

lemma turn_square (h : G.IsSRGWith 99 14 1 2) :
    turnSum h * turnSum h = (2 : ℚ) • 1 + turnSum h := by
  ext a b
  rw [turn_left,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply]
  simp only [turnSum,of_apply,turn_thrice,smul_eq_mul,eq_comm (a := a)]
  ring

lemma turn_transpose (h : G.IsSRGWith 99 14 1 2) : (turnSum h)ᵀ = turnSum h := by
  ext a b
  rw [transpose_apply,turnSum,of_apply,of_apply]
  have s : (a = turn h b) = (b = turn h (turn h a)) := by
    rw [eq_iff_iff]
    exact ⟨fun e => by rw [e,turn_thrice],fun e => by rw [e,turn_thrice]⟩
  have t : (a = turn h (turn h b)) = (b = turn h a) := by
    rw [eq_iff_iff]
    exact ⟨fun e => by rw [e,turn_thrice],fun e => by rw [e,turn_thrice]⟩
  simp only [s,t]
  ring

lemma once_matrix (a b : G.Dart) : once a b = (P * E) a b := (flip_right _ _ _).symm

lemma twice_matrix (a b : G.Dart) : twice a b = (twoSteps G * E) a b := (flip_right _ _ _).symm

lemma pair_fold (X Y : Matrix G.Dart G.Dart ℚ) (p : Yᵀ * E = E * Yᵀ) :
    dartPair (X * E) (Y * E) = 2 * foldTrace E (X * Yᵀ) := by
  have e : dartPair (X * E) (Y * E) = ((X * E) * (Y * E)ᵀ).trace := by
    simp only [dartPair,Matrix.trace,diag_apply,Matrix.mul_apply (M := X * E),transpose_apply]
  rw [e,transpose_mul,flip_transpose,← Matrix.mul_assoc,Matrix.mul_assoc X,flip_twice,
    Matrix.mul_smul,Matrix.smul_mul,trace_smul,foldTrace,Matrix.mul_assoc X,Matrix.mul_assoc X,
    p,smul_eq_mul]

lemma once_start (h : G.IsSRGWith 99 14 1 2) (p : a.fst = b.fst ∨ a.snd = b.fst) :
    once a b = 0 := by
  by_contra v
  have r := (star_once h v).2.1
  rcases p with p|p
  · rw [← p,(star_ends a).1] at r
    exact zero_ne_one r
  rw [← p,(star_ends a).2] at r
  exact zero_ne_one r

omit [Fintype V] in
lemma parallel_transpose : Pᵀ = P := ((parallel G).isSymm_adjMatrix (α := ℚ)).eq

lemma steps_transpose : (twoSteps G)ᵀ = twoSteps G := by
  ext a b
  exact two_comm b a

lemma steps_flip : twoSteps G * E = E * twoSteps G := by
  rw [twoSteps,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,parallel_flip,← Matrix.mul_assoc,
    parallel_flip,Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

lemma fold_one (h : G.IsSRGWith 99 14 1 2) : foldTrace E 1 = 1386 := by
  rw [foldTrace,Matrix.one_mul]
  have t (a : G.Dart) : E a a = 1 := by simp [flipSum,a.symm_ne.symm]
  simp only [Matrix.trace,diag_apply,t,sum_const,card_univ,dart_count h,nsmul_eq_mul]
  norm_num

lemma fold_parallel (h : G.IsSRGWith 99 14 1 2) : foldTrace E P = 0 :=
  sum_eq_zero fun a _ => by
    rw [diag_apply,← once_matrix]
    exact once_start h (.inl rfl)

lemma fold_turned (h : G.IsSRGWith 99 14 1 2) : foldTrace E (P * turnSum h) = 0 := by
  rw [foldTrace,Matrix.mul_assoc,turn_flip,← Matrix.mul_assoc]
  refine sum_eq_zero fun a _ => ?_
  rw [diag_apply,turn_right,← once_matrix,← once_matrix,once_start h (.inr rfl),
    ← bend_twice,once_flip,once_start h (a := a) (b := bend h a) (.inl rfl),add_zero]

lemma fold_square (h : G.IsSRGWith 99 14 1 2) : foldTrace E (P * P) = 16632 := by
  have t := once_self h
  have e : dartPair (once (G := G)) once = dartPair (P * E) (P * E) := by
    simp only [dartPair,once_matrix]
  rw [e,pair_fold _ _ (by rw [parallel_transpose,parallel_flip]),parallel_transpose] at t
  linarith

lemma turns_matrix (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    otherTurns h (once a) b = (P * turnSum h * E) a b := by
  rw [Matrix.mul_assoc,turn_flip,← Matrix.mul_assoc,turn_right,otherTurns,once_matrix,once_matrix]

lemma turned_commute (h : G.IsSRGWith 99 14 1 2) :
    (P * turnSum h)ᵀ * E = E * (P * turnSum h)ᵀ := by
  rw [transpose_mul,parallel_transpose,turn_transpose,Matrix.mul_assoc,parallel_flip,
    ← Matrix.mul_assoc,turn_flip,Matrix.mul_assoc]

lemma fold_square_turned (h : G.IsSRGWith 99 14 1 2) :
    foldTrace E (P * (P * turnSum h)) = 0 := by
  have t := once_off h
  have e : turnPair h once once = dartPair (P * E) (P * turnSum h * E) := by
    simp only [turnPair,dartPair,once_matrix,turns_matrix]
  rw [e,pair_fold _ _ (turned_commute h),transpose_mul,parallel_transpose,turn_transpose,
    ← Matrix.mul_assoc,fold_cycle parallel_flip] at t
  linarith

lemma fold_cube (h : G.IsSRGWith 99 14 1 2) :
    foldTrace E (P * (P * P)) = returnMass G / 2 := by
  have e : returnMass G = dartPair (P * E) (twoSteps G * E) := by
    simp only [returnMass,dartPair,once_matrix,twice_matrix]
  rw [pair_fold _ _ (by rw [steps_transpose,steps_flip]),steps_transpose,twoSteps,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_one,fold_sub,fold_smul,fold_parallel h] at e
  linarith

lemma fold_cube_turned (h : G.IsSRGWith 99 14 1 2) :
    foldTrace E (P * (P * (P * turnSum h))) = bendMass h / 2 := by
  have t := bend_mass_right h
  have e : dartPair twice (fun a => otherTurns h (once a)) =
      dartPair (twoSteps G * E) (P * turnSum h * E) := by
    simp only [dartPair,twice_matrix,turns_matrix]
  rw [e,pair_fold _ _ (turned_commute h),transpose_mul,parallel_transpose,turn_transpose,
    ← Matrix.mul_assoc,fold_cycle parallel_flip,twoSteps,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,fold_sub,fold_smul,fold_turned h,
    Matrix.mul_assoc] at t
  linarith

lemma starts_matrix (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    otherTurns h (allStarts h a) b = ((1 + turnSum h) * (P * turnSum h) * E) a b := by
  have t (d : G.Dart) : allStarts h a d = ((1 + turnSum h) * (P * E)) a d := by
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.add_apply,turn_left,allStarts,once_matrix,once_matrix,
      once_matrix,add_assoc]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,turn_flip,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (1 + turnSum h),turn_right,otherTurns,t,t]

lemma fold_turned_square (h : G.IsSRGWith 99 14 1 2) :
    foldTrace E (P * (turnSum h * (P * turnSum h))) = returnMass G := by
  have t := once_all_turn h
  have e : turnPair h once (allStarts h) =
      dartPair (P * E) ((1 + turnSum h) * (P * turnSum h) * E : Matrix G.Dart G.Dart ℚ) := by
    simp only [turnPair,dartPair,once_matrix,starts_matrix]
  have c : ((1 + turnSum h) * (P * turnSum h))ᵀ * E = E * ((1 + turnSum h) * (P * turnSum h))ᵀ := by
    have u : (1 + turnSum h) * E = E * (1 + turnSum h) := by
      rw [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,turn_flip]
    rw [transpose_mul,transpose_add,transpose_one,turn_transpose,Matrix.mul_assoc,u,
      ← Matrix.mul_assoc,turned_commute h,Matrix.mul_assoc]
  have z := fold_square_turned h
  have y : foldTrace E (P * (turnSum h * P)) = 0 := by
    rw [← Matrix.mul_assoc,fold_cycle parallel_flip]
    exact z
  rw [e,pair_fold _ _ c,transpose_mul,transpose_add,transpose_one,turn_transpose,transpose_mul,
    parallel_transpose,turn_transpose,Matrix.mul_add,Matrix.mul_one,Matrix.mul_add,fold_add,y,
    Matrix.mul_assoc] at t
  linarith

lemma fold_fourth (h : G.IsSRGWith 99 14 1 2) :
    foldTrace E (P * (P * (P * P))) ≤ 798336 + 5 * returnMass G / 2 + bendMass h / 2 := by
  have t := third_energy h
  have e : dartPair (twice (G := G)) twice = dartPair (twoSteps G * E) (twoSteps G * E) := by
    simp only [dartPair,twice_matrix]
  have s : twoSteps G * twoSteps G = P * (P * (P * P)) - (24 : ℚ) • (P * P) + (144 : ℚ) • 1 := by
    simp only [twoSteps,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_assoc]
    module
  rw [e,pair_fold _ _ (by rw [steps_transpose,steps_flip]),steps_transpose,s,fold_add,fold_sub,
    fold_smul,fold_smul,fold_square h,fold_one h] at t
  linarith

lemma fold_nonneg {X : Matrix G.Dart G.Dart ℚ} (p : ∀ a b, 0 ≤ X a b) : 0 ≤ foldTrace E X :=
  sum_nonneg fun a _ => by
    rw [diag_apply,flip_right]
    exact add_nonneg (p _ _) (p _ _)

omit [DecidableEq V] in
lemma product_nonneg {X Y : Matrix G.Dart G.Dart ℚ} (p : ∀ a b, 0 ≤ X a b)
    (q : ∀ a b, 0 ≤ Y a b) (a b : G.Dart) : 0 ≤ (X * Y) a b :=
  sum_nonneg fun _ _ => mul_nonneg (p _ _) (q _ _)

omit [Fintype V] in
lemma parallel_nonneg (a b : G.Dart) : 0 ≤ P a b := by
  rw [_root_.SimpleGraph.adjMatrix_apply]
  split <;> norm_num

lemma turn_nonneg (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) : 0 ≤ turnSum h a b := by
  rw [turnSum,of_apply]
  split_ifs <;> norm_num

lemma fourth_turned_nonneg (h : G.IsSRGWith 99 14 1 2) :
    0 ≤ foldTrace E (P * (P * (P * (P * turnSum h)))) :=
  fold_nonneg (product_nonneg parallel_nonneg (product_nonneg parallel_nonneg
    (product_nonneg parallel_nonneg (product_nonneg parallel_nonneg (turn_nonneg h)))))

lemma split_turned_nonneg (h : G.IsSRGWith 99 14 1 2) :
    0 ≤ foldTrace E (P * (P * (turnSum h * (P * turnSum h)))) :=
  fold_nonneg (product_nonneg parallel_nonneg (product_nonneg parallel_nonneg
    (product_nonneg (turn_nonneg h) (product_nonneg parallel_nonneg (turn_nonneg h)))))

lemma three_steps (h : G.IsSRGWith 99 14 1 2) (a b : G.Dart) :
    11 * P a b ≤ (twoSteps G * P) a b := by
  by_cases p : (parallel G).Adj a b
  · rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_left p,mul_one,
      _root_.SimpleGraph.mul_adjMatrix_apply]
    have m : a ∈ (parallel G).neighborFinset b := by simpa using p.symm
    have t (d : G.Dart) (n : d ∈ ((parallel G).neighborFinset b).erase a) :
        (1 : ℚ) ≤ twoSteps G a d := by
      obtain ⟨u,v⟩ := mem_erase.mp n
      rw [two_off u.symm]
      have w : P d b = 1 := by
        rw [_root_.SimpleGraph.adjMatrix_apply,
          ite_eq_left ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp v).symm]
      have x : P b d = 1 := by
        rw [_root_.SimpleGraph.adjMatrix_apply,
          ite_eq_left ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp v)]
      rw [← x]
      exact single_le_sum (f := fun e => P e d) (fun e _ => parallel_nonneg e d)
        ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr p)
    have s := sum_le_sum t
    rw [sum_const,card_erase_of_mem m,_root_.SimpleGraph.card_neighborFinset_eq_degree,
      parallel_degree h] at s
    have k := sum_erase_add _ (twoSteps G a) m
    have z := (steps_entries h a a).1
    norm_num at s
    linarith
  rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right p,mul_zero]
  exact product_nonneg (fun a b => (steps_entries h a b).1) parallel_nonneg a b

lemma fold_fifth (h : G.IsSRGWith 99 14 1 2) :
    35 * returnMass G / 2 ≤ foldTrace E (P * (P * (P * (P * P)))) := by
  have n : 0 ≤ foldTrace E ((twoSteps G * P - (11 : ℚ) • P) * twoSteps G) := by
    refine fold_nonneg (product_nonneg ?_ fun a b => (steps_entries h a b).1)
    intro a b
    rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    exact sub_nonneg.mpr (three_steps h a b)
  have s : (twoSteps G * P - (11 : ℚ) • P) * twoSteps G =
      P * (P * (P * (P * P))) - (35 : ℚ) • (P * (P * P)) + (276 : ℚ) • P := by
    simp only [twoSteps,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_assoc]
    module
  rw [s,fold_add,fold_sub,fold_smul,fold_smul,fold_cube h,fold_parallel h] at n
  linarith

end Conway99.Correspondence
