module

public import Conway99.ThirdContact

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

local notation "A" => G.adjMatrix ℚ

lemma third_capacity (h : G.IsSRGWith 99 14 1 2) (n : twoSteps G a b ≠ 0) :
    twice a b + tipLoad h a b ≤
      4 + 2 * once a b + allStarts h a b - 3*firstContact a b - 3*firstContact a.symm b.symm := by
  have v := once_nonneg a b
  have u := add_nonneg (once_nonneg (turn h a) b) (once_nonneg (turn h (turn h a)) b)
  have f (i j : V) : A i j ≤ 1 := by
    rw [_root_.SimpleGraph.adjMatrix_apply]
    split <;> norm_num
  have z : tipLoad h a b ≤ 2 := (add_le_add (f _ _) (f _ _)).trans (by norm_num)
  change _ ≤ 4 + 2 * once a b + allStarts h a b - 3 * A a.fst b.fst - 3 * A a.snd b.snd
  rw [allStarts,_root_.SimpleGraph.adjMatrix_apply,_root_.SimpleGraph.adjMatrix_apply]
  by_cases i : G.Adj a.fst b.fst
  · have s := start_load h n (.inl i)
    have t : twice a b ≤ 1 := by rw [twice,near_reverse h i,add_zero]; exact near_bound h i
    rw [ite_eq_left i]
    by_cases j : G.Adj a.snd b.snd
    · rw [ite_eq_left j]
      linarith only [s,t,once_parallel h (contact_square h n i j)]
    rw [ite_eq_right j]
    linarith only [s,t,v]
  rw [ite_eq_right i]
  by_cases j : G.Adj a.snd b.snd
  · have s := start_load h n (.inr j)
    have t : twice a b ≤ 1 := by
      rw [← twice_reverse,twice,near_reverse h (show G.Adj a.symm.fst b.symm.fst from j),add_zero]
      exact near_bound h j
    rw [ite_eq_left j]
    linarith only [s,t,v]
  rw [ite_eq_right j]
  by_cases k : G.Adj (tip h a) b.fst ∨ G.Adj (tip h a) b.snd
  · linarith only [tip_capacity h k,z,v,u]
  push Not at k
  have e : tipLoad h a b = 0 := by simp [tipLoad,k.1,k.2]
  have l : twice a b ≤ 4 :=
    (add_le_add (steps_entries h a b).2 (steps_entries h a b.symm).2).trans (by norm_num)
  linarith only [e,l,v,u]

lemma third_energy_row (h : G.IsSRGWith 99 14 1 2) (a : G.Dart) :
    (∑ b, twice a b * twice a b) + (∑ b, twice a b * tipLoad h a b) ≤
      912 + 2 * (∑ b, twice a b * once a b) + (∑ b, twice a b * allStarts h a b) := by
  have v (b : G.Dart) :
      twoSteps G a b * twice a b + twoSteps G a b * tipLoad h a b ≤
        4 * twoSteps G a b + 2 * (twoSteps G a b * once a b) + twoSteps G a b * allStarts h a b -
          3 * (twoSteps G a b * firstContact a b) - 3 * (twoSteps G a b * firstContact a.symm b.symm) := by
    by_cases n : twoSteps G a b = 0
    · simp [n]
    linarith only [mul_le_mul_of_nonneg_left (third_capacity h n) (steps_entries h a b).1]
  have t := sum_le_sum (s := univ) (fun b _ => v b)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,steps_sum h,two_first h,two_second h] at t
  have f (b : G.Dart) : tipLoad h a b.symm = tipLoad h a b := add_comm _ _
  rw [twice_dots _ _ (twice_flip a),twice_dots _ _ f,twice_dots _ _ (once_flip a),
    twice_dots _ _ (all_starts_flip h a)]
  linarith only [t]

omit [DecidableEq V] in
lemma pair_transpose (f g : G.Dart → G.Dart → ℚ) :
    dartPair f g = dartPair (fun a b => f b a) (fun a b => g b a) := by
  exact sum_comm

omit [DecidableEq V] in
lemma dart_pair_comm (f g : G.Dart → G.Dart → ℚ) : dartPair f g = dartPair g f := by
  unfold dartPair
  simp only [mul_comm (f _ _)]

lemma bend_mass_right (h : G.IsSRGWith 99 14 1 2) :
    dartPair twice (fun a => otherTurns h (once a)) = bendMass h := by
  unfold dartPair bendMass
  simp_rw [corner_rotate h]
  rfl

omit [Fintype V] in
lemma transpose_once : (fun a b : G.Dart => once b a) = once :=
  funext fun a => funext (once_comm · a)

lemma transpose_twice : (fun a b : G.Dart => twice b a) = twice :=
  funext fun a => funext (twice_comm · a)

lemma start_twice (h : G.IsSRGWith 99 14 1 2) :
    dartPair twice (allStarts h) = returnMass G + bendMass h := by
  have s : (fun a b => allStarts h b a) =
      fun a b => once a b + otherTurns h (once a) b := by
    funext a b
    rw [allStarts,otherTurns,once_comm b a,once_comm _ a,once_comm _ a,add_assoc]
  rw [pair_transpose,transpose_twice,s,← bend_mass_right,returnMass,dart_pair_comm once]
  simp only [dartPair,mul_add,sum_add_distrib]

theorem third_energy (h : G.IsSRGWith 99 14 1 2) :
    dartPair (twice (G := G)) twice ≤ 864*1386 + 5*returnMass G + bendMass h := by
  have t := sum_le_sum (s := univ) (fun a _ => third_energy_row h a)
  simp only [sum_add_distrib,sum_const,card_univ,dart_count h,nsmul_eq_mul,Nat.cast_ofNat,
    ← mul_sum] at t
  change dartPair (twice (G := G)) twice + dartPair twice (tipLoad h) ≤
    1386*912 + 2 * dartPair twice once + dartPair twice (allStarts h) at t
  rw [third_mass h,start_twice h,dart_pair_comm twice once] at t
  unfold returnMass at *
  linarith

end Conway99.Correspondence
