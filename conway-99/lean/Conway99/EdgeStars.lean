module

public import Conway99.EdgeMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

def endSum (G : _root_.SimpleGraph V) : Matrix V G.Dart ℚ :=
  Matrix.of fun i b => (if i = b.fst then 1 else 0) + if i = b.snd then 1 else 0

local notation "P" => _root_.SimpleGraph.adjMatrix ℚ (parallel G)
local notation "E" => flipSum G
local notation "A" => G.adjMatrix ℚ
local notation "M" => endSum G
local notation "J" => onesMatrix V

lemma ends_flip : M * E = (2 : ℚ) • M := by
  ext i b
  have t (d : G.Dart) : flipSum G d b = (if d = b then 1 else 0) + if d = b.symm then 1 else 0 :=
    (congrFun (congrFun (flip_transpose (G := G)) d) b).symm
  simp only [Matrix.mul_apply,t,mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',
    mem_univ,ite_true,Matrix.smul_apply,smul_eq_mul,endSum,of_apply]
  change _ + ((if i = b.snd then 1 else 0) + if i = b.fst then 1 else 0) = _
  split_ifs <;> norm_num

lemma flip_ends : E * Mᵀ = (2 : ℚ) • Mᵀ := by
  have t := congrArg transpose (ends_flip (G := G))
  rwa [transpose_mul,transpose_smul,flip_transpose] at t

lemma ends_turn (h : G.IsSRGWith 99 14 1 2) (i : V) (b : G.Dart) :
    (M * turnSum h) i b = M i b + 2 * if i = tip h b then 1 else 0 := by
  rw [turn_right,endSum,of_apply,of_apply,of_apply,turn_twice]
  change ((if i = b.snd then 1 else 0) + if i = tip h b then 1 else 0) +
    ((if i = tip h b then 1 else 0) + if i = b.fst then 1 else 0) = _
  ring

lemma exterior_unit (h : G.IsSRGWith 99 14 1 2) (b : G.Dart) (i : V) :
    ∑ x ∈ exterior G b.fst b.snd (tip h b), (if i = x then (1 : ℚ) else 0) =
      A i b.fst - (if i = b.snd then 1 else 0) - if i = tip h b then 1 else 0 := by
  have m : b.snd ∈ G.neighborFinset b.fst := by simp
  have n : tip h b ∈ (G.neighborFinset b.fst).erase b.snd :=
    mem_erase.mpr ⟨(tip_right h b).ne.symm, by simpa using tip_left h b⟩
  have t : (∑ x ∈ G.neighborFinset b.fst, (if i = x then (1 : ℚ) else 0)) = A i b.fst := by
    simp [_root_.SimpleGraph.adjMatrix_apply,_root_.SimpleGraph.adj_comm]
  unfold exterior
  linarith only [sum_erase_add _ (fun x => if i = x then (1 : ℚ) else 0) m,
    sum_erase_add _ (fun x => if i = x then (1 : ℚ) else 0) n,t]

lemma ends_parallel (h : G.IsSRGWith 99 14 1 2) : M * P = A * M - M * turnSum h := by
  ext i b
  rw [_root_.SimpleGraph.mul_adjMatrix_apply,Matrix.sub_apply,ends_turn]
  have u : (A * M) i b = A i b.fst + A i b.snd := by
    simp [Matrix.mul_apply,endSum,mul_add,sum_add_distrib]
  have v := exterior_unit h b.symm i
  rw [tip_flip] at v
  change (∑ x ∈ exterior G b.snd b.fst (tip h b), (if i = x then (1 : ℚ) else 0)) =
    A i b.snd - (if i = b.fst then 1 else 0) - _ at v
  simp only [endSum,of_apply,sum_add_distrib]
  rw [parallel_sum h (tip_left h b) (tip_right h b) (fun x => if i = x then (1 : ℚ) else 0),
    parallel_sum_snd h (tip_left h b) (tip_right h b) (fun x => if i = x then (1 : ℚ) else 0),
    exterior_unit h,v]
  change _ = (A * M) i b - _
  rw [u]
  ring

lemma parallel_ends (h : G.IsSRGWith 99 14 1 2) : P * Mᵀ = Mᵀ * A - turnSum h * Mᵀ := by
  have t := congrArg transpose (ends_parallel h)
  rwa [transpose_mul,transpose_sub,transpose_mul,transpose_mul,parallel_transpose,turn_transpose,
    TriangleForest.adjMatrix_transpose] at t

lemma dart_adj (i j : V) :
    (∑ b : G.Dart, (if i = b.fst then (1 : ℚ) else 0) * if j = b.snd then 1 else 0) = A i j := by
  rw [dart_totals G (fun x y => (if i = x then (1 : ℚ) else 0) * if j = y then 1 else 0)]
  have t (x : V) : (∑ y ∈ G.neighborFinset x,
      (if i = x then (1 : ℚ) else 0) * if j = y then 1 else 0) = if i = x then A x j else 0 := by
    by_cases p : i = x <;> simp [p,_root_.SimpleGraph.adjMatrix_apply]
  simp only [t,sum_ite_eq,mem_univ,ite_true]

lemma dart_start (h : G.IsSRGWith 99 14 1 2) (i j : V) :
    (∑ b : G.Dart, (if i = b.fst then (1 : ℚ) else 0) * if j = b.fst then 1 else 0) =
      14 * (1 : Matrix V V ℚ) i j := by
  rw [dart_totals G (fun x _ => (if i = x then (1 : ℚ) else 0) * if j = x then 1 else 0)]
  have r (x : V) : G.degree x = 14 := h.regular x
  simp only [sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,r,nsmul_eq_mul]
  simp [Matrix.one_apply]

lemma ends_gram (h : G.IsSRGWith 99 14 1 2) : M * Mᵀ = (28 : ℚ) • 1 + (2 : ℚ) • A := by
  ext i j
  have s := reverse_sum (fun b : G.Dart =>
    (if i = b.fst then (1 : ℚ) else 0) * if j = b.fst then 1 else 0)
  have t := reverse_sum (fun b : G.Dart =>
    (if i = b.fst then (1 : ℚ) else 0) * if j = b.snd then 1 else 0)
  change (∑ b : G.Dart, (if i = b.snd then (1 : ℚ) else 0) * if j = b.snd then 1 else 0) = _ at s
  change (∑ b : G.Dart, (if i = b.snd then (1 : ℚ) else 0) * if j = b.fst then 1 else 0) = _ at t
  rw [dart_start h] at s
  rw [dart_adj] at t
  simp only [Matrix.mul_apply,transpose_apply,endSum,of_apply,add_mul,mul_add,sum_add_distrib,s,t,
    dart_start h,dart_adj,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

lemma tip_start (h : G.IsSRGWith 99 14 1 2) (i j : V) :
    (∑ b : G.Dart, (if i = tip h b then (1 : ℚ) else 0) * if j = b.fst then 1 else 0) = A i j := by
  have t := Equiv.sum_comp (rotation h) (fun b : G.Dart =>
    (if i = tip h b then (1 : ℚ) else 0) * if j = b.fst then 1 else 0)
  rw [← t]
  change (∑ b : G.Dart, (if i = tip h (turn h b) then (1 : ℚ) else 0) *
    if j = b.snd then 1 else 0) = _
  simp only [tip_turn]
  exact dart_adj i j

lemma turned_gram (h : G.IsSRGWith 99 14 1 2) :
    M * turnSum h * Mᵀ = (28 : ℚ) • 1 + (6 : ℚ) • A := by
  have e : M * turnSum h * Mᵀ = M * Mᵀ + (4 : ℚ) • A := by
    ext i j
    have s := reverse_sum (fun b : G.Dart =>
      (if i = tip h b then (1 : ℚ) else 0) * if j = b.fst then 1 else 0)
    simp only [tip_flip] at s
    change (∑ b : G.Dart, (if i = tip h b then (1 : ℚ) else 0) * if j = b.snd then 1 else 0) = _
      at s
    rw [tip_start] at s
    rw [Matrix.mul_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply]
    simp only [ends_turn,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    have u : (∑ b : G.Dart, (if i = tip h b then (1 : ℚ) else 0) * Mᵀ b j) = 2 * A i j := by
      simp only [transpose_apply,endSum,of_apply,mul_add,sum_add_distrib,tip_start,s]
      ring
    rw [u,smul_eq_mul]
    ring
  rw [e,ends_gram h]
  module

noncomputable def tripleSum (h : G.IsSRGWith 99 14 1 2) : Matrix V G.Dart ℚ := M * turnSum h

lemma triple_form (h : G.IsSRGWith 99 14 1 2) (B : Matrix V V ℚ) (a b : G.Dart) :
    ((tripleSum h)ᵀ * (B * tripleSum h)) a b =
      B a.fst b.fst + B a.fst b.snd + 2 * B a.fst (tip h b) +
        (B a.snd b.fst + B a.snd b.snd + 2 * B a.snd (tip h b)) +
        2 * (B (tip h a) b.fst + B (tip h a) b.snd + 2 * B (tip h a) (tip h b)) := by
  have t (i : V) (b : G.Dart) : tripleSum h i b = (if i = b.fst then 1 else 0) +
      (if i = b.snd then 1 else 0) + ((if i = tip h b then 1 else 0) +
        if i = tip h b then 1 else 0) := by
    rw [tripleSum,ends_turn,endSum,of_apply]
    ring
  have r (i : V) : (B * tripleSum h) i b = B i b.fst + B i b.snd + 2 * B i (tip h b) := by
    rw [Matrix.mul_apply]
    simp only [t,mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    ring
  rw [Matrix.mul_apply]
  simp only [transpose_apply,r]
  simp only [t,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  ring

noncomputable def tripleTrace (h : G.IsSRGWith 99 14 1 2) : Matrix V V ℚ :=
  tripleSum h * (P * (tripleSum h)ᵀ)

lemma triple_pair (h : G.IsSRGWith 99 14 1 2) (B : Matrix V V ℚ) :
    (B * tripleTrace h).trace =
      ∑ a, ∑ b ∈ (parallel G).neighborFinset a, ((tripleSum h)ᵀ * (B * tripleSum h)) b a := by
  rw [tripleTrace,← Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
  exact sum_congr rfl fun a _ => by rw [diag_apply,_root_.SimpleGraph.adjMatrix_mul_apply]

lemma triple_trace (h : G.IsSRGWith 99 14 1 2) : (tripleTrace h).trace = 0 := by
  have t := triple_pair h 1
  rw [Matrix.one_mul] at t
  rw [t]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b m => ?_
  have p := ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m).symm
  have q := square_iff.mp p
  have e (x y : V) (n : x ≠ y) : (1 : Matrix V V ℚ) x y = 0 := by rw [Matrix.one_apply,ite_eq_right n]
  rw [triple_form,e _ _ q.2.2.2.2.2.ne.symm,e _ _ q.1,e _ _ (tip_separate h p),
    e _ _ q.2.1,e _ _ q.2.2.2.1.ne,e _ _ (tip_clear h p),e _ _ (tip_separate h p.symm).symm,
    e _ _ (tip_clear h p.symm).symm,e _ _ (fun r : tip h b = tip h a => tip_missing h p (r ▸ tip_left h b))]
  norm_num

lemma triple_adjacent (h : G.IsSRGWith 99 14 1 2) :
    (A * tripleTrace h).trace = 33264 + 2 * returnMass G := by
  have m (b : G.Dart) : ∑ a, once b a * tipContact h b a =
      2 * ∑ a ∈ (parallel G).neighborFinset b, tipContact h b a :=
    once_dots _ _ fun a => by rw [tipContact,tipContact,tip_flip]
  have r := prism_mass h
  simp only [dartPair,m,← mul_sum] at r
  rw [triple_pair]
  have e (a b : G.Dart) (n : b ∈ (parallel G).neighborFinset a) :
      ((tripleSum h)ᵀ * (A * tripleSum h)) b a = 2 + 4 * tipContact h a b := by
    have p := ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp n).symm
    have q := square_iff.mp p
    have z (x y : V) (n : ¬ G.Adj x y) : A x y = 0 := by
      rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right n]
    have o (x y : V) (n : G.Adj x y) : A x y = 1 := by
      rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_left n]
    rw [triple_form,o _ _ q.2.2.2.2.2.symm,z _ _ (q.missing h),z _ _ (tip_missing h p),
      z _ _ (q.rot.missing h),o _ _ q.2.2.2.1,z _ _ (tip_inert h p),
      z _ _ (fun r => tip_missing h p.symm r.symm),z _ _ (fun r => tip_inert h p.symm r.symm),
      tipContact,(G.isSymm_adjMatrix (α := ℚ)).apply (tip h a) (tip h b)]
    ring
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b n => e a b n]
  simp only [sum_add_distrib,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,
    parallel_degree h,card_univ,dart_count h,nsmul_eq_mul,← mul_sum]
  norm_num
  linarith only [r]

end Conway99.Correspondence
