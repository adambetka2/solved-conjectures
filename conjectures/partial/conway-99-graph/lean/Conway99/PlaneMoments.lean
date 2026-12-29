module

public import Conway99.WeightPlane

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary.Star

open Finset Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z a b u v w : V} {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [Fintype W]

variable (F : Star G x W)
open Plane
open scoped Classical
attribute [local instance] dualType

omit [Fintype W] in
lemma antipodal {t : W} (m : t ≠ 0) : t ≠ -t := by
  intro h
  have b : t + t = -t := by
    rw [← two_smul (ZMod 3) t, show (2 : ZMod 3) = -1 from by decide, neg_one_smul]
  rw [← h] at b
  exact m (add_left_cancel (b.trans (add_zero _).symm))

omit [DecidableEq V] in
lemma transform (S : Finset (Form W)) (g : Form W → ℤ) :
    ∑ l ∈ S, F.score l * g l = ∑ t ∈ points W, F.excess t * ∑ l ∈ S with l t = 0, g l := by
  simp_rw [score,sum_mul,mul_sum, sum_filter]
  rw [sum_comm]

omit [DecidableEq V] in
lemma score_nonneg (l : Form W) : 0 ≤ F.score l :=
  sum_nonneg fun _ m => (F.excess_bound (mem_points.mp (mem_filter.mp m).1)).1

omit [DecidableEq V] in
lemma score_le (l : Form W) : F.score l ≤ F.total :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ m _ =>
    (F.excess_bound (mem_points.mp m)).1

omit [DecidableEq V] in
lemma score_ge {l : Form W} {t : W} (m : t ≠ 0) (n : l t = 0) :
    2 * F.excess t ≤ F.score l := by
  have a : ({t,-t} : Finset W) ⊆ (points W).filter fun s => l s = 0 := by
    simp [insert_subset_iff, mem_points, m,n]
  have z := sum_le_sum_of_subset_of_nonneg (f := F.excess) a fun u k _ =>
    (F.excess_bound (mem_points.mp (mem_filter.mp k).1)).1
  rwa [sum_pair (antipodal m), F.excess_neg, ← two_mul] at z

variable (d : Module.finrank (ZMod 3) W = 3)
include d

lemma dual_pair {t s : W} (m : t ≠ 0) (n : s ≠ 0) :
    (∑ l ∈ (points (Form W)).filter (fun l => l t = 0) with l s = 0, (1 : ℤ)) =
      2 + (if s = t then 6 else 0) + (if s = -t then 6 else 0) := by
  rw [sum_const,nsmul_eq_mul,mul_one]
  by_cases a : s = t
  · subst s
    simp [antipodal m, filter_filter, dual_through d m]
  by_cases b : s = -t
  · rw [ite_eq_right a,ite_eq_left b,b]
    simp [filter_filter,dual_through d m]
  rw [dual_meet d m n a b, ite_eq_right a, ite_eq_right b]
  decide

omit [DecidableEq V] in
lemma score_through {t : W} (m : t ≠ 0) :
    (∑ l ∈ points (Form W) with l t = 0, F.score l) = 2 * F.total + 12 * F.excess t := by
  have z := F.transform ((points (Form W)).filter fun l => l t = 0) (fun _ => 1)
  simp only [mul_one] at z
  rw [z, sum_congr rfl fun s n => congrArg (F.excess s * ·) (dual_pair d m (mem_points.mp n))]
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
    ite_eq_left (mem_points.mpr m), ite_eq_left (mem_points.mpr (neg_ne_zero.mpr m)),
    F.excess_neg, ← sum_mul]
  unfold total
  ring

omit [DecidableEq V] in
lemma score_sum : (∑ l ∈ points (Form W), F.score l) = 8 * F.total := by
  have z := F.transform (points (Form W)) (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at z
  rw [z, sum_congr rfl fun t m => congrArg (F.excess t * ·)
    (congrArg (Nat.cast : ℕ → ℤ) (dual_through d (mem_points.mp m))), ← sum_mul, mul_comm]
  rfl

omit [DecidableEq V] in
lemma score_sq : (∑ l ∈ points (Form W), F.score l ^ 2) =
    2 * F.total ^ 2 + 12 * ∑ t ∈ points W, F.excess t ^ 2 := by
  simp only [sq]
  rw [F.transform, sum_congr rfl fun t m => congrArg (F.excess t * ·)
    (F.score_through d (mem_points.mp m))]
  simp only [mul_add, sum_add_distrib, ← sum_mul, mul_left_comm (F.excess _) 12, ← mul_sum]
  unfold total
  ring

end Conway99.Ternary.Star
