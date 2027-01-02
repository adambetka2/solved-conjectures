module

public import Conway99.PlaneCounts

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

def weight (t : W) : ℤ := (univ.filter fun y => F.ev y t ≠ 0).card

def excess (t : W) : ℤ := (F.weight t - 54) / 6

noncomputable def score (l : Form W) := ∑ t ∈ (points W).filter (fun t => l t = 0), F.excess t

noncomputable def total := ∑ t ∈ points W, F.excess t

omit [Fintype W] [DecidableEq V] in
lemma excess_eq {t : W} (n : t ≠ 0) : F.weight t = 54 + 6 * F.excess t := by
  obtain ⟨_,_,a⟩ := F.weights n
  unfold excess weight
  omega

omit [Fintype W] in
lemma excess_bound {t : W} (n : t ≠ 0) : 0 ≤ F.excess t ∧ F.excess t ≤ 2 := by
  obtain ⟨a,b,_⟩ := F.weights n
  unfold excess weight
  omega

omit [Fintype W] [DecidableEq V] in
lemma excess_neg (t : W) : F.excess (-t) = F.excess t := by
  simp [excess,weight]

omit [DecidableEq V] [Fintype W] in
lemma weight_sum (S : Finset W) :
    ∑ t ∈ S, F.weight t = ∑ y ∈ F.active, ((S.filter fun t => F.ev y t ≠ 0).card : ℤ) := by
  have b (t : W) : univ.filter (fun y => F.ev y t ≠ 0) =
      F.active.filter (fun y => F.ev y t ≠ 0) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, F.mem_active]
    exact (and_iff_right_of_imp fun m e => m (DFunLike.congr_fun e t)).symm
  simp_rw [weight,b, ← sum_boole]
  rw [sum_comm]

omit [DecidableEq V] in
lemma adjust (S : Finset W) (s : S ⊆ points W) :
    (∑ t ∈ S, F.weight t) = 54 * S.card + 6 * ∑ t ∈ S, F.excess t := by
  have a := sum_congr (s₁ := S) (s₂ := S) rfl fun t m => F.excess_eq (mem_points.mp (s m))
  rw [a, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, mul_comm (S.card : ℤ)]

variable (d : Module.finrank (ZMod 3) W = 3)
include d

omit [DecidableEq V] in
lemma total_eq : F.total = 3 * (F.active.card : ℤ) - 234 := by
  have b (y : V) (m : y ∈ F.active) :
      (((points W).filter fun t => F.ev y t ≠ 0).card : ℤ) = 18 := by
    have q := (points W).card_filter_add_card_filter_not fun t => F.ev y t = 0
    rw [through d (F.mem_active.mp m), count d] at q
    change 8 + ((points W).filter fun t => F.ev y t ≠ 0).card = 26 at q
    omega
  have a := F.adjust (points W) (by exact Subset.rfl)
  rw [F.weight_sum, sum_congr rfl b, sum_const, nsmul_eq_mul, count d] at a
  unfold total
  omega

lemma detections {l : Form W} (n : l ≠ 0) (m : y ∈ F.active) :
    ((((points W).filter fun t => l t = 0).filter fun t => F.ev y t ≠ 0).card : ℤ) =
      6 - (if y ∈ F.fiber l then 6 else 0) - (if y ∈ F.fiber (-l) then 6 else 0) := by
  simp only [F.mem_fiber]
  by_cases a : F.ev y = l
  · rw [ite_eq_left a, ite_eq_right (show F.ev y ≠ -l by rw [a]; exact neg_ne n), a]
    simp [filter_filter]
  by_cases b : F.ev y = -l
  · rw [ite_eq_right a, ite_eq_left b, b]
    simp [filter_filter]
  have z := ((points W).filter fun t => l t = 0).card_filter_add_card_filter_not
    fun t => F.ev y t = 0
  rw [meet d n (F.mem_active.mp m) a b, through d n] at z
  change 2 + (((points W).filter fun t => l t = 0).filter fun t => F.ev y t ≠ 0).card = 8 at z
  rw [ite_eq_right a, ite_eq_right b]
  omega

lemma score_eq {l : Form W} (n : l ≠ 0) :
    F.score l + 2 * (F.fiber l).card = (F.active.card : ℤ) - 72 := by
  have e {q : Form W} (k : q ≠ 0) :
      (∑ y ∈ F.active, if y ∈ F.fiber q then (6 : ℤ) else 0) = (F.fiber q).card * (6 : ℤ) := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr,
      sum_const, nsmul_eq_mul]
    exact fun y m => F.mem_active.mpr (by rw [F.mem_fiber.mp m]; exact k)
  have a := F.adjust ((points W).filter fun t => l t = 0) (filter_subset _ _)
  rw [F.weight_sum, sum_congr rfl fun _ m => F.detections d n m, sum_sub_distrib,
    sum_sub_distrib, e n, e (neg_ne_zero.mpr n), ← F.balanced n,
    sum_const, nsmul_eq_mul, through d n] at a
  unfold score
  omega

end Conway99.Ternary.Star
