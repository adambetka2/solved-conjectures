module

public import Conway99.PlaneMoments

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
lemma fiber_min {l : Form W} (m : l ≠ 0) : (F.fiber l).card ≠ 1 := by
  intro b
  obtain ⟨y,h⟩ := card_pos.mp (by omega : 0 < (F.fiber l).card)
  have a : y ∈ F.active := F.mem_active.mpr (by rw [F.mem_fiber.mp h]; exact m)
  have q := F.dir_min a
  rw [F.size_dir a,F.mem_fiber.mp h,b] at q
  omega

variable (d : Module.finrank (ZMod 3) W = 3)
include d

lemma squares_eq (b : ∀ t ∈ points W, F.excess t ≤ 1) :
    (∑ l ∈ points (Form W), F.score l ^ 2) = 2 * F.total ^ 2 + 12 * F.total := by
  have r (t : W) (m : t ∈ points W) : F.excess t ^ 2 = F.excess t := by
    have := F.excess_bound (mem_points.mp m)
    have := b t m
    rcases (by omega : F.excess t = 0 ∨ F.excess t = 1) with e|e <;> simp [e]
  rw [F.score_sq d, sum_congr rfl r]
  rfl

lemma weight_step (s : F.active.card = 84) (a : ∀ l : Form W, l ≠ 0 → (F.fiber l).card ≠ 3)
    (t : W) (m : t ∈ points W) : F.excess t ≤ 1 := by
  by_contra! h
  have e := mem_points.mp m
  have := F.excess_bound e
  have z := F.excess_eq e
  let S := F.active.filter fun y => F.ev y t = 0
  have r : S.card = 18 := by
    have b := F.active.card_filter_add_card_filter_not (fun y => F.ev y t = 0)
    have q : F.active.filter (fun y => ¬ F.ev y t = 0) =
        univ.filter (fun y => F.ev y t ≠ 0) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, F.mem_active]
      exact and_iff_right_of_imp fun g w => g (DFunLike.congr_fun w t)
    rw [q] at b
    change S.card + _ = _ at b
    unfold weight at z
    omega
  have k (y : V) (n : y ∈ S) : F.dir y ⊆ S := by
    obtain ⟨u,v⟩ := mem_filter.mp n
    exact fun w l => mem_filter.mpr ⟨F.dir_sub u l,F.dir_zero t v w l⟩
  have c : 4 ∣ S.card := by
    rw [F.by_direction S k]
    refine dvd_sum fun D g => ?_
    obtain ⟨y,p,rfl⟩ := mem_image.mp g
    obtain ⟨j,f⟩ := mem_filter.mp p
    have y' := F.mem_active.mp j
    have := F.score_ge e f
    have := F.score_eq d y'
    have := a _ y'
    have := F.dir_min j
    rw [F.size_dir j] at this ⊢
    omega
  omega

lemma full_three (s : F.active.card = 84) :
    ∃ l : Form W, l ≠ 0 ∧ (F.fiber l).card = 3 := by
  by_contra! a
  have b (l : Form W) (m : l ∈ points (Form W)) :
      0 ≤ F.score l ^ 2 - 12 * F.score l + 32 := by
    have n := mem_points.mp m
    have := F.score_eq d n
    have := a _ n
    rcases (by omega : F.score l ≤ 4 ∨ 8 ≤ F.score l) with q|q
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr q)
        (sub_nonpos.mpr (show F.score l ≤ 8 by omega))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (show 4 ≤ F.score l by omega)) (sub_nonneg.mpr q)]
  have z := sum_nonneg b
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, F.squares_eq d (F.weight_step d s a),
    F.score_sum d, sum_const, nsmul_eq_mul, dual_count d,F.total_eq d,s] at z
  norm_num at z

lemma small_score (s : F.active.card = 80) {l : Form W} (m : l ≠ 0) :
    F.score l ≤ 4 ∧ 2 ≤ (F.fiber l).card ∧ (F.fiber l).card ≤ 4 := by
  have := F.score_nonneg l
  have := F.score_le l
  have := F.fiber_min m
  have := F.score_eq d m
  have := F.total_eq d
  omega

lemma small_step (s : F.active.card = 80) (t : W) (m : t ∈ points W) : F.excess t ≤ 1 := by
  have b : (∑ l ∈ points (Form W) with l t = 0, F.score l) ≤
      ∑ _l ∈ points (Form W) with _l t = 0, (4 : ℤ) :=
    sum_le_sum fun _ a => (F.small_score d s (mem_points.mp (mem_filter.mp a).1)).1
  rw [F.score_through d (mem_points.mp m), sum_const,nsmul_eq_mul,
    dual_through d (mem_points.mp m), F.total_eq d,s] at b
  omega

lemma small_moment (s : F.active.card = 80) :
    (∑ l ∈ points (Form W), (F.score l ^ 2 - 10 * F.score l + 24)) = 288 := by
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, F.squares_eq d (F.small_step d s),
    F.score_sum d, sum_const, nsmul_eq_mul, dual_count d, F.total_eq d,s]
  norm_num

end Conway99.Ternary.Star
