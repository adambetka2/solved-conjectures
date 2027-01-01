module

public import Conway99.ThirdEnergy

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

variable (h : G.IsSRGWith 99 14 1 2)

local notation "H" => (once (G := G))
local notation "K" => (twice (G := G))
local notation "N" => (allStarts h)
local notation "S" => (starTurn h)

noncomputable def turnPair (h : G.IsSRGWith 99 14 1 2) (f g : G.Dart → G.Dart → ℚ) : ℚ :=
  dartPair f (fun a => otherTurns h (g a))

lemma cross_turn (x y : G.Dart → ℚ) :
    (∑ b, x b * y (turn h b)) = ∑ b, y b * x (turn h (turn h b)) := by
  rw [← Equiv.sum_comp (rotation h) (fun b => y b * x (turn h (turn h b)))]
  simp only [show ∀ x, rotation h x = turn h x from fun _ => rfl,turn_thrice,mul_comm (x _)]

lemma turn_pair_comm (f g : G.Dart → G.Dart → ℚ) :
    turnPair h f g = turnPair h g f := by
  apply sum_congr rfl
  intro a _
  simp only [otherTurns,mul_add,sum_add_distrib]
  rw [cross_turn h (f a) (g a),cross_turn h (g a) (f a),add_comm]

lemma turn_pair_self (f : G.Dart → ℚ) :
    ∑ b, (removeMean (rotation h) f b)^2 =
      6 * (∑ b, f b * f b) - 3 * ∑ b, f b * otherTurns h f b := by
  rw [removeMean_sq (rotation h) (turn_thrice h)]
  simp only [otherTurns,sq,mul_add,sum_add_distrib,
    show ∀ x, rotation h x = turn h x from fun _ => rfl]
  linarith only [cross_turn h f f]

lemma turn_start (a b : G.Dart) : allStarts h (turn h a) b = allStarts h a b := by
  simp only [allStarts,turn_thrice]
  ring

lemma pair_all (g : G.Dart → G.Dart → ℚ) :
    dartPair N g = ∑ a, ∑ b, once a b * (g a b + g (turn h a) b + g (turn h (turn h a)) b) := by
  simp only [dartPair,allStarts,add_mul,mul_add,sum_add_distrib]
  have t (f : G.Dart → ℚ) (w : G.Dart → ℚ) :
      ∑ a, f (turn h a) * w a = ∑ a, f a * w (turn h (turn h a)) := by
    simpa only [mul_comm (f _)] using cross_turn h w f
  have s (b : G.Dart) :
      ∑ a, once (turn h a) b * g a b = ∑ a, once a b * g (turn h (turn h a)) b :=
    t (once · b) (g · b)
  have v (b : G.Dart) :
      ∑ a, once (turn h (turn h a)) b * g a b = ∑ a, once a b * g (turn h a) b := by
    simpa only [mul_comm (g _ _)] using (cross_turn h (once · b) (g · b)).symm
  rw [add_assoc,add_assoc]
  congr 1
  rw [sum_comm (f := fun a b => once (turn h a) b * g a b),sum_comm
    (f := fun a b => once (turn h (turn h a)) b * g a b)]
  simp_rw [s,v]
  rw [sum_comm (f := fun b a => once a b * g (turn h a) b),sum_comm
    (f := fun b a => once a b * g (turn h (turn h a)) b),add_comm]

lemma all_fixed (g : G.Dart → G.Dart → ℚ) (e : ∀ a b, g (turn h a) b = g a b) :
    dartPair N g = 3 * dartPair H g := by
  rw [pair_all]
  simp only [e,mul_add,sum_add_distrib,dartPair]
  ring

lemma turn_once (a b : G.Dart) (v : once a b ≠ 0) : otherTurns h (once a) b = 0 := by
  rcases once_ne v with p|p
  · exact once_turns h p
  rw [← turns_flip h (once_flip a),once_turns h p]

include h in
lemma once_self : dartPair H H = 1386*24 := by
  have t (a b : G.Dart) : once a b * once a b = once a b := by
    by_cases v : once a b = 0
    · simp [v]
    simp [(star_once h v).1]
  simp only [dartPair,t,once_card h,sum_const,card_univ,dart_count h,nsmul_eq_mul,Nat.cast_ofNat]

lemma once_off : turnPair h H H = 0 := by
  apply sum_eq_zero
  intro a _
  refine sum_eq_zero fun b _ => ?_
  by_cases v : once a b = 0
  · rw [v,zero_mul]
  change once a b * otherTurns h (once a) b = _
  rw [turn_once h a b v,mul_zero]

lemma once_all : dartPair H N = 1386*24 := by
  rw [← once_self h]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases v : once a b = 0
  · rw [v,zero_mul,zero_mul]
  have z := turn_once h b a (by rwa [once_comm])
  rw [otherTurns,once_comm b,once_comm b] at z
  rw [allStarts,add_assoc,z,add_zero]

lemma all_norm : dartPair N N = 1386*72 := by
  rw [all_fixed h N (turn_start h),once_all]
  norm_num

lemma once_all_turn : turnPair h H N = 2*returnMass G := by
  rw [← prism_mass h,turnPair,dartPair,dartPair,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases v : once a b = 0
  · rw [v,zero_mul,zero_mul,mul_zero]
  rw [starts_on_sides h v]
  ring

lemma all_turn : turnPair h N N = 6*returnMass G := by
  have t (a b : G.Dart) : otherTurns h (N (turn h a)) b = otherTurns h (N a) b := by
    simp only [otherTurns,turn_start]
  rw [turnPair,all_fixed h _ t]
  change 3 * turnPair h H N = _
  rw [once_all_turn]
  ring

lemma twice_all_turn : bendMass h ≤ turnPair h K N := by
  rw [← bend_mass_right]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left ?_ (twice_nonneg h _ _)
  have t (b : G.Dart) : once a b ≤ allStarts h a b :=
    le_trans (le_add_of_nonneg_right (once_nonneg _ _)) (le_add_of_nonneg_right (once_nonneg _ _))
  exact add_le_add (t _) (t _)

lemma twice_turn : 0 ≤ turnPair h K K := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (twice_nonneg h _ _)
    (add_nonneg (twice_nonneg h _ _) (twice_nonneg h _ _))

end Conway99.Correspondence
