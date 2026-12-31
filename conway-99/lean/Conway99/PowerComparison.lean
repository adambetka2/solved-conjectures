module

public import Conway99.TurnedRank
public import Conway99.BalancedPeriods

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest CornerForms Module

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X : Matrix V V ℚ}

def oppositeChange (b : G.Dart → ℚ) : ℚ :=
  ∑ a, ∑ c ∈ (parallel G).neighborFinset a, (b a - b c) ^ 2

noncomputable def triangleChange (h : G.IsSRGWith 99 14 1 2) (b : G.Dart → ℚ) : ℚ :=
  ∑ a, (b a - b (turn h a)) ^ 2

def oppositeFourthLoss (w : G.Dart → ℚ) : ℚ :=
  ∑ a, ∑ c ∈ (parallel G).neighborFinset a, (w a + w c) ^ 4

def PowerComparison (h : G.IsSRGWith 99 14 1 2) : Prop :=
  ∀ b : G.Dart → ℚ, (∀ a, b a.symm = b a) →
    8 * triangleChange h b ≤ 3 * oppositeChange b

lemma power_turn_sum (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (a : G.Dart) :
    onDarts G X a + onDarts G X (turn h a) + onDarts G X (turn h (turn h a)) = 0 := by
  change X a.fst a.snd + X a.snd (mate h a.fst a.snd) +
    X (turn h (turn h a)).toProd.1 (turn h (turn h a)).toProd.2 = 0
  rw [turn_twice]
  exact edge_triangle h p a.adj (mate_adj h a.adj).1 (mate_adj h a.adj).2

lemma power_triangle (a b c : ℚ) (t : a + b + c = 0) :
    (a^2-b^2)^2 + (b^2-c^2)^2 + (c^2-a^2)^2 = a^4 + b^4 + c^4 := by
  rw [show c = -a-b by linarith]
  ring

lemma power_triangle_sum (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    triangleChange h (fun a => onDarts G X a ^ 2) = ∑ a, onDarts G X a ^ 4 := by
  let w := onDarts G X
  let f (a : G.Dart) := (w a ^ 2 - w (turn h a) ^ 2) ^ 2 - w a ^ 4
  have t (a) : f a + f (turn h a) + f (turn h (turn h a)) = 0 := by
    have q := power_triangle _ _ _ (power_turn_sum h p a)
    simp only [f,turn_thrice]
    unfold w
    linarith
  have s (g : G.Dart → ℚ) : ∑ a, g (turn h a) = ∑ a, g a :=
    Equiv.sum_comp (rotation h) g
  have z := sum_eq_zero (s := univ) (fun a _ => t a)
  rw [sum_add_distrib,sum_add_distrib,s (fun a => f (turn h a)),s f] at z
  have b : ∑ a, f a = 0 := by linarith
  simpa only [f,w,sum_sub_distrib,sub_eq_zero,triangleChange] using b

lemma power_opposite_row (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (a : G.Dart) :
    ∑ c ∈ (parallel G).neighborFinset a, (onDarts G X a + onDarts G X c) = onDarts G X a := by
  rw [sum_add_distrib,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,
    parallel_degree h,← _root_.SimpleGraph.adjMatrix_mulVec_apply,edge_action h p]
  simp only [nsmul_eq_mul,Pi.smul_apply,smul_eq_mul]
  norm_num
  ring

lemma power_reverse (f : G.Dart → G.Dart → ℚ) :
    (∑ a, ∑ c ∈ (parallel G).neighborFinset a, f a c) =
      ∑ c, ∑ a ∈ (parallel G).neighborFinset c, f a c := by
  rw [sum_comm' (t' := univ) (s' := fun c => (parallel G).neighborFinset c)]
  intro a c
  simp only [mem_univ,true_and,and_true,_root_.SimpleGraph.mem_neighborFinset]
  exact _root_.SimpleGraph.adj_comm _ _ _

theorem power_identity (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) :
    3 * oppositeChange (fun a => onDarts G X a ^ 2) + oppositeFourthLoss (onDarts G X) =
    8 * triangleChange h (fun a => onDarts G X a ^ 2) := by
  rw [power_triangle_sum h p]
  let w := onDarts G X
  let f (a c) := (w a + w c) * w a ^ 3
  have e (a c) : 3 * (w a ^ 2 - w c ^ 2)^2 + (w a + w c)^4 = 4 * (f a c + f c a) := by
    unfold f
    ring
  have r (a) : ∑ c ∈ (parallel G).neighborFinset a, f a c = w a ^ 4 := by
    unfold f w
    rw [← sum_mul,power_opposite_row h p]
    ring
  have u := sum_congr (s₁ := univ) rfl fun a _ =>
    sum_congr (s₁ := (parallel G).neighborFinset a) rfl fun c _ => e a c
  have b := power_reverse (fun a c => f c a)
  simp_rw [r] at b
  simp only [sum_add_distrib,← mul_sum,r] at u
  rw [b] at u
  change 3 * (∑ a, ∑ c ∈ (parallel G).neighborFinset a, (w a ^ 2 - w c ^ 2)^2) +
    (∑ a, ∑ c ∈ (parallel G).neighborFinset a, (w a + w c)^4) = 8 * ∑ a, w a ^ 4
  linarith

theorem power_strict (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (n : X ≠ 0) :
    3 * oppositeChange (fun a => onDarts G X a ^ 2) <
    8 * triangleChange h (fun a => onDarts G X a ^ 2) := by
  let w := onDarts G X
  have t : 0 < oppositeFourthLoss w := by
    have r (a : G.Dart) :
        0 ≤ ∑ c ∈ (parallel G).neighborFinset a, (w a + w c) ^ 4 :=
      sum_nonneg fun c _ => by positivity
    apply lt_of_le_of_ne (sum_nonneg (fun a _ => r a))
    intro z
    have q := (sum_eq_zero_iff_of_nonneg (fun a _ => r a)).mp z.symm
    have k : w = 0 := by
      funext a
      rw [show w a = _ from (power_opposite_row h p a).symm]
      refine sum_eq_zero fun c m => ?_
      have s := (sum_eq_zero_iff_of_nonneg
        (fun c (_ : c ∈ (parallel G).neighborFinset a) => show 0 ≤ (w a + w c)^4 by positivity)).mp
        (q a (mem_univ _)) c m
      exact eq_zero_of_pow_eq_zero s
    apply n
    have a : (⟨X,p⟩ : edgeKernel G) = 0 := edge_injection h (by
      rw [map_zero]
      exact k)
    exact congrArg Subtype.val a
  change 0 < oppositeFourthLoss (onDarts G X) at t
  linarith only [t,power_identity h p]

theorem power_kernel_zero (h : G.IsSRGWith 99 14 1 2) (f : PowerComparison h) :
    edgeKernel G = ⊥ := by
  apply bot_unique
  intro X p
  apply (Submodule.mem_bot ℚ).mpr
  by_contra n
  exact (power_strict h p n).not_ge (f _ fun a => by
    change X a.snd a.fst ^ 2 = X a.fst a.snd ^ 2
    rw [Matrix.IsSymm.apply p.1.1])

theorem power_square_rank (h : G.IsSRGWith 99 14 1 2) (f : PowerComparison h) :
    finrank ℚ (squareSpace G) = 298 + finrank ℚ (periodSpace G) := by
  have t := period_rank h
  rw [power_kernel_zero h f,finrank_bot] at t
  omega

end Conway99.Correspondence
