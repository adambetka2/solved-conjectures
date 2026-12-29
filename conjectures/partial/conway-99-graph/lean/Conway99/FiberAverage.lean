module

public import Conway99.ScalarFibers
public import Conway99.PlaneCounts

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [Fintype W] [DecidableEq W]

open Plane
attribute [local instance] Plane.dualType

omit [DecidableEq W] in
lemma forms_card (W : Type*) [AddCommGroup W] [Module (ZMod 3) W] [Fintype W] :
    Fintype.card (Form W) = Fintype.card W := by
  rw [Module.card_eq_pow_finrank (K := ZMod 3), Module.card_eq_pow_finrank (K := ZMod 3)
    (V := W), Subspace.dual_finrank_eq]

lemma forms_sum (w : W) :
    (∑ l : Form W, (3 * (if l w = 0 then (1:ℤ) else 0) - 1)) =
    (Fintype.card W : ℤ) * (if w = 0 then 2 else 0) := by
  classical
  by_cases z : w = 0
  · simp [z, forms_card]
  let e := Module.evalEquiv (ZMod 3) W
  have n : e w ≠ 0 := (map_ne_zero_iff e e.injective).mpr z
  have c := kernel_count n
  have f : (univ.filter (fun l : Form W => l w = 0)).card =
      3 ^ (Module.finrank (ZMod 3) W - 1) := by
    have r : (points (Form W)).filter (fun l => e w l = 0) =
        (univ.filter fun l : Form W => l w = 0).erase 0 := by
      ext l
      simp only [mem_filter, mem_points, mem_erase, mem_univ, true_and]
      rfl
    rw [r, card_erase_of_mem (by simp), Subspace.dual_finrank_eq] at c
    have u : 0 < (univ.filter fun l : Form W => l w = 0).card :=
      card_pos.mpr ⟨0, by simp⟩
    have v : 0 < 3 ^ (Module.finrank (ZMod 3) W - 1) := by positivity
    omega
  have g : 0 < Module.finrank (ZMod 3) W := by
    let : Nontrivial W := ⟨w,0,z⟩
    exact Module.finrank_pos
  simp only [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul,
    mul_one, ite_eq_right z, mul_zero, f, forms_card]
  rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  have r : 3 ^ Module.finrank (ZMod 3) W =
      3 * 3 ^ (Module.finrank (ZMod 3) W - 1) := by
    simpa [Nat.sub_add_cancel g, Nat.mul_comm] using
      pow_succ (3 : ℕ) (Module.finrank (ZMod 3) W - 1)
  rw [r]
  norm_num

omit [DecidableEq V] in
lemma average_pairs (h : G.IsSRGWith 99 14 1 2) (f : V → W) :
    (∑ l : Form W, (3 * pairs (fun x => l (f x)) - 99 ^ 2)) =
      (Fintype.card W : ℤ) * (2 * pairs f) := by
  have a (x y : V) :
      ∑ l : Form W, (3 * (if l (f x) = l (f y) then (1:ℤ) else 0) - 1) =
        (Fintype.card W : ℤ) * (2 * (if f x = f y then 1 else 0)) := by
    simpa only [map_sub, sub_eq_zero, mul_ite, mul_one, mul_zero] using forms_sum (f x - f y)
  have e := sum_congr (s₁ := univ) rfl fun x _ =>
    sum_congr (s₁ := univ) rfl fun y _ => a x y
  rw [show (∑ x, ∑ y, ∑ l : Form W,
      (3 * (if l (f x) = l (f y) then (1:ℤ) else 0) - 1)) =
      (∑ l : Form W, (3 * pairs (fun x => l (f x)) - 99 ^ 2)) by
    simp_rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Form W)))]
    apply sum_congr rfl
    intro l _
    simp only [pairs, sum_sub_distrib, ← mul_sum, sum_const, card_univ, h.card,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring] at e
  simpa only [pairs, ← mul_sum] using e

omit [DecidableEq V] in
lemma average_triples (h : G.IsSRGWith 99 14 1 2) (f : V → W) :
    (∑ l : Form W, (3 * triples (fun x => l (f x)) - 99 ^ 3)) =
      (Fintype.card W : ℤ) * (2 * triples f) := by
  have a (x y z : V) :
      ∑ l : Form W, (3 * (if l (f x) + l (f y) + l (f z) = 0 then (1:ℤ) else 0) - 1) =
        (Fintype.card W : ℤ) * (2 * (if f x + f y + f z = 0 then 1 else 0)) := by
    simpa only [map_add, mul_ite, mul_one, mul_zero] using forms_sum (f x + f y + f z)
  have e := sum_congr (s₁ := univ) rfl fun x _ =>
    sum_congr (s₁ := univ) rfl fun y _ => sum_congr (s₁ := univ) rfl fun z _ => a x y z
  rw [show (∑ x, ∑ y, ∑ z, ∑ l : Form W,
      (3 * (if l (f x) + l (f y) + l (f z) = 0 then (1:ℤ) else 0) - 1)) =
      (∑ l : Form W, (3 * triples (fun x => l (f x)) - 99 ^ 3)) by
    simp_rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Form W)))]
    apply sum_congr rfl
    intro l _
    simp only [triples, sum_sub_distrib, ← mul_sum, sum_const, card_univ, h.card,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring] at e
  simpa only [triples, ← mul_sum] using e

variable (f : V → W)
    (p : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → f x + f y + f z = 0)
include p

omit [DecidableEq W] [Fintype W] in
lemma at_form (l : Form W) : (fun x => l (f x)) ∈ labels G := by
  apply LinearMap.mem_ker.mpr
  funext L
  simp only [mulVecLin_apply, mulVec, dotProduct, incidence, of_apply, ite_mul, one_mul,
    zero_mul, ← sum_filter, Pi.zero_apply]
  rw [show univ.filter (fun y => y ∈ L.val) = L.val by ext; simp]
  obtain ⟨x,y,z,xy,xz,yz,e⟩ := card_eq_three.mp (triangle_face L).card_eq
  have b := _root_.SimpleGraph.is3Clique_triple_iff.mp
    (show G.IsNClique 3 {x,y,z} by rw [← e]; exact triangle_face L)
  simpa [e, xy, xz, yz, add_assoc] using congrArg (fun w => l w) (p b.1 b.2.1 b.2.2)

theorem fiber_moment (h : G.IsSRGWith 99 14 1 2) :
    7585974 ≤ (Fintype.card W : ℤ) * (7 * triples f + 81 * pairs f) := by
  let val (l : Form W) : ℤ := 7 * (3 * triples (fun x => l (f x)) - 99 ^ 3) +
    81 * (3 * pairs (fun x => l (f x)) - 99 ^ 2)
  have e : (∑ l, val l) = 2 * (Fintype.card W : ℤ) * (7 * triples f + 81 * pairs f) := by
    unfold val
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, average_triples h, average_pairs h]
    ring
  have a : val 0 = 15171948 := by simp [val, triples, pairs, h.card]
  have u : val 0 ≤ ∑ l, val l :=
    single_le_sum (f := val) (fun l _ => scalar_fiber h ⟨_,at_form f p l⟩) (mem_univ _)
  linarith only [e,a,u]

end Conway99.Ternary
