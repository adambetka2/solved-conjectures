module

public import Conway99.MixedTest
public import Conway99.HexTriangles
public import Conway99.SquareFaces
public import Conway99.SquareTips
public import Conway99.SquarePairs
public import Conway99.EdgeEight

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Transport
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

lemma cubes_capped (h : G.IsSRGWith 99 14 1 2) :
    aroundSum G (fun x _ y _ => ((cubeSets G x y).card : ℚ)) ≤
      33264 + 2 * (∑ w, skewValue h w) + ∑ w : Walk G, capValue w := by
  let R : Equiv.Perm (Walk G) := Function.Involutive.toPerm Walk.reverse Walk.reverse_twice
  let E : Equiv.Perm (Walk G) := Function.Involutive.toPerm (fun w => Walk.of w.2.rev) fun _ => rfl
  have a := sum_le_sum (s := univ) fun (w : Walk G) _ => cube_capped h w.2
  have b : (∑ w : Walk G, skewValue h (Walk.reverse (Walk.of w.2))) = ∑ w, skewValue h w :=
    Equiv.sum_comp R (skewValue h)
  have c : (∑ w : Walk G, skewValue h (Walk.reverse (Walk.of w.2.rev))) = ∑ w, skewValue h w :=
    Equiv.sum_comp (E.trans R) (skewValue h)
  have d : (∑ w : Walk G, capValue (capSource h (Walk.of w.2))) = ∑ w : Walk G, capValue w :=
    Equiv.sum_comp (capSource h) capValue
  have n : (∑ _w : Walk G, (1 : ℚ)) = 16632 :=
    (around_walks fun _ _ _ _ => 1).symm.trans (around_count h)
  have t : (∑ _w : Walk G, (2 : ℚ)) = 2 * ∑ _w : Walk G, (1 : ℚ) := by
    rw [mul_sum,mul_one]
  rw [around_walks]
  simp only [sum_add_distrib] at a
  linarith only [a,b,c,d,n,t]

lemma cap_budget (h : G.IsSRGWith 99 14 1 2) :
    (∑ w : Walk G, capValue w) + 2 * (∑ w, skewValue h w) + 2 * (∑ w : Walk G, met w) +
      12 * ((prismPairs G).card : ℚ) ≤ 16632 := by
  have split (F : Walk G → ℚ) : (∑ w, F w * (1 - flat w)) = (∑ w, F w) - ∑ w, F w * flat w := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by ring
  have o := run_total h
  rw [split met,split (doubled h)] at o
  linarith only [o,(fork_total h).2.1,(fork_total h).2.2,own_flats h,flat_sole h,flat_wide h,
    flat_total h]

theorem tip_ceiling (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 716 := by
  have t := mixed_test h (a := 19/125) (b := 3/100) (by norm_num) (by norm_num) (103/4000)
  have a : aroundSum G (fun x u y v => mixedForm G (squareMark x u y v) (squareMark x u y v)) =
      730/9 * 16632 := by
    rw [even_congr (H := fun _ _ _ _ => 730/9 * 1) fun x u y v w =>
      (square_self h w).trans (mul_one _).symm,around_scale,around_count h]
  have b : 100 * 1386 ≤ triangleSum G (fun i j z =>
      mixedForm G (faceMark i j z) (faceMark i j z)) := by
    rw [← triangle_count h,← triangle_scale]
    exact triangle_mono fun i j z ij iz jz => (mul_one _).trans_le (face_self h ij iz jz).ge
  have c : (∑ x, mixedForm G (tipMark G x) (tipMark G x)) = 99 * 280 := by
    rw [sum_congr rfl fun x _ => tip_self h x,sum_const,card_univ,h.card,nsmul_eq_mul]
    norm_num
  have u : 0 ≤ ∑ w, skewValue (G := G) h w := sum_nonneg fun w _ => by
    unfold skewValue
    split <;> norm_num
  have v : 0 ≤ ∑ w : Walk G, capValue w := sum_nonneg fun w _ => cap_nonneg w
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  by_contra! e
  have k : (717 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  linarith only [t,a,b,c,u,v,p,k,square_pairs h,square_faces h,square_tips h,face_pairs h,
    face_tips h,tip_pairs h,hex_total h,tip_total_square h,cubes_capped h,cap_budget h]

theorem tip_ceiling_bounds (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    290 ≤ Module.finrank ℚ (squareSpace G) ∧ Module.finrank ℚ (squareSpace G) ≤ 716 ∧
      59 ≤ Module.finrank ℚ (primitive c) ∧ Module.finrank ℚ (primitive c) ≤ 485 := by
  have t := tip_ceiling h
  have u := square_lower_eight h
  have e := primitive_exact h c
  omega

theorem tip_ceiling_periods (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (periodSpace G) ≤ 426 := by
  have t := tip_ceiling h
  have k := edge_eight h
  have r := period_rank h
  omega

end Conway99.Correspondence
