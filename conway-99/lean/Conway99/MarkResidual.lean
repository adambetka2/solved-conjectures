module

public import Conway99.JointCeiling

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Transport
open Diagonal (prismPairs)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

noncomputable def tipFrame (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  markFrame G (309/2000) (29/1000)

theorem tip_fourth_pos (h : G.IsSRGWith 99 14 1 2) :
    0 < traceFourth (tipFrame G) := by
  let K := tipFrame G
  have d : dualMap K = K := by
    unfold K tipFrame markFrame
    exact mixed_frame_dual _ _
  have g : (Module.finrank ℚ (LinearMap.range K) : ℚ) ≤ 9801 := by
    have t := Submodule.finrank_le (LinearMap.range K)
    rw [Module.finrank_matrix,Module.finrank_self,h.card] at t
    norm_num at t
    exact_mod_cast t
  have mass : (9801 : ℚ) < LinearMap.trace ℚ _ K := by
    have u (x : V) : entryPair (mixedLift G (tipMark G x)) (mixedLift G (tipMark G x)) = 49 * 280 := by
      rw [mixed_lift_square h (mixed_tip_class h x) (mixed_tip_class h x),tip_self h]
    simp only [K,tipFrame,markFrame,mixedFrame,map_add,map_sum,map_smul,mixed_beam_trace,smul_eq_mul,
      Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,u,sum_const,card_univ,h.card,nsmul_eq_mul,
      Nat.cast_ofNat]
    refine lt_of_lt_of_le (b := (99 : ℚ) * (29/1000 * (49 * 280))) (by norm_num) ?_
    rw [← add_assoc]
    apply le_add_of_nonneg_left
    exact add_nonneg (sum_nonneg fun _ _ => mul_nonneg (by norm_num) (entry_nonneg _))
      (sum_nonneg fun _ _ => mul_nonneg (by norm_num) (entry_nonneg _))
  have a := quad_rank_bound K d 1
  have b := quartic_rank_bound K d 0 1
  change 0 < LinearMap.trace ℚ _ (K ∘ₗ K ∘ₗ K ∘ₗ K)
  linarith only [a,b,g,mass]

theorem tip_credit (h : G.IsSRGWith 99 14 1 2) (r : ℚ) :
    (Module.finrank ℚ (squareSpace G) : ℚ) + frameCredit (markSpace G) (tipFrame G) (2573/4900000) r +
      diagonalGap G / 52500 + ((prismPairs G).card : ℚ) / 570 < 716 + 191/200 := by
  have t := weighted_residual h (a := 309/2000) (b := 29/1000) (y := 2573/100000)
    (by norm_num) (by norm_num) (by norm_num) r
  unfold mixedBound at t
  rw [show (2573/100000 : ℚ)/49 = 2573/4900000 by norm_num] at t
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  unfold tipFrame
  linarith only [t,p,diagonal_gap_nonneg G,met_third h,cube_budget h]

theorem tip_residual (h : G.IsSRGWith 99 14 1 2) (r : ℚ) :
    (Module.finrank ℚ (squareSpace G) : ℚ) + traceGain (tipFrame G) (2573/4900000) r +
      diagonalGap G / 52500 + ((prismPairs G).card : ℚ) / 570 < 716 + 191/200 := by
  have t := tip_credit h r
  unfold frameCredit at t
  linarith only [t,entryNorm_nonneg (frameRemainder (markSpace G) (tipFrame G) (2573/4900000) r)]

theorem residual_ceiling (h : G.IsSRGWith 99 14 1 2) :
    (Module.finrank ℚ (squareSpace G) : ℚ) +
      (traceDelta (tipFrame G) (2573/4900000))^2 / traceFourth (tipFrame G) +
      diagonalGap G / 52500 + ((prismPairs G).card : ℚ) / 570 < 716 + 191/200 := by
  let q := traceDelta (tipFrame G) (2573/4900000)
  let u := traceFourth (tipFrame G)
  have e : traceGain (tipFrame G) (2573/4900000) (q/u) = q^2/u := by
    change 2 * (q/u) * q - (q/u)^2 * u = q^2/u
    have z : u ≠ 0 := (tip_fourth_pos h).ne'
    field_simp
    ring
  exact e ▸ tip_residual h (q/u)

theorem residual_target (h : G.IsSRGWith 99 14 1 2)
    (g : 166 ≤ (traceDelta (tipFrame G) (2573/4900000))^2 / traceFourth (tipFrame G)) :
    Module.finrank ℚ (squareSpace G) ≤ 550 := by
  have p : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  have t : (Module.finrank ℚ (squareSpace G) : ℚ) < 551 := by
    linarith only [g,p,residual_ceiling h,diagonal_gap_nonneg G]
  have r : Module.finrank ℚ (squareSpace G) < 551 := by exact_mod_cast t
  omega

theorem residual_endpoint (h : G.IsSRGWith 99 14 1 2) (e : Module.finrank ℚ (squareSpace G) = 716) :
    (traceDelta (tipFrame G) (2573/4900000))^2 / traceFourth (tipFrame G) +
      diagonalGap G / 52500 + ((prismPairs G).card : ℚ) / 570 < 191/200 := by
  have t : (Module.finrank ℚ (squareSpace G) : ℚ) = 716 := by exact_mod_cast e
  linarith only [t,residual_ceiling h]

lemma subspace_error (B : Module.End ℚ (Matrix V V ℚ)) (U : Submodule ℚ (Matrix V V ℚ))
    (q : ℚ) (p : ∀ X ∈ U, q * entryPair X X ≤ entryPair (B X) (B X)) :
    q * Module.finrank ℚ U ≤ entryNorm B := by
  obtain ⟨Q,hQ,d⟩ := exists_orth_proj U
  have sq : Q ∘ₗ Q = Q := LinearMap.ext fun X => hQ.map_id _ (hQ.map_mem X)
  have f : entryNorm Q = Module.finrank ℚ U := by rw [norm_trace,d,sq,hQ.trace]
  have r : entryNorm (B ∘ₗ Q) ≤ entryNorm B := by
    rw [← norm_dual,dual_comp,d]
    exact (norm_shrinks sq d _).trans_eq (norm_dual _)
  refine le_trans ?_ r
  rw [← f,entryNorm,entryNorm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => p _ (hQ.map_mem _)

noncomputable def markError (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  LinearMap.id - (2573/4900000 : ℚ) • tipFrame G

theorem mark_subspace (h : G.IsSRGWith 99 14 1 2) {U : Submodule ℚ (Matrix V V ℚ)}
    (u : U ≤ markSpace G) (q : ℚ)
    (p : ∀ X ∈ U, q * entryPair X X ≤ entryPair (markError G X) (markError G X)) :
    (Module.finrank ℚ (squareSpace G) : ℚ) + q * Module.finrank ℚ U +
      diagonalGap G / 52500 + ((prismPairs G).card : ℚ) / 570 < 716 + 191/200 := by
  let R := frameRemainder (markSpace G) (tipFrame G) (2573/4900000) 0
  have a : q * Module.finrank ℚ U ≤ entryNorm R := by
    refine subspace_error R U q fun X m => ?_
    have f : R X = markError G X := by
      simp only [R,frameRemainder,zero_smul,add_zero,LinearMap.sub_apply,
        (exists_orth_proj (markSpace G)).choose_spec.1.map_id _ (u m),markError,LinearMap.id_apply]
    rw [f]
    exact p X m
  have t := tip_credit h 0
  have f : traceGain (tipFrame G) (2573/4900000) 0 = 0 := by simp [traceGain]
  rw [frameCredit,f,zero_add] at t
  unfold R at a
  linarith only [a,t]

theorem mark_endpoint (h : G.IsSRGWith 99 14 1 2) (e : Module.finrank ℚ (squareSpace G) = 716)
    {X : Matrix V V ℚ} (u : X ∈ markSpace G) (n : X ≠ 0) :
    entryPair (markError G X) (markError G X) < 191/200 * entryPair X X := by
  by_contra! a
  have s : (ℚ ∙ X) ≤ markSpace G := (Submodule.span_singleton_le_iff_mem _ _).mpr u
  have t := mark_subspace h s (191/200) (by
    intro Y m
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp m
    rw [map_smul,entry_smul,entry_smul_right,entry_smul,entry_smul_right]
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg c)])
  rw [finrank_span_singleton n,e] at t
  norm_num at t
  have b : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  linarith only [t,b,diagonal_gap_nonneg G]

theorem mark_target (h : G.IsSRGWith 99 14 1 2) {U : Submodule ℚ (Matrix V V ℚ)}
    (u : U ≤ markSpace G) (q : ℚ)
    (p : ∀ X ∈ U, q * entryPair X X ≤ entryPair (markError G X) (markError G X))
    (g : 166 ≤ q * Module.finrank ℚ U) : Module.finrank ℚ (squareSpace G) ≤ 550 := by
  have a : (0 : ℚ) ≤ (prismPairs G).card := Nat.cast_nonneg _
  have t : (Module.finrank ℚ (squareSpace G) : ℚ) < 551 := by
    linarith only [g,a,mark_subspace h u q p,diagonal_gap_nonneg G]
  have r : Module.finrank ℚ (squareSpace G) < 551 := by exact_mod_cast t
  omega

end Conway99.Correspondence
