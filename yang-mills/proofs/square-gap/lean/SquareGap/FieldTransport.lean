module

public import MassGap.WeakCoupling.LoopActionGap
public import StrongCouplingGap.SU2W1Lipschitz

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist IsChordalLip1)
open YMMassGap.NonabelianRigidity
open YMMassGap.WeakCoupling.LoopAction (chord_self chord_nonneg continuous_chord chord_mul_left chord_mul_right)
open Results.YMLiteral4DSU2

namespace Results.YMSquareBound

def cap (k : ℝ) : ℝ := 1 / (1 + √(9 + k ^ 2))

lemma cap_pos (k : ℝ) : 0 < cap k := by unfold cap; positivity

lemma cap_zero : cap 0 = 1 / 4 := by
  unfold cap
  rw [show (9 : ℝ) + 0 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

lemma cap_anti {k l : ℝ} (hk : 0 ≤ k) (h : k ≤ l) : cap l ≤ cap k := by
  unfold cap
  refine one_div_le_one_div_of_le (by positivity) ?_
  have := Real.sqrt_le_sqrt (by nlinarith : 9 + k ^ 2 ≤ 9 + l ^ 2)
  linarith

lemma perp_le_cap {k : ℝ} (hk : 0 < k) : su2CPerp k ≤ cap k := by
  rw [su2CPerp_eq_meanCos_div hk, div_le_iff₀ hk]
  refine (su2MeanCos_enclosure hk).2.trans (le_of_eq ?_)
  unfold cap; ring

lemma expect_center (V W : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : Continuous f) :
    su2Expect V (fun u => (f u - su2Expect V f) * (qdot u.1 W - su2Expect V fun v => qdot v.1 W)) =
      su2Expect V fun u => f u * (qdot u.1 W - su2Expect V fun v => qdot v.1 W) := by
  set m := su2Expect V fun v => qdot v.1 W
  have cq : Continuous fun u : SU2 => qdot u.1 W - m := (continuous_qdot_su2 W).sub continuous_const
  have zero : su2Expect V (fun u => qdot u.1 W - m) = 0 := by
    rw [su2Expect_sub_cont V _ _ (continuous_qdot_su2 W) continuous_const, su2Expect_const_all, sub_self]
  have e : (fun u : SU2 => (f u - su2Expect V f) * (qdot u.1 W - m)) =
      fun u => f u * (qdot u.1 W - m) - su2Expect V f * (qdot u.1 W - m) := funext fun u => sub_mul _ _ _
  rw [e, su2Expect_sub_cont V (fun u => f u * (qdot u.1 W - m)) (fun u => su2Expect V f * (qdot u.1 W - m))
    (hf.mul cq) (continuous_const.mul cq), su2Expect_const_mul_all, zero, mul_zero, sub_zero]

lemma lip_continuous {f : SU2 → ℝ} {c : ℝ} (hf : ∀ u w : SU2, |f u - f w| ≤ c * su2ChordDist u w) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro u
  have cont : Continuous fun w => c * su2ChordDist u w := continuous_const.mul (continuous_chord u)
  have h : Tendsto (fun w => c * su2ChordDist u w) (𝓝 u) (𝓝 0) := by
    simpa only [chord_self, mul_zero] using cont.tendsto u
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun w => ?_) h)
  rw [Real.norm_eq_abs, abs_sub_comm]; exact hf u w

lemma exists_angle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ∃ t : ℝ, Real.cos t = x ∧ Real.sin t = y := by
  have h1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have h2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hs : √(1 - x ^ 2) = |y| := by rw [show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 y with hy | hy
  · exact ⟨Real.arccos x, Real.cos_arccos h1 h2, by rw [Real.sin_arccos, hs, abs_of_nonneg hy]⟩
  · refine ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos h1 h2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, hs, abs_of_nonpos hy, neg_neg]

lemma align (W : Fin 4 → ℝ) : ∃ (q : SU2) (w : ℝ), W 0 ^ 2 + w ^ 2 = qnormSq W ∧
    ∀ u : SU2, qdot (q * u * q⁻¹).1 W = u.1 0 * W 0 + u.1 1 * w := by
  set w := √(W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2)
  have hw : w ^ 2 = W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hn : W 0 ^ 2 + w ^ 2 = qnormSq W := by rw [hw]; unfold qnormSq qdot; ring
  rcases (Real.sqrt_nonneg (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2)).eq_or_lt with h0 | h0
  · have hz : w = 0 := h0.symm
    rw [hz] at hw
    have z1 : W 1 = 0 := by nlinarith [sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
    have z2 : W 2 = 0 := by nlinarith [sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
    have z3 : W 3 = 0 := by nlinarith [sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3)]
    refine ⟨1, w, hn, fun u => ?_⟩
    rw [hz, one_mul, inv_one, mul_one]
    unfold qdot; rw [z1, z2, z3]; ring
  · have wp : 0 < w := h0
    have unit : (W 1 / w) ^ 2 + (W 2 / w) ^ 2 + (W 3 / w) ^ 2 = 1 := by
      field_simp; linarith
    obtain ⟨q, hq⟩ := exists_qconj_e1_eq unit
    refine ⟨q, w, hn, fun u => ?_⟩
    have e : (q * u * q⁻¹).1 = qconjCLM q u.1 := rfl
    have dir : qdot (qconjCLM q u.1) ![0, W 1 / w, W 2 / w, W 3 / w] = u.1 1 := by
      rw [← hq, qconjCLM_qdot]; unfold qdot; simp
    have zero : qconjCLM q u.1 0 = u.1 0 := qconjCLM_coord0 q u.1
    rw [e]
    have split : qdot (qconjCLM q u.1) W = qconjCLM q u.1 0 * W 0 +
        w * qdot (qconjCLM q u.1) ![0, W 1 / w, W 2 / w, W 3 / w] := by
      unfold qdot; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp; ring
    rw [split, dir, zero]; ring

theorem cov_le_cap (V W : Fin 4 → ℝ) {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect V (fun u => (f u - su2Expect V f) * (qdot u.1 W - su2Expect V fun v => qdot v.1 W))| ≤
      cap (√(qnormSq V)) * √(qnormSq W) := by
  have cf : Continuous f := lip_continuous (c := 1) fun u w => by rw [one_mul]; exact hf u w
  set k := √(qnormSq V)
  rcases (Real.sqrt_nonneg (qnormSq V)).eq_or_lt with h0 | h0
  · have : k = 0 := h0.symm
    rw [this, cap_zero]
    exact FrontierVerified.su2_boltzmann_cov_le_quarter V W hf
  have kp : 0 < k := h0
  have k2 : k ^ 2 = qnormSq V := Real.sq_sqrt (qnormSq_nonneg V)
  rcases (qnormSq_nonneg W).eq_or_lt with w0 | w0
  · have hz : W = 0 := by
      have e : W 0 * W 0 + W 1 * W 1 + W 2 * W 2 + W 3 * W 3 = 0 := w0.symm
      funext j
      fin_cases j <;> simp <;> nlinarith [mul_self_nonneg (W 0), mul_self_nonneg (W 1), mul_self_nonneg (W 2),
        mul_self_nonneg (W 3)]
    have hq : ∀ u : SU2, qdot u.1 W = 0 := fun u => by rw [hz]; unfold qdot; simp
    simp_rw [hq, su2Expect_const_all, sub_self, mul_zero, su2Expect_const_all, abs_zero]
    exact mul_nonneg (cap_pos _).le (Real.sqrt_nonneg _)
  let a : SU2 := ⟨fun j => V j / k, by
    have : V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 = k ^ 2 := by rw [k2]; unfold qnormSq qdot; ring
    field_simp; linarith⟩
  have hV : V = fun j => k * a.1 j := funext fun j => by simp only [a]; field_simp
  set X := SU2.qmul W (SU2.qconj a.1)
  have hX : ∀ u : SU2, qdot (u * a).1 W = qdot u.1 X := fun u => by
    change qdot (SU2.qmul u.1 a.1) W = qdot u.1 (SU2.qmul W (SU2.qconj a.1))
    unfold qdot SU2.qmul SU2.qconj; ring
  have nX : qnormSq X = qnormSq W := qmulRightCLM_normSq a⁻¹ W
  obtain ⟨q, w, nw, hq⟩ := align X
  set n := √(qnormSq W)
  have np : 0 < n := Real.sqrt_pos.mpr w0
  have n2 : n ^ 2 = qnormSq W := Real.sq_sqrt w0.le
  obtain ⟨t, ct, st⟩ := exists_angle (x := X 0 / n) (y := w / n) (by
    rw [div_pow, div_pow, ← add_div, nw, nX, n2]; exact div_self w0.ne')
  have move : ∀ F : SU2 → ℝ, su2Expect V F =
      su2Expect (fun j => k * e0Vec j) fun u => F (q * u * q⁻¹ * a) := fun F => by
    have weight : ∀ u : SU2, qdot (q * u * q⁻¹ * a).1 V = qdot u.1 fun j => k * e0Vec j := fun u => by
      have h1 : qdot (q * u * q⁻¹ * a).1 V = k * qdot (q * u * q⁻¹ * a).1 a.1 := by
        rw [hV]; unfold qdot; ring
      have h2 : qdot (q * u * q⁻¹ * a).1 a.1 = (q * u * q⁻¹).1 0 := by
        rw [qdot_su2_eq_normTrace_mul_inv, mul_inv_cancel_right]; rfl
      have h3 : (q * u * q⁻¹).1 0 = u.1 0 := qconjCLM_coord0 q u.1
      rw [h1, h2, h3, qdot_e0_mul]
    have shift : ∀ G : SU2 → ℝ, ∫ u : SU2, G (q * u * q⁻¹ * a) ∂su2Haar = ∫ u : SU2, G u ∂su2Haar := fun G => by
      have h1 := integral_su2Haar_mul_left q fun u => G (u * (q⁻¹ * a))
      have h2 := integral_su2Haar_mul_right (q⁻¹ * a) G
      rw [← h2, ← h1]
      exact integral_congr_ae (Eventually.of_forall fun u => by simp only [mul_assoc])
    unfold su2Expect su2Z
    rw [← shift fun u => F u * Real.exp (qdot u.1 V), ← shift fun u => Real.exp (qdot u.1 V)]
    simp_rw [weight]
  have dir : ∀ u : SU2, qdot (q * u * q⁻¹ * a).1 W = n * (u.1 0 * Real.cos t + u.1 1 * Real.sin t) := fun u => by
    rw [hX, hq, ct, st]; field_simp
  have mean : (su2Expect V fun v => qdot v.1 W) = n * (su2MeanCos k * Real.cos t) := by
    rw [move]
    simp_rw [dir]
    rw [su2Expect_const_mul_all]
    congr 1
    have c0 : Continuous fun u : SU2 => u.1 0 := continuous_su2_coord 0
    have c1 : Continuous fun u : SU2 => u.1 1 := continuous_su2_coord 1
    rw [su2Expect_add_cont _ (fun u : SU2 => u.1 0 * Real.cos t) (fun u : SU2 => u.1 1 * Real.sin t)
      (c0.mul continuous_const) (c1.mul continuous_const)]
    have e0 : (fun u : SU2 => u.1 0 * Real.cos t) = fun u => Real.cos t * u.1 0 := funext fun u => mul_comm _ _
    have e1 : (fun u : SU2 => u.1 1 * Real.sin t) = fun u => Real.sin t * u.1 1 := funext fun u => mul_comm _ _
    have z1 : su2Expect (fun j => k * e0Vec j) (fun u => u.1 1) = 0 := by
      have flip : su2Expect (fun j => k * e0Vec j) (fun u => u.1 1) =
          -su2Expect (fun j => k * e0Vec j) (fun u => u.1 1) := by
        have h1 := integral_su2Haar_inv fun u : SU2 => u.1 1 * Real.exp (qdot u.1 fun j => k * e0Vec j)
        have h2 : (fun u : SU2 => (u⁻¹).1 1 * Real.exp (qdot (u⁻¹).1 fun j => k * e0Vec j)) =
            fun u => -(u.1 1 * Real.exp (qdot u.1 fun j => k * e0Vec j)) := funext fun u => by
          have i0 : (u⁻¹).1 0 = u.1 0 := rfl
          have i1 : (u⁻¹).1 1 = -u.1 1 := rfl
          rw [qdot_e0_mul, qdot_e0_mul, i0, i1]; ring
        rw [h2, integral_neg] at h1
        unfold su2Expect
        rw [← neg_div, h1]
      linarith
    rw [e0, e1, su2Expect_const_mul_all, su2Expect_const_mul_all, z1, mul_zero, add_zero, ← su2Mean_eq_su2MeanCos]
    unfold su2Mean; ring
  rw [expect_center V W cf, mean, move]
  simp_rw [dir]
  have e : (fun u : SU2 => f (q * u * q⁻¹ * a) * (n * (u.1 0 * Real.cos t + u.1 1 * Real.sin t) -
      n * (su2MeanCos k * Real.cos t))) = fun u => n * (f (q * u * q⁻¹ * a) *
        ((u.1 0 - su2MeanCos k) * Real.cos t + u.1 1 * Real.sin t)) := funext fun u => by ring
  rw [e, su2Expect_const_mul_all, abs_mul, abs_of_pos np, mul_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (perp_le_cap kp)) np.le
  refine FrontierVerified.canonical_lip1_cov_le_quarter kp t (f := fun u => f (q * u * q⁻¹ * a)) fun u v => ?_
  have := hf (q * u * q⁻¹ * a) (q * v * q⁻¹ * a)
  rwa [chord_mul_right, chord_mul_right, chord_mul_left] at this

theorem transport {V X : Fin 4 → ℝ} {k c : ℝ} (hk : 0 ≤ k)
    (away : ∀ t ∈ Icc (0 : ℝ) 1, k ≤ √(qnormSq fun j => V j + t * (X - V) j)) {f : SU2 → ℝ} (hc : 0 ≤ c)
    (hf : ∀ u w : SU2, |f u - f w| ≤ c * su2ChordDist u w) :
    |su2Expect X f - su2Expect V f| ≤ cap k * c * √(qnormSq (X - V)) := by
  rcases hc.eq_or_lt with rfl | hc
  · have const : f = fun _ => f 1 := funext fun u => by
      have := hf u 1
      rw [zero_mul] at this
      linarith [abs_nonpos_iff.mp this]
    rw [const, su2Expect_const_all, su2Expect_const_all, sub_self, abs_zero, mul_zero, zero_mul]
  have cf : Continuous f := lip_continuous hf
  set g : SU2 → ℝ := fun u => c⁻¹ * f u
  have cg : Continuous g := continuous_const.mul cf
  have hg : IsChordalLip1 g := fun u w => by
    simp only [g]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
    exact hf u w
  set W := X - V
  have bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖su2Expect (fun j => V j + t * W j) (fun u =>
      (g u - su2Expect (fun j => V j + t * W j) g) *
        (qdot u.1 W - su2Expect (fun j => V j + t * W j) fun u => qdot u.1 W))‖ ≤ cap k * √(qnormSq W) :=
    fun t ht => (cov_le_cap _ W hg).trans
      (mul_le_mul_of_nonneg_right (cap_anti hk (away t ht)) (Real.sqrt_nonneg _))
  have mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hasDerivAt_su2Expect_line_all V W cg t).hasDerivWithinAt) bound (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have e1 : (fun j => V j + (1 : ℝ) * W j) = X := funext fun j => by simp [W]
  have e0 : (fun j => V j + (0 : ℝ) * W j) = V := funext fun j => by simp
  beta_reduce at mvt
  rw [e1, e0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at mvt
  have scale : ∀ Y : Fin 4 → ℝ, su2Expect Y f = c * su2Expect Y g := fun Y => by
    rw [← su2Expect_const_mul_all]
    congr 1; funext u; simp only [g]; field_simp
  rw [scale, scale, ← mul_sub, abs_mul, abs_of_pos hc]
  calc c * |su2Expect X g - su2Expect V g| ≤ c * (cap k * √(qnormSq W)) := mul_le_mul_of_nonneg_left mvt hc.le
    _ = _ := by ring

end Results.YMSquareBound
