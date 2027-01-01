module

public import Fusion.Transport.Directional

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace CellTest

open Set Filter Topology

variable {S : Cell} {u : Test}

theorem cmp_scale (hu : ContDiff ℝ 2 u) (c : ℝ) : ContDiff ℝ 2 (c • u) :=
  contDiff_const.mul hu

theorem unit_barrier (K : Coefficients S) :
    ∃ w : Test, ContDiff ℝ 2 w ∧ ∀ z : Rect S, 1 ≤ w (point z) ∧ gen K w z ≤ -1 := by
  let k := max 1 ((K.errorRate + 1) / (1 - K.δ))
  have hk : 1 ≤ k := le_max_left _ _
  have kp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hn := (div_le_iff₀ (sub_pos.mpr K.attenuation.2)).mp (le_max_right (1 : ℝ)
    ((K.errorRate + 1) / (1 - K.δ)))
  have hb : 1 ≤ (1 - K.δ) * k - K.errorRate := by unfold k; linarith
  have hd : 1 ≤ k * ((1 - K.δ) * k - K.errorRate) := one_le_mul_of_one_le_of_one_le hk hb
  let f (t : ℝ) := cosh (k * angle S.a t)
  let c := 1 + cosh (k * S.N)
  have hf : ContDiff ℝ 2 f := (contDiff_const.mul (angle_smooth S.a)).cosh
  have ht := tensor_smooth hf (contDiff_const (c := (1 : ℝ)))
  refine ⟨(fun _ => c) + (-1 : ℝ) • tensor f (fun _ => 1),
    contDiff_const.add (cmp_scale ht (-1)), fun z => ⟨?_, ?_⟩⟩
  · have hu : f z.1 ≤ cosh (k * S.N) := by
      rw [show f z.1 = cosh (k * angle S.a z.1) from rfl, cosh_le_cosh, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((angle_bound S.layer (abs_le.mpr z.1.property)).trans (le_abs_self _)) (abs_nonneg _)
    change 1 ≤ 1 + cosh (k * S.N) + -1 * (f z.1 * 1)
    linarith
  · obtain ⟨hr, hq, hh, hv, _⟩ := K.range z
    have hu : |K.applyX (angle S.a) z| ≤ K.errorRate := by
      refine (projected_bound S.layer hq _ _ _).trans ?_
      unfold Coefficients.errorRate
      linarith [div_le_div_of_nonneg_right hv S.layer.le]
    have he : 1 ≤ K.applyX f z :=
      hd.trans (cosh_growth S.layer hr hq kp hu (by linarith))
    rw [gen_add K contDiff_const (cmp_scale ht (-1)), gen_const, gen_scale K ht,
      gen_tensor K hf contDiff_const, Coefficients.operate_x]
    linarith

theorem directional_min {f : ℝ → ℝ} (hf : Continuous f) (h : IsLocalMin f 0) :
    deriv f 0 = 0 ∧ 0 ≤ deriv (deriv f) 0 := by
  refine ⟨h.deriv_eq_zero, le_of_not_gt fun hd => ?_⟩
  have hm := isLocalMax_of_deriv_deriv_neg hd h.deriv_eq_zero hf.continuousAt
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := (hm.and h).mono fun _ ht => le_antisymm ht.1 ht.2
  have h0 := he.deriv.deriv_eq
  simp at h0
  exact hd.ne h0

theorem gen_floor (hu : ContDiff ℝ 2 u) (K : Coefficients S) (z : Rect S)
    (h : IsLocalMin u (point z)) : 0 ≤ gen K u z := by
  have hm (i j : ℝ) : IsLocalMin (along z i j u) 0 := by
    let l (t : ℝ) := (z.1.val + t * i, z.2.val + t * j)
    have hl : Continuous l :=
      (continuous_const.add (continuous_id.mul continuous_const)).prodMk
        (continuous_const.add (continuous_id.mul continuous_const))
    rw [show point z = l 0 by simp [l, point]] at h
    exact h.comp_continuous hl.continuousAt
  have he (i j : ℝ) := directional_min (along_smooth hu z i j).continuous (hm i j)
  have hr : 0 ≤ K.weight z := (sub_nonneg.mpr K.attenuation.2.le).trans (K.range z).1
  simp only [gen, (he 1 0).1, (he 0 1).1, mul_zero, add_zero]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (he 1 0).2 (he 0 1).2))
    (mul_nonneg hr (he _ _).2)

def edgeFloor (S : Cell) (u : Test) : Prop :=
  (∀ y : Segment S.Q, 0 ≤ u (S.R, y) ∧ 0 ≤ u (-S.R, y)) ∧
  (∀ x : Segment S.R, 0 ≤ u (x, S.Q) ∧ 0 ≤ u (x, -S.Q))

structure HeatLaw (S : Cell) where
  sample : ℝ → ℝ × ℝ
  regular : Continuous sample
  visible : ∀ x, |x-S.d| ≤ S.w+S.b → |(sample x).1| ≤ S.R ∧ |(sample x).2| ≤ S.Q
  run : Test → Rect S → ℝ
  adds : ∀ {f g : Test}, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    ∀ z, run (f+g) z = run f z + run g z
  scales : ∀ {f : Test}, ContDiff ℝ 2 f → ∀ (c : ℝ) z, run (c • f) z = c * run f z
  zero : ∀ z, run (fun _ => 0) z = 0
  floor : ∀ {f : Test}, ContDiff ℝ 2 f → ∀ z, IsLocalMin f (point z) → 0 ≤ run f z
  barrier : ∃ w : Test, ContDiff ℝ 2 w ∧ ∀ z : Rect S, 1 ≤ w (point z) ∧ run w z ≤ -1

def affineLaw (K : Coefficients S) : HeatLaw S where
  sample x := (x,S.sourceY x)
  regular := continuous_id.prodMk S.source_continuous
  visible := fun _ hx =>
    ⟨(S.source_bounds hx).1.trans S.insideX, (S.source_bounds hx).2.trans S.insideY⟩
  run := gen K
  adds := gen_add K
  scales := gen_scale K
  zero := gen_const K 0
  floor := fun hf => gen_floor hf K
  barrier := unit_barrier K

def HeatLaw.intake (K : HeatLaw S) (u : Test) : ℝ := S.incident fun x => u (K.sample x)

variable {K : HeatLaw S}

private theorem strict_floor (hu : ContDiff ℝ 2 u) (hb : edgeFloor S u)
    (hg : ∀ z, K.run u z < 0) (t : Rect S) : 0 ≤ u (point t) := by
  let s := Icc (-S.R) S.R ×ˢ Icc (-S.Q) S.Q
  have ht : point t ∈ s := ⟨t.1.property, t.2.property⟩
  obtain ⟨⟨x,y⟩, ⟨⟨hx, hx'⟩, hy, hy'⟩, h⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨_, ht⟩ hu.continuous.continuousOn
  apply le_trans _ (h ht)
  let z : Rect S := (⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩)
  rcases hx.eq_or_lt with he | hxl
  · rw [show x = -S.R from he.symm]
    exact (hb.1 z.2).2
  rcases hx'.eq_or_lt with he | hxr
  · rw [show x = S.R from he]
    exact (hb.1 z.2).1
  rcases hy.eq_or_lt with he | hyl
  · rw [show y = -S.Q from he.symm]
    exact (hb.2 z.1).2
  rcases hy'.eq_or_lt with he | hyr
  · rw [show y = S.Q from he]
    exact (hb.2 z.1).1
  exact (not_lt_of_ge (K.floor hu z (h.isLocalMin
    (prod_mem_nhds (Icc_mem_nhds hxl hxr) (Icc_mem_nhds hyl hyr)))) (hg z)).elim

theorem box_floor (hu : ContDiff ℝ 2 u) (hb : edgeFloor S u)
    (hg : ∀ z, K.run u z ≤ 0) (z : Rect S) : 0 ≤ u (point z) := by
  by_contra! h
  obtain ⟨w, hw, hw'⟩ := K.barrier
  obtain ⟨c, hc, hc'⟩ := exists_pos_mul_lt (neg_pos.mpr h) (w (point z))
  have floor (a b : ℝ) (ha : |a| ≤ S.R) (hb' : |b| ≤ S.Q) (hu' : 0 ≤ u (a,b)) :
      0 ≤ (u + c • w) (a,b) :=
    add_nonneg hu' (mul_nonneg hc.le (zero_le_one.trans
      (hw' (⟨a, abs_le.mp ha⟩, ⟨b, abs_le.mp hb'⟩)).1))
  have hp : edgeFloor S (u + c • w) := by
    have hr := abs_of_pos S.span
    have hq := abs_of_pos S.depth
    exact ⟨fun y => ⟨floor _ _ hr.le (abs_le.mpr y.property) (hb.1 y).1,
      floor _ _ (by rw [abs_neg, hr]) (abs_le.mpr y.property) (hb.1 y).2⟩,
      fun t => ⟨floor _ _ (abs_le.mpr t.property) hq.le (hb.2 t).1,
      floor _ _ (abs_le.mpr t.property) (by rw [abs_neg, hq]) (hb.2 t).2⟩⟩
  have hn (t : Rect S) : K.run (u + c • w) t < 0 := by
    rw [K.adds hu (cmp_scale hw c), K.scales hw]
    exact add_neg_of_nonpos_of_neg (hg t)
      (mul_neg_of_pos_of_neg hc ((hw' t).2.trans_lt (by norm_num)))
  have hh : 0 ≤ u (point z) + c * w (point z) := strict_floor (K := K) (hu.add (cmp_scale hw c)) hp hn z
  linarith

theorem input_floor (hu : ContDiff ℝ 2 u) (hb : edgeFloor S u)
    (hg : ∀ z, K.run u z ≤ 0) : 0 ≤ K.intake u := by
  apply S.incident_floor (hu.continuous.comp K.regular)
  intro x hx
  obtain ⟨h₁, h₂⟩ := K.visible x hx
  let z : Rect S := (⟨(K.sample x).1, abs_le.mp h₁⟩,
    ⟨(K.sample x).2, abs_le.mp h₂⟩)
  change 0 ≤ u (point z)
  exact box_floor hu hb hg z

end CellTest

end Fusion.Transport
