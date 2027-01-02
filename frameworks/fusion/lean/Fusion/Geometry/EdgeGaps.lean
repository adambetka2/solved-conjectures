module

public import Fusion.Geometry.FeedCurve

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Mount

open Set Real Transport Island

variable {A : Mount} {j J K r a b x y z u v t h s : ℝ}

theorem at_top (A : Mount) (j : ℝ) :
    IsGreatest (A.mark j '' A.raw) (A.top j) := by
  have hc : Continuous (A.mark j) := by unfold mark arc; fun_prop
  obtain ⟨x,hx,he⟩ := isCompact_Icc.exists_isMaxOn (show A.raw.Nonempty from
    ⟨0,A.center_mem⟩) hc.continuousOn
  have hm : IsGreatest (A.mark j '' A.raw) (A.mark j x) :=
    ⟨mem_image_of_mem _ hx,by
      rintro _ ⟨y,hy,rfl⟩
      exact isMaxOn_iff.mp he y hy⟩
  rwa [top,hm.csSup_eq]

theorem below (hx : x ∈ A.raw) (j : ℝ) : A.mark j x ≤ A.top j :=
  (A.at_top j).2 (mem_image_of_mem _ hx)

theorem left_price (hx : x ∈ A.raw) (j : ℝ) :
    A.mark j x - A.mark j (-A.W) ≤ A.leftGap j :=
  sub_le_sub (below hx j) le_rfl

theorem right_price (hx : x ∈ A.raw) (j : ℝ) :
    A.mark j x - A.mark j A.W ≤ A.rightGap j :=
  sub_le_sub (below hx j) le_rfl

theorem price_shift (A : Mount) (j u x y : ℝ) :
    A.mark j x-A.mark j y = A.mark u x-A.mark u y+(u-j)*(A.n*x-A.n*y)/2 := by
  unfold mark
  ring

theorem compare_left (A : Mount) (hu : j ≤ u) :
    A.leftGap u ≤ A.leftGap j ∧ A.leftGap j-A.leftGap u ≤ A.L*(u-j) := by
  obtain ⟨x,hx,he⟩ := (A.at_top u).1
  obtain ⟨y,hy,hg⟩ := (A.at_top j).1
  have hx' := left_price hx j
  have hy' := left_price hy u
  rw [price_shift A j u,he,mul_neg] at hx'
  rw [price_shift A u j,hg,mul_neg] at hy'
  have hl := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (scale_mem hx).1)
  have hr := mul_le_mul_of_nonneg_left (scale_mem hy).2 (sub_nonneg.mpr hu)
  unfold leftGap L at *
  constructor <;> linarith only [hx',hy',hl,hr]

theorem compare_right (A : Mount) (hu : j ≤ u) :
    A.rightGap j ≤ A.rightGap u ∧ A.rightGap u-A.rightGap j ≤ A.L*(u-j) := by
  obtain ⟨x,hx,he⟩ := (A.at_top j).1
  obtain ⟨y,hy,hg⟩ := (A.at_top u).1
  have hx' := right_price hx u
  have hy' := right_price hy j
  rw [price_shift A u j,he] at hx'
  rw [price_shift A j u,hg] at hy'
  have hl := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (scale_mem hx).2)
  have hr := mul_le_mul_of_nonneg_left (scale_mem hy).1 (sub_nonneg.mpr hu)
  unfold rightGap L at *
  constructor <;> linarith only [hx',hy',hl,hr]

theorem left_strict (hu : j < u) (hh : 0 < A.leftGap u) : A.leftGap u < A.leftGap j := by
  obtain ⟨x,hx,he⟩ := (A.at_top u).1
  have hb : -A.W < x := lt_of_le_of_ne hx.1 (by
    rintro rfl'
    rw [← rfl'] at he
    exact (sub_pos.mp hh).ne he)
  have hz := left_price hx j
  rw [price_shift A j u,he] at hz
  have hl := mul_pos (sub_pos.mpr hu) (sub_pos.mpr (mul_lt_mul_of_pos_left hb A.pitch_pos))
  unfold leftGap at hz ⊢
  linarith only [hl,hz]

theorem right_strict (hu : j < u) (hh : 0 < A.rightGap j) : A.rightGap j < A.rightGap u := by
  obtain ⟨x,hx,he⟩ := (A.at_top j).1
  have hb : x < A.W := lt_of_le_of_ne hx.2 (by
    intro ht
    rw [ht] at he
    exact (sub_pos.mp hh).ne he)
  have hz := right_price hx u
  rw [price_shift A u j,he] at hz
  have hl := mul_pos (sub_pos.mpr hu) (sub_pos.mpr (mul_lt_mul_of_pos_left hb A.pitch_pos))
  unfold rightGap at hz ⊢
  linarith only [hl,hz]

theorem left_continuous (A : Mount) : Continuous A.leftGap := by
  suffices hh : LipschitzWith A.L.toNNReal A.leftGap from hh.continuous
  refine lipschitzWith_iff_dist_le_mul.mpr ?_
  intro x y
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ A.span_pos.le]
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (A.compare_left h).1),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact (A.compare_left h).2
  rw [abs_of_nonpos (sub_nonpos.mpr (A.compare_left h).1),neg_sub,abs_of_nonneg (sub_nonneg.mpr h)]
  exact (A.compare_left h).2

theorem right_continuous (A : Mount) : Continuous A.rightGap := by
  suffices hh : LipschitzWith A.L.toNNReal A.rightGap from hh.continuous
  refine lipschitzWith_iff_dist_le_mul.mpr ?_
  intro x y
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ A.span_pos.le]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (A.compare_right h).1),neg_sub,abs_of_nonpos
      (sub_nonpos.mpr h),neg_sub]
    exact (A.compare_right h).2
  rw [abs_of_nonneg (sub_nonneg.mpr (A.compare_right h).1),abs_of_nonneg (sub_nonneg.mpr h)]
  exact (A.compare_right h).2

theorem equal_gap (A : Mount) : A.leftGap A.secant = A.rightGap A.secant := by
  have hh := A.chord A.secant
  rw [sub_self,mul_zero] at hh
  rw [leftGap,rightGap,sub_eq_zero.mp hh]

theorem balance_exists (A : Mount) (hr : 0 ≤ r) :
    ∃ j, A.balance r j ∧ |j-A.secant| ≤ r := by
  let f := fun j => A.leftGap (j-r)-A.rightGap (j+r)
  have hc : Continuous f :=
    (A.left_continuous.comp (continuous_id.sub continuous_const)).sub
      (A.right_continuous.comp (continuous_id.add continuous_const))
  have hl : f (A.secant+r) ≤ 0 := by
    unfold f
    rw [add_sub_cancel_right,A.equal_gap]
    exact sub_nonpos.mpr (A.compare_right (by linarith)).1
  have hu : 0 ≤ f (A.secant-r) := by
    unfold f
    rw [sub_add_cancel,← A.equal_gap]
    exact sub_nonneg.mpr (A.compare_left (by linarith)).1
  obtain ⟨j,hj,h⟩ := intermediate_value_Icc' (show A.secant-r ≤ A.secant+r by linarith)
    hc.continuousOn ⟨hl,hu⟩
  exact ⟨j,sub_eq_zero.mp h,abs_le.mpr ⟨by linarith [hj.1],by linarith [hj.2]⟩⟩

end Fusion.Geometry.Mount
