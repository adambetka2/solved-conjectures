module

public import Fusion.Geometry.Stretch

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real

variable {K V k v A Z u s : ℝ} {S : Section} {D : Hardware} {U Y : ℝ → ℝ}

theorem signed_back (hb : D.legFits S K V) (hk : k ∈ Ioc 0 K)
    (ht : S.state S.M A Z) (hu : |u| ≤ S.I) (hs : |s| = 1)
    (hr : D.C.ray D.P.R U Y) (hv : v ∈ Icc 1 V) :
    let B := Magnet.mk k S.M A Z u
    |(1 + S.M ^ 2) * (s * B.backX (s * U v) (Y v)) - U v| ≤
      S.M * D.C.Q + S.dipoleCap + (1 - S.M) * D.legError K V := by
  let B := Magnet.mk k S.M A Z u
  have he : |unbend k (s * U v) (Y v)| ≤ D.legError K V :=
    return_error hk hb.2.2.1 (leg_span hs hr hv)
  have hy : |-S.M * Y v| ≤ S.M * D.C.Q := by
    rw [abs_mul, abs_neg, abs_of_nonneg S.nonneg]
    exact mul_le_mul_of_nonneg_left (D.stretch_range hr hv).2.2 S.nonneg
  have hx : |(1 - S.M) * unbend k (s * U v) (Y v)| ≤ (1 - S.M) * D.legError K V := by
    rw [abs_mul,abs_of_pos (sub_pos.mpr S.small)]
    exact mul_le_mul_of_nonneg_left he (sub_nonneg.mpr S.small.le)
  have hi : (1 + S.M ^ 2) * (s * B.backX (s * U v) (Y v)) - U v =
      s * (-S.M * Y v - B.translation + (1 - S.M) * unbend k (s * U v) (Y v)) := by
    rcases (abs_eq zero_le_one).mp hs with rfl|rfl <;> simp only [B,Magnet.backX] <;> field_simp <;> ring
  change |(1 + S.M ^ 2) * (s * B.backX (s * U v) (Y v)) - U v| ≤ _
  rw [hi,abs_mul,hs,one_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add hy (dipole_bound k ht hu))) hx)

theorem leg_contact (hb : D.legFits S K V) (hk : k ∈ Ioc 0 K)
    (ht : S.state S.M A Z) (hu : |u| ≤ S.I) (hs : |s| = 1)
    (hr : D.C.ray D.P.R U Y) : ∃ v, D.impact V (Magnet.mk k S.M A Z u) s U Y v := by
  let B := Magnet.mk k S.M A Z u
  let f (z : ℝ) := s * B.backX (s * U z) (Y z)
  have hw := hb.2.1.le
  have hh (t : ℝ) (hv : t ∈ Icc 1 V) :
      |(1 + S.M ^ 2) * f t - U t| ≤ S.M * D.C.Q + S.dipoleCap +
        (1 - S.M) * D.legError K V := signed_back hb hk ht hu hs hr hv
  have he := hb.2.2.2.1
  have hd := hb.2.2.2.2.1
  unfold planeDistance at he hd
  have hp : 0 < 1 + S.M ^ 2 := by positivity
  have hl : f 1 < D.C.D := by
    have h := (abs_le.mp (hh 1 ⟨le_rfl,hw⟩)).2
    rw [hr.1] at h
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith
  have hu' : D.C.D ≤ f V := by
    apply le_of_mul_le_mul_left _ hp
    linarith [(abs_le.mp (hh V ⟨hw,le_rfl⟩)).1,(Plate.ray_bounds hr hw).1]
  have hc : ContinuousOn f (Icc 1 V) := by
    intro z hz
    obtain ⟨ha,hb,_⟩ := hr.2.2 z hz.1
    have hx := ha.continuousAt
    have hy := hb.continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold f Magnet.backX unbend
    fun_prop
  have hclosed : IsClosed (Icc 1 V ∩ f ⁻¹' Ici D.C.D) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨v,hmin⟩ := (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast
    ⟨V,⟨hw,le_rfl⟩,hu'⟩
  have hv := hmin.1.1
  have hfv : D.C.D ≤ f v := hmin.1.2
  obtain ⟨w, hw', hfw⟩ := intermediate_value_Icc hv.1
    (hc.mono (Icc_subset_Icc_right hv.2)) (show D.C.D ∈ Icc (f 1) (f v) from ⟨hl.le,hfv⟩)
  have hvw : v ≤ w := hmin.2 ⟨⟨hw'.1,hw'.2.trans hv.2⟩,hfw.ge⟩
  have hvd : f v = D.C.D := (congrArg f (hvw.antisymm hw'.2)).trans hfw
  refine ⟨v,⟨hv.1.lt_of_ne (fun h => hl.ne ((congrArg f h).trans hvd)),hv.2⟩,?_,?_⟩
  · intro r hr'
    have hrv : r ∈ Icc 1 V := ⟨hr'.1,hr'.2.le.trans hv.2⟩
    have ht' : f r < D.C.D := lt_of_not_ge (fun hn => hr'.2.not_ge (hmin.2 ⟨hrv,hn⟩))
    have hh' : -D.C.D < f r := by
      apply lt_of_mul_lt_mul_left _ hp.le
      linarith [D.P.span,(D.stretch_range hr hrv).1,(abs_le.mp (hh r hrv)).1]
    have hi := abs_lt.mpr ⟨hh',ht'⟩
    rw [show |f r| = |B.backX (s * U r) (Y r)| by unfold f; rw [abs_mul,hs,one_mul]] at hi
    exact hi
  · change B.backX (s * U v) (Y v) = _
    rw [← hvd]
    unfold f
    rcases (abs_eq zero_le_one).mp hs with rfl|rfl <;> ring

end Fusion.Geometry.Hardware
