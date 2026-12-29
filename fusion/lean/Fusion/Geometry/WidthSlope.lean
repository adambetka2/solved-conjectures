module

public import Fusion.Geometry.EdgeSwitch

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Mount

open Set Real Transport Island

variable {A : Mount} {j J K r a b x y z u v t h s : ℝ}

theorem price_shifted (hu : u ∈ settings J r) (hx : x ∈ A.raw)
    (hv : v ∈ settings J r) (hy : y ∈ A.raw) (he : A.mark u x = A.upper r J)
    (hg : A.mark v y = A.lower r J) (K : ℝ) :
    A.fixedWidth r J+(K-J)*(v+A.n*y-(u+A.n*x))/2 ≤ A.fixedWidth r K := by
  have hh (t : ℝ) (ht : t ∈ settings J r) : t+(K-J) ∈ settings K r :=
    ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  refine le_trans (le_of_eq ?_) (width_witness (hh u hu) hx (hh v hv) hy)
  rw [fixedWidth,← he,← hg]
  unfold mark
  ring

theorem high_strict (hr : 0 ≤ r) (hu : u ∈ settings J r) (hx : x ∈ A.raw)
    (he : A.mark u x = A.upper r J) (hg : A.mark (J+r) A.W = A.lower r J) :
    u+A.n*x < J+r+A.L := by
  have hb := scale_mem hx
  by_contra! h
  have hh : u = J+r := by linarith only [hu.2,h,hb.2]
  have hi : x = A.W := by
    apply (mul_left_cancel₀ A.pitch_pos.ne')
    change A.n*x = A.L
    linarith only [h,hh,hb.2]
  rw [hh,hi,hg] at he
  have hz := (A.width_pos_read hr J).trans_le (A.shared_ge hr J)
  rw [fixedWidth,he,sub_self] at hz
  exact lt_irrefl _ hz

theorem low_strict (hr : 0 ≤ r) (hu : u ∈ settings J r) (hx : x ∈ A.raw)
    (he : A.mark u x = A.upper r J) (hg : A.mark (J-r) (-A.W) = A.lower r J) :
    J-r-A.L < u+A.n*x := by
  have hb := scale_mem hx
  by_contra! h
  have hh : u = J-r := by linarith only [hu.1,h,hb.1]
  have hi : x = -A.W := by
    apply (mul_left_cancel₀ A.pitch_pos.ne')
    rw [mul_neg]
    change A.n*x = -A.L
    linarith only [h,hh,hb.1]
  rw [hh,hi,hg] at he
  have hz := (A.width_pos_read hr J).trans_le (A.shared_ge hr J)
  rw [fixedWidth,he,sub_self] at hz
  exact lt_irrefl _ hz

theorem below_curve (hr : 0 ≤ r) (hj : J ≤ A.switch r) (hl : J ≤ A.L)
    (hk : K < J) : A.fixedWidth r J < A.fixedWidth r K := by
  obtain ⟨x,hx,u,hu,he⟩ := A.high_exists hr J
  have hg := first_contact hr hj hl
  have hs := low_strict hr hu hx he hg
  have hw := price_shifted hu hx (first_setting hr J) A.start_mem he hg K
  rw [mul_neg,← L] at hw
  linarith only [hw,mul_pos (sub_pos.mpr hk) (sub_pos.mpr hs)]

theorem above_curve (hr : 0 ≤ r) (hj : A.switch r ≤ J) (hk : J < K) :
    A.fixedWidth r J < A.fixedWidth r K := by
  obtain ⟨x,hx,u,hu,he⟩ := A.high_exists hr J
  have hg := last_contact hr hj
  have hs := high_strict hr hu hx he hg
  have hw := price_shifted hu hx (last_setting hr J) A.end_mem he hg K
  rw [← L] at hw
  linarith only [hw,mul_pos (sub_pos.mpr hk) (sub_pos.mpr hs)]

theorem interior_low (hr : 0 ≤ r) (hj : J ≤ A.switch r) (hl : A.L ≤ J)
    (hn : r < A.L) (hk : K < J) : A.fixedWidth r J < A.fixedWidth r K := by
  obtain ⟨x,hx,u,hu,he⟩ := A.high_exists hr J
  have hg := middle_contact hr hj hl
  have hw := price_shifted hu hx (last_setting hr J) A.start_mem he hg K
  rw [mul_neg,← L] at hw
  have hs : J+r-A.L < u+A.n*x := by
    by_contra! h
    have hc := A.shift_range hr (hl.trans hj)
    have hp := flattening hx (show u+A.n*x ≤ A.secant-A.L by linarith only [hc,hj,h])
    have hd : x < A.W := lt_of_le_of_ne hx.2 (fun ht => by
      rw [ht,← L] at h
      linarith only [hu.1,h,hn])
    obtain ⟨y,hy,hy'⟩ := climb hx hd hp
    exact hy'.not_ge ((no_brighter hu hy).trans_eq he.symm)
  linarith only [hw,mul_pos (sub_pos.mpr hk) (sub_pos.mpr hs)]

theorem interior_high (hr : 0 ≤ r) (hj : J ≤ A.switch r) (hl : A.L ≤ J)
    (hn : A.L < r) (hk : J < K) : A.fixedWidth r J < A.fixedWidth r K := by
  obtain ⟨x,hx,he⟩ := (A.max_motion r J).1
  let u := clip (J-r) (J+r) (-(A.n*x))
  have hu : u ∈ settings J r := clip_mem (by linarith only [hr]) _
  have hg := middle_contact hr hj hl
  have hw := price_shifted hu hx (last_setting hr J) A.start_mem he hg K
  rw [mul_neg,← L] at hw
  have hs : u+A.n*x < J+r-A.L := by
    unfold u clip
    rw [← lt_sub_iff_add_lt]
    refine lt_of_le_of_lt (min_le_right _ _) (max_lt ?_ ?_)
    · linarith only [(scale_mem hx).2,hn]
    linarith only [hl,hn,A.span_pos]
  linarith only [hw,mul_pos (sub_pos.mpr hk) (sub_pos.mpr hs)]

theorem whole_plateau (hr : 0 ≤ r) (hj : J ≤ A.switch r) (hl : A.L ≤ J)
    (hn : r = A.L) (K : ℝ) : A.fixedWidth r J ≤ A.fixedWidth r K := by
  have hg := middle_contact hr hj hl
  have hc := A.shift_range hr (hl.trans hj)
  obtain ⟨x,hx,he⟩ := (A.max_motion r J).1
  let u := clip (J-r) (J+r) (-(A.n*x))
  have hu : u ∈ settings J r := clip_mem (by linarith only [hr]) _
  have hw := price_shifted hu hx (last_setting hr J) A.start_mem he hg K
  rw [mul_neg,← L] at hw
  have hs : u+A.n*x ≤ J+r-A.L := by
    unfold u clip
    rw [← le_sub_iff_add_le]
    refine le_trans (min_le_right _ _) (max_le ?_ ?_)
    · linarith only [(scale_mem hx).2,hn]
    linarith only [hl,hn,A.span_pos]
  have hp := flattening hx (show u+A.n*x ≤ A.secant-A.L by linarith only [hc,hj,hs])
  have ht : x = A.W := by
    by_contra ht
    obtain ⟨y,hy,hy'⟩ := climb hx (lt_of_le_of_ne hx.2 ht) hp
    exact hy'.not_ge ((no_brighter hu hy).trans_eq he.symm)
  have hz : u+A.n*x = J+r-A.L := by
    rw [ht,← L] at hs ⊢
    linarith only [hu.1,hs,hn]
  rw [hz] at hw
  linarith only [hw]

end Fusion.Geometry.Mount
