module

public import Fusion.Geometry.Corners
public import Fusion.Geometry.Height

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Access

open Set Filter Topology

variable {B : Access} {S : Section} {u v t m k : ℝ}

theorem cutoff_bounds (B : Access) (S : Section) : B.cutoff S ∈ Icc 0 S.M :=
  (Set.projIcc 0 S.M S.nonneg _).property

theorem cutoff_high (hr : B.cutoff S < S.M) :
    4 * B.N ≤ (S.L - S.T) * S.M + (S.L + S.T) * B.cutoff S := by
  let z := (4 * B.N - (S.L - S.T) * S.M) / (S.L + S.T)
  have he : B.cutoff S = max 0 (min S.M z) := rfl
  have hz : z ≤ B.cutoff S := by
    have := (le_max_right 0 (min S.M z)).trans he.ge
    rcases min_le_iff.mp this with h | h
    · exact (not_le_of_gt hr h).elim
    · exact h
  have := (div_le_iff₀ (add_pos_of_pos_of_nonneg S.lever S.tangent)).mp hz
  linarith

theorem cutoff_low (hr : 0 < B.cutoff S) :
    (S.L - S.T) * S.M + (S.L + S.T) * B.cutoff S ≤ 4 * B.N := by
  let z := (4 * B.N - (S.L - S.T) * S.M) / (S.L + S.T)
  have he : B.cutoff S = max 0 (min S.M z) := rfl
  have hz : B.cutoff S ≤ z := by
    rcases le_max_iff.mp he.le with h | h
    · exact (not_le_of_gt hr h).elim
    · exact h.trans (min_le_right _ _)
  have := (le_div_iff₀ (add_pos_of_pos_of_nonneg S.lever S.tangent)).mp hz
  linarith

theorem local_secant (hs : (S.L - S.T) * (1 + S.M ^ 2) ^ 2 ≤ 2 * B.H * (1 - S.M ^ 2))
    (hk : -S.M ≤ k) (hkm : k ≤ m) (hm : m ≤ S.M) :
    (S.L - S.T) * (m - k) ≤ B.along m k := by
  have h := Section.slope_bound hk hkm hm
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (1 + S.M ^ 2) ^ 2 by positivity)
  unfold along
  nlinarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hkm),mul_le_mul_of_nonneg_left h B.height]

theorem rail_conflict (hj : B.J = 0) (ht : B.cornerTest S (fun _ => B.total + S.T * S.M))
    (hk : -S.M ≤ k) (hkm : k ≤ m) (hm : m ≤ S.M) (ha : B.along m k ≤ 4 * B.N) :
    S.L * (m-k) + S.T * (|m| + |k| - 2*S.M) ≤ B.along m k := by
  have hac : B.across m k = 0 := by simp [across,hj]
  have h := ht.2 m k hk hkm hm (by simpa [hac] using ha)
  linarith

theorem local_necessary (hj : B.J = 0) (ht : B.cornerTest S (fun _ => B.total + S.T * S.M))
    (hm : 0 < S.M) (hN : 0 < B.N) :
    (S.L - S.T) * (1 + S.M ^ 2) ^ 2 ≤ 2 * B.H * (1 - S.M ^ 2) := by
  by_contra! h
  let f (z : ℝ) :=
    (S.L - S.T) * ((1 + S.M ^ 2) * (1 + z ^ 2)) - 2 * B.H * (1 - S.M * z)
  have hf : ContinuousAt f S.M := by unfold f; fun_prop
  have hf' : 0 < f S.M := by unfold f; linarith
  have he : ∀ᶠ z in 𝓝 S.M, 0 < f z := hf.eventually (lt_mem_nhds hf')
  have hg : ContinuousAt (fun z => B.along S.M z) S.M := by
    unfold along shear
    fun_prop (disch := positivity)
  have he' : ∀ᶠ z in 𝓝 S.M, B.along S.M z < 4 * B.N :=
    hg.eventually (eventually_lt_nhds (show B.along S.M S.M < 4 * B.N by
      unfold along; rw [sub_self,mul_zero]; positivity))
  have hs : ∀ᶠ z in 𝓝[<] S.M, z < S.M := self_mem_nhdsWithin
  obtain ⟨z,hz,hz₀,hfz,ha⟩ :=
    (hs.and (((lt_mem_nhds hm).and (he.and he')).filter_mono nhdsWithin_le_nhds)).exists
  have hgap := rail_conflict hj ht ((neg_nonpos.mpr hm.le).trans hz₀.le) hz.le le_rfl ha.le
  rw [abs_of_pos hm,abs_of_pos hz₀,along,shear_gap] at hgap
  have hu : (S.L-S.T) * (S.M - z) ≤
      B.H * (2 * (S.M-z) * (1-S.M*z) / ((1+S.M^2)*(1+z^2))) := by linarith
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hu
  have hh := mul_pos hfz (sub_pos.mpr hz)
  unfold f at hh
  linarith

theorem rail_necessary (hj : B.J = 0) (ht : B.cornerTest S (fun _ => B.total + S.T * S.M))
    (hm : 0 < S.M) : B.railTest S := by
  rcases B.localNoise.eq_or_lt with hn | hn
  · refine Or.inl ⟨hn.symm,lt_of_le_of_ne B.height ?_⟩
    intro he
    have hc := rail_conflict hj ht le_rfl (neg_le_self hm.le) le_rfl (by simp [along,←he,←hn])
    rw [abs_neg,abs_of_pos hm,along,← he] at hc
    nlinarith [mul_pos S.lever hm]
  · have hs := local_necessary hj ht hm hn
    refine Or.inr ⟨hn,hs,?_⟩
    have hr := B.cutoff_bounds S
    rcases hr.1.eq_or_lt with he | hp
    · have h := local_secant hs (neg_nonpos.mpr hm.le) hm.le le_rfl
      simpa [along,←he,show shear 0 = 0 by norm_num [shear]] using h
    by_cases h : B.H * (shear S.M + shear (B.cutoff S)) ≤ 4 * B.N
    · have hc := rail_conflict hj ht (neg_le_neg hr.2) ((neg_nonpos.mpr hp.le).trans hm.le)
        le_rfl (by simpa [along,shear_neg,sub_neg_eq_add] using h)
      rw [abs_neg,abs_of_pos hp,abs_of_pos hm,along,shear_neg] at hc
      linarith
    · exact (cutoff_low hp).trans (not_le.mp h).le

theorem combined_shear (hu : u ∈ Icc 0 S.M) (hv : v ∈ Icc 0 S.M)
    (ht : 0 ≤ t) (he : u+v = S.M+t) :
    shear S.M + shear t ≤ shear u + shear v := by
  have htu : t ≤ u := by linarith [hv.2]
  have htv : t ≤ v := by linarith [hu.2]
  have hu₀ := hu.1
  have hv₀ := hv.1
  have hm := S.nonneg
  have htM : 1 - S.M * v ≥ 0 := by
    have := Section.tilt_mul (S := S) (abs_of_nonneg hm).le ((abs_of_nonneg hv₀).le.trans hv.2)
    linarith
  have hp := mul_le_mul hu.2 htv ht hm
  have hg : shear S.M - shear v ≤ shear u - shear t := by
    rw [shear_gap, shear_gap,show S.M-v = u-t by linarith]
    have h₁ : 1 + u ^ 2 ≤ 1 + S.M ^ 2 := by nlinarith [hu.2]
    have h₂ : 1 + t ^ 2 ≤ 1 + v ^ 2 := by nlinarith
    have h₃ : 1 - S.M * v ≤ 1 - u * t := by linarith
    have h₄ := sub_nonneg.mpr htu
    have h₅ := htM.trans h₃
    gcongr
  linarith

theorem crossing_end (hN : 0 < B.N) (hs : (S.L - S.T) * (1 + S.M ^ 2) ^ 2 ≤ 2 * B.H * (1 - S.M ^ 2))
    (hc : (S.L - S.T) * S.M + (S.L + S.T) * B.cutoff S ≤
      B.H * (shear S.M + shear (B.cutoff S)))
    (ht : t ∈ Icc 0 S.M) (ha : B.H * (shear S.M + shear t) ≤ 4 * B.N) :
    (S.L - S.T) * S.M + (S.L + S.T) * t ≤ B.H * (shear S.M + shear t) := by
  have hm : (S.L-S.T)*S.M ≤ B.H * shear S.M := by
    simpa [along,show shear 0 = 0 by norm_num [shear]]
      using local_secant hs (neg_nonpos.mpr S.nonneg) S.nonneg le_rfl
  have hr := B.cutoff_bounds S
  have htr : t ≤ B.cutoff S := by
    by_contra! h
    have hup := cutoff_high (h.trans_le ht.2)
    have hlt := Section.ordered_shear ((neg_nonpos.mpr S.nonneg).trans hr.1) h ht.2
    have hh : 0 < B.H := by
      by_contra! hh
      have hh' := le_antisymm hh B.height
      rw [hh',zero_mul] at hc
      linarith
    linarith [mul_lt_mul_of_pos_left hlt hh]
  rcases hr.1.eq_or_lt with he | hp
  · have := le_antisymm (htr.trans he.ge) ht.1
    rw [this,he]
    exact hc
  have hscale : t * shear (B.cutoff S) ≤ B.cutoff S * shear t := by
    have ht₀ := ht.1
    unfold shear
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 + t ^ 2 ≤ 1 + B.cutoff S ^ 2 by nlinarith)
      ht₀]
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [mul_le_mul_of_nonneg_left hc ht.1,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr htr), mul_le_mul_of_nonneg_left hscale B.height]

theorem rail_sufficient (hj : B.J = 0) (hi : S.F + S.L*S.M ≤ S.I+B.total)
    (ht : B.railTest S) : B.cornerTest S (fun _ => B.total + S.T * S.M) := by
  constructor
  · intro t h
    have hu := S.extreme_mono h.2
    unfold Section.extreme at *
    linarith
  intro m k hk hkm hm hp
  have hn := S.tangent
  have hm' := abs_le.mpr ⟨hk.trans hkm,hm⟩
  have hk' := abs_le.mpr ⟨hk,hkm.trans hm⟩
  have hac : B.across m k = 0 := by simp [across,hj]
  rw [hac] at hp ⊢
  have hl : B.along m k ≤ 4 * B.N := by linarith
  have ht' : S.T * (|m| + |k|) ≤ 2 * S.T * S.M := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hm' hk') hn]
  rcases ht with ⟨hn₀,hh⟩ | ⟨hnp,hs,hc⟩
  · rcases hkm.eq_or_lt with he | h
    · rw [he] at ht' ⊢
      rw [along,sub_self,sub_self,mul_zero,mul_zero]
      linarith
    · have hpos : 0 < B.along m k := mul_pos hh (sub_pos.mpr (Section.ordered_shear hk h hm))
      linarith
  have hloc := local_secant hs hk hkm hm
  rcases le_total 0 k with hk₀ | hk₀
  · rw [abs_of_nonneg (hk₀.trans hkm),abs_of_nonneg hk₀]
    nlinarith [mul_le_mul_of_nonneg_left hm hn]
  rcases le_total m 0 with hm₀ | hm₀
  · rw [abs_of_nonpos hm₀,abs_of_nonpos hk₀]
    nlinarith [mul_le_mul_of_nonneg_left hk hn]
  rw [abs_of_nonneg hm₀,abs_of_nonpos hk₀]
  rcases le_total (m-k) S.M with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hn]
  let q := m - k - S.M
  have hq : q ∈ Icc 0 S.M := ⟨sub_nonneg.mpr h,by unfold q; linarith⟩
  have hsum := combined_shear (S := S) ⟨hm₀,hm⟩ (v := -k)
    ⟨neg_nonneg.mpr hk₀,by linarith⟩ hq.1 (by unfold q; ring)
  rw [shear_neg] at hsum
  have hu : B.H * (shear S.M + shear q) ≤ B.along m k := by
    unfold along
    rw [sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left hsum B.height
  have hend := (crossing_end hnp hs hc hq (hu.trans hl)).trans hu
  unfold q at hend
  linarith

end Fusion.Geometry.Access

namespace Fusion.Geometry

theorem baseline_design : BaselineTarget := by
  intro S B hf hj hm hi
  constructor
  · intro E hc
    have h := Access.diagonal (Access.necessary hf hc) (abs_of_pos hm).le
    rwa [abs_of_pos hm] at h
  · exact ⟨fun h => Access.rail_necessary hj (Access.necessary hf h) hm,
      fun h => Access.covered (Access.rail_sufficient hj hi h)⟩

end Fusion.Geometry
