module

public import Fusion.Geometry.ScanBias

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Section

open Real Set

variable {S : Section} {J : Access} {k A Z A' Z' : ℝ} {p : Scan}

theorem phase_filled {v : ℝ} (hv : |v| ≤ S.span J) :
    ∃ x y : ℝ, |x| ≤ J.J ∧ |y| ≤ J.H ∧ spanPhase S.M x y = v := by
  rcases (S.span_nonneg J).eq_or_lt with he|hp
  · have hv' : v = 0 := abs_nonpos_iff.mp (hv.trans he.ge)
    exact ⟨0,0,by simpa using J.width,by simpa using J.height,by simp [spanPhase,hv']⟩
  have hh : |v / S.span J| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    exact hv
  refine ⟨v / S.span J * J.J, v / S.span J * J.H, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg J.width]
    exact mul_le_of_le_one_left J.width hh
  · rw [abs_mul, abs_of_nonneg J.height]
    exact mul_le_of_le_one_left J.height hh
  · calc
      _ = v / S.span J * S.span J := by unfold span spanPhase; ring
      _ = v := div_mul_cancel₀ _ hp.ne'

theorem extremal_phase {v : ℝ} (hv : |v| ≤ S.phaseCap) (hc : S.calibrated J k) :
    ∃ x y : ℝ, |x| ≤ J.J ∧ |y| ≤ J.H ∧ S.span J ≤ |spanPhase S.M x y + v| ∧
      2 * k * |spanPhase S.M x y + v| ≤ 1 / 2 := by
  have h (x y : ℝ) (hx : |x| ≤ J.J) (hy : |y| ≤ J.H) :
      2 * k * |spanPhase S.M x y + v| ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (S.span_bound hx hy) hv))
      (mul_nonneg (by norm_num) hc.1.le)).trans hc.2.2
  rcases le_total 0 v with hv'|hv'
  · have hx := (abs_of_nonneg J.width).le
    have hy := (abs_of_nonneg J.height).le
    exact ⟨_,_,hx,hy,(le_add_of_nonneg_right hv').trans (le_abs_self _),h _ _ hx hy⟩
  · have hx : |-J.J| ≤ J.J := by rw [abs_neg,abs_of_nonneg J.width]
    have hy : |-J.H| ≤ J.H := by rw [abs_neg,abs_of_nonneg J.height]
    refine ⟨_,_,hx,hy,?_,h _ _ hx hy⟩
    rw [show spanPhase S.M (-J.J) (-J.H) = -S.span J by unfold span spanPhase; ring]
    linarith [neg_le_abs (-S.span J + v)]

theorem compressed_collision (hc : S.calibrated J k) (hw : S.phaseCap ≤ S.span J)
    (hs : S.state S.M A Z) (hs' : S.state S.M A' Z')
    (h : S.records J k p A Z) (h' : S.records J k p A' Z') :
    S.collision J k ((A - A') / 2) ((Z - Z') / 2) := by
  let v := (phase S.M A Z + phase S.M A' Z') / 2
  have hv : |v| ≤ S.phaseCap := by
    have ha := abs_le.mp (phase_range hs)
    have hb := abs_le.mp (phase_range hs')
    unfold v
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨e,he,hd⟩ := scan_difference h h'
  obtain ⟨x,y,hx,hy,hxy⟩ := phase_filled (show |-v| ≤ S.span J by rw [abs_neg]; exact hv.trans hw)
  have h₀ := hd x y hx hy
  rw [half_signal,show spanPhase S.M x y + (phase S.M A Z + phase S.M A' Z') / 2 = 0 by
    rw [hxy]; exact neg_add_cancel v] at h₀
  obtain ⟨z,t,hz,ht,h₁,h₂⟩ := extremal_phase hv hc
  have hr := hd z t hz ht
  rw [half_signal] at hr
  refine collision_bias.mpr ⟨e,he,h₀,signal_interval ?_ hc.1 h₂ h₀ hr⟩
  rw [abs_of_nonneg (S.span_nonneg J)]
  exact h₁

theorem scan_zero (S : Section) (J : Access) (k A Z : ℝ) :
    ∃ p, S.records J k p A Z := by
  refine ⟨fun x y u => (Magnet.mk k S.M A Z u).U x y,0,by simpa using J.shared,?_⟩
  intro x y u _ _ _
  simpa using J.localNoise

theorem scan_limit {E : ℝ} (hc : S.calibrated J k) (h : S.scanned J k E) :
    S.scanTest J k E := by
  obtain ⟨f,hf,hr⟩ := h
  constructor
  · obtain ⟨q,hq⟩ := S.scan_zero J k S.F S.T
    have hs : S.state S.M S.F S.T :=
      ⟨(abs_of_nonneg S.nonneg).le,(abs_of_nonneg S.normal).le,(abs_of_nonneg S.tangent).le⟩
    have hd := (abs_le.mp (hr q S.F S.T hs hq)).2
    change S.demand S.M S.F S.T ≤ S.I + E
    linarith [le_abs_self (f q),hf q]
  · intro a z hs hj
    obtain ⟨q,hq,hq'⟩ := (opposite_records hc).mp hj
    have ht : S.state S.M (-a) (-z) := ⟨hs.1,by simpa using hs.2.1,by simpa using hs.2.2⟩
    have he := abs_le.mp (hr q a z hs hq)
    have he' := abs_le.mp (hr q (-a) (-z) ht hq')
    unfold demand at he he'
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem scan_steer {E : ℝ} (hc : S.calibrated J k) (hw : S.phaseCap ≤ S.span J)
    (h : S.scanTest J k E) : S.scanned J k E := by
  let D (q : Scan) := insert (-S.I) {r : ℝ | ∃ a z, S.state S.M a z ∧ S.records J k q a z ∧
    r = S.demand S.M a z - E}
  have hlo (q : Scan) : -S.I ∈ D q := mem_insert _ _
  have he {a z : ℝ} (hs : S.state S.M a z) :
      |S.demand S.M a z| ≤ S.I + E := by
    have hd := demand_le (m := S.M) hs.2.1 hs.2.2
    rw [abs_of_nonneg S.nonneg] at hd
    exact hd.trans h.1
  have hu (q : Scan) : ∀ r ∈ D q, r ≤ S.I := by
    rintro r (rfl | ⟨a,z,hs,_,rfl⟩)
    · exact neg_le_self S.reach
    · linarith [(abs_le.mp (he hs)).2]
  refine ⟨fun q => sSup (D q), fun q =>
    abs_le.mpr ⟨le_csSup ⟨S.I,hu q⟩ (hlo q),csSup_le ⟨_,hlo q⟩ (hu q)⟩, ?_⟩
  intro q a z hs hr
  have h₁ : S.demand S.M a z - E ≤ sSup (D q) :=
    le_csSup ⟨S.I,hu q⟩ (Or.inr ⟨a,z,hs,hr,rfl⟩)
  have h₂ : sSup (D q) ≤ S.demand S.M a z + E := by
    apply csSup_le ⟨_,hlo q⟩
    rintro r (rfl | ⟨a',z',hs',hr',rfl⟩)
    · linarith [(abs_le.mp (he hs)).1]
    have ha := abs_le.mp hs.2.1
    have ha' := abs_le.mp hs'.2.1
    have hz := abs_le.mp hs.2.2
    have hz' := abs_le.mp hs'.2.2
    have h₃ := h.2 _ _ ⟨hs.1,abs_le.mpr ⟨by linarith,by linarith⟩,
      abs_le.mpr ⟨by linarith,by linarith⟩⟩ (compressed_collision hc hw hs' hs hr' hr)
    unfold demand
    linarith [(abs_le.mp h₃).2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Fusion.Geometry.Section
