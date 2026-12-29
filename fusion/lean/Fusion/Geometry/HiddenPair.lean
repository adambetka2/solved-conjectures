module

public import Fusion.Geometry.Diagnostic
public import Fusion.Geometry.Policies
public import Fusion.Geometry.Premium

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Section

variable {S : Section} {J : Access} {r : ℝ}

theorem obstruction_nonneg (S : Section) (r : ℝ) : 0 ≤ S.obstruction r :=
  le_max_of_le_left (mul_nonneg S.tangent S.nonneg)

theorem obstruction_at (hr : r ∈ Ioo 0 S.M) (h : ℝ) :
    ∃ t ∈ Icc 0 S.M, S.obstruction r ≤ S.T * t + |S.offset h t| := by
  let G (t : ℝ) := S.T * t + |S.offset h t|
  have hm := shear_pos (hr.1.trans hr.2)
  have ht := shear_pos hr.1
  have he : S.obstruction r ≤ max (G S.M) (G r) := by
    refine max_le (le_max_of_le_left (le_add_of_nonneg_right (abs_nonneg _))) ?_
    apply (div_le_iff₀ (add_pos hm ht)).mpr
    have hu : (S.L + S.T) * S.M - h * shear S.M ≤ max (G S.M) (G r) := by
      apply le_max_of_le_left
      unfold G
      linarith [show S.L * S.M - h * shear S.M ≤ |S.offset h S.M| from le_abs_self _]
    have hv : h * shear r - (S.L - S.T) * r ≤ max (G S.M) (G r) := by
      apply le_max_of_le_right
      unfold G
      linarith [show -(S.L * r - h * shear r) ≤ |S.offset h r| from neg_le_abs _]
    linarith only [mul_le_mul_of_nonneg_right hu ht.le, mul_le_mul_of_nonneg_right hv hm.le]
  rcases le_max_iff.mp he with hi | hi
  · exact ⟨S.M, ⟨S.nonneg, le_rfl⟩, hi⟩
  · exact ⟨r, ⟨hr.1.le, hr.2.le⟩, hi⟩

theorem wide_total (hs : S.ready J r) : J.total ≤ S.F :=
  (le_add_of_nonneg_right (mul_nonneg J.height (shear_nonneg S.nonneg))).trans hs.2.2.1

theorem two_hidden (hs : S.ready J r) (x h : ℝ) (hh : h ∈ Icc 0 J.H) :
    ∃ m A Z e : ℝ, S.state m A Z ∧ S.state (-m) (-A) Z ∧ |e| ≤ J.total ∧
      reading x h m A e = reading x h (-m) (-A) (-e) ∧
      ∀ u : ℝ, J.total + S.obstruction r ≤ |S.demand m A Z - u| ∨
        J.total + S.obstruction r ≤ |S.demand (-m) (-A) Z - u| := by
  obtain ⟨m, hm, hlo⟩ := obstruction_at hs.1 h
  obtain ⟨A, Z, e, ha, he, hv, hd⟩ := mirror_conflict (add_nonneg J.shared J.localNoise)
    hs.2.2.1 hh hm x
  have hc : J.total + S.obstruction r ≤ |S.demand m A Z| := by rw [hd, Access.total]; linarith
  refine ⟨m, A, Z, e, ha, by simpa only [state, abs_neg] using ha, he, hv, ?_⟩
  intro u
  have heq : S.demand (-m) (-A) Z = -S.demand m A Z := by unfold demand; ring
  rw [heq]
  by_contra! hbad
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hbad.1
  obtain ⟨h₃, h₄⟩ := abs_lt.mp hbad.2
  exact hc.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)

end Section

namespace Hardware

variable {D : Hardware} {S : Section} {B : Limits} {J : Access}
    {r m A Z u : ℝ}

theorem fails_of_loss (hb : D.box S) (hs : S.state m A Z) (hu : |u| ≤ S.I)
    (h : D.lowerCost S B < B.baseline (D.P.loss S m A Z u)) : D.fails S B m A Z u := by
  let p : Shot S := ⟨m, A, Z, u, hs, hu⟩
  have hall (c : Cell) (K : Coefficients c) (F : Flux c)
      (hc : D.matchesCell S m A Z u c) (hf : D.solution m K F) :
      ∃ d, B.route (load F.plus) (load F.minus) F.escape d ∧ 0 < B.severity d := by
    obtain ⟨d, hd, he⟩ := B.severity_attained (load_nonneg F.plus) (load_nonneg F.minus)
      F.escape_nonneg (Flux.balance hf.2.2)
    exact ⟨d, hd, (sub_pos.mpr h).trans_le ((pointwise B (p := p) hc hf).1.trans he)⟩
  obtain ⟨c, hc⟩ := matching_cell hb hs hu
  obtain ⟨K, F, hf⟩ := D.exists_solution m c
  obtain ⟨d, hd, he⟩ := hall c K F hc hf
  exact ⟨⟨c, K, F, d, ⟨hc, hf, hd⟩, he⟩, hall⟩

theorem ambiguous (hb : D.box S) (hs : S.ready J r) (hg : D.separation S B J r) :
    D.pair S B J := by
  intro x h hh
  obtain ⟨m, A, Z, e, ha, ha', he, hv, hd⟩ := Section.two_hidden hs x h hh
  refine ⟨m, A, Z, e, ha, ha', he, hv, ?_⟩
  intro u hu
  have hp (m A Z : ℝ) (ht : S.state m A Z)
      (hl : J.total + S.obstruction r ≤ |S.demand m A Z - u|) : D.fails S B m A Z u := by
    apply fails_of_loss hb ht hu
    apply hg.2.trans_le
    apply B.baseline_mono
    apply (D.P.scale_transfer ht.1 _).1.trans
    have hn : 0 ≤ J.total + S.obstruction r :=
      add_nonneg (add_nonneg J.shared J.localNoise) (S.obstruction_nonneg r)
    exact abs_thick_mono (D.P.positive _) D.P.span ((abs_of_nonneg hn).le.trans hl)
  exact (hd u).imp (hp _ _ _ ha) (hp _ _ _ ha')

end Hardware

end Fusion.Geometry
