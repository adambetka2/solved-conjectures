module

public import Fusion.Geometry.Advantage
public import Fusion.Geometry.Benchmark

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set Real

namespace Limits

variable {B : Limits} {power area wallArea wallAverage capture τ : ℝ}

theorem calibrated (hp : 0 < power) (ha : 0 < area) (hw : 0 < wallArea)
    (hl : 0 < wallAverage) (hc : capture ∈ Ioo 0 1) :
    ∃ B : Limits, B.power = power ∧ B.area = area ∧ B.wallArea = wallArea ∧
      B.wallAverage = wallAverage ∧ B.capture = capture ∧ B.α = 3 / 4 ∧
      B.redistribution = min (1 / 4) (min B.γ (1 - capture)) / 16 ∧ 0 < B.redistribution := by
  let γ := wallArea * wallAverage / power
  let ρ := min (1 / 4) (min γ (1 - capture)) / 16
  have hh : 0 < γ := by unfold γ; positivity
  have ht : 0 < ρ :=
    div_pos (lt_min (by norm_num) (lt_min hh (sub_pos.mpr hc.2))) (by norm_num)
  let B : Limits := ⟨power,area,wallArea,3 * power / (4 * area),wallAverage,capture,ρ,hp,ha,hw,
    by positivity,hl,⟨hc.1,hc.2.le⟩,ht.le⟩
  refine ⟨B,rfl,rfl,rfl,rfl,rfl,?_,rfl,ht⟩
  change area * (3 * power / (4 * area)) / power = 3 / 4
  field_simp

theorem margin_data (hα : B.α = 3 / 4)
    (hτ : τ = min (1 / 4) (min B.γ (1 - B.capture)) / 16) (ht : 0 < τ) :
    τ ∈ Ioo 0 1 ∧ 1 - 4 * τ ∈ Ioc 0 1 ∧
    (1 + τ) / 2 + τ + τ ≤ B.α * (1 - τ) ∧
    1 - (1 - τ) * (1 - 4 * τ) + τ + τ ≤ min (B.γ * (1 - τ)) (1 - B.capture - τ) ∧
    B.α * (1 + τ) + τ + τ ≤ 1 - 4 * τ := by
  have h : 16 * τ ≤ min (1 / 4) (min B.γ (1 - B.capture)) := by linarith
  obtain ⟨hu,hl⟩ := le_min_iff.mp h
  obtain ⟨hg,hc⟩ := le_min_iff.mp hl
  rw [hα]
  refine ⟨⟨ht,by linarith⟩, ⟨by linarith, by linarith⟩, by linarith,
    le_min ?_ (by nlinarith), by linarith⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ 1 - τ by linarith)]

end Limits

namespace Hardware

variable {P : Pulse} {S : Section} {D : Hardware} {J : Access} {B : Limits}
    {r H s τ x ℓ δ η : ℝ}

theorem upper_aperture (Y s R ℓ m w η : ℝ) (hs : s < 1) :
    ∃ Q : ℝ, η < Q ∧ Y < Q ∧
      s * (Q ^ 2 + R ^ 2 + 2 * ℓ ^ 2 * (1 + m ^ 2) * log (R / w)) ≤ Q ^ 2 - Y ^ 2 := by
  let V := Y ^ 2 + s * (R ^ 2 + 2 * ℓ ^ 2 * (1 + m ^ 2) * log (R / w))
  obtain ⟨Q,hq⟩ := exists_gt (max (max η Y) (√(V / (1 - s))))
  obtain ⟨h,hq⟩ := max_lt_iff.mp hq
  obtain ⟨he,hy⟩ := max_lt_iff.mp h
  have hh : V ≤ Q ^ 2 * (1 - s) := by
    rw [← div_le_iff₀ (sub_pos.mpr hs)]
    rcases le_total (V / (1 - s)) 0 with hn | hp
    · exact hn.trans (sq_nonneg _)
    exact (sq_sqrt hp).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) hq.le _)
  unfold V at hh
  exact ⟨Q,he,hy,by linarith only [hh]⟩

theorem headroom_plate (P : Pulse) (S : Section) (hℓ : 0 < ℓ) (hδ : δ ∈ Ico 0 P.R)
    (hη : 0 ≤ η) (hs : s < 1) (x : ℝ) :
    ∃ D : Hardware, D.P = P ∧ D.ℓ = ℓ ∧ D.C.δ = δ ∧ D.C.η = η ∧
      D.spacious S ∧ D.headroom S x s := by
  let Y := S.L + S.T + S.M * (S.F + S.I) + S.M * (P.w + P.b)
  obtain ⟨Q,he,hy,hh⟩ := upper_aperture Y s P.R ℓ S.M x η hs
  obtain ⟨C,hδ',hη',rfl,hd,hb⟩ := finite_plate P S hδ hη he
  let D : Hardware := ⟨P,C,ℓ,hℓ,hδ'.trans_lt hδ.2⟩
  refine ⟨D,rfl,rfl,hδ',hη',⟨hd,hb⟩,hy,?_⟩
  change s * (C.Q ^ 2 + P.R ^ 2 + 2 * ℓ ^ 2 * (1 + S.M ^ 2) * log (P.R / x)) ≤ C.Q ^ 2 - Y ^ 2
  exact hh

theorem design_ready (hT : S.T = 0) (hr : r ∈ Ioo 0 S.M)
    (hi : S.F + S.L * S.M ≤ S.I)
    (hh : S.L * (1 + S.M ^ 2) ^ 2 ≤ 2 * H * (1 - S.M ^ 2))
    (hj : J.J = 0) (hH : J.H = H) (hw : J.total ≤ S.F - H * shear S.M) : S.ready J r := by
  exact ⟨hr, hj, by unfold Section.wide; rw [hH]; linarith,
    hi.trans (le_add_of_nonneg_right (add_nonneg J.shared J.localNoise)), J.long_rail hT (by rwa [hH])⟩

theorem design_test (hT : S.T = 0) (hα : B.α = 3 / 4)
    (hτ : τ = min (1 / 4) (min B.γ (1 - B.capture)) / 16) (ht : 0 < τ)
    (he : B.redistribution = τ) (hb : D.P.b = S.obstruction r / 2)
    (hw : D.P.w = D.P.b * τ ^ D.P.p / 4) (hw' : 0 < D.P.w)
    (hh : D.headroom S D.P.w (1 - 4 * τ)) (hu : J.total ≤ D.P.w) :
    D.gapTest S B J r τ D.P.w (1 - 4 * τ) τ τ := by
  obtain ⟨hz,hs,h₁,h₂,h₃⟩ := Limits.margin_data hα hτ ht
  have hc := mul_le_of_le_one_right D.P.width.le (pow_le_one₀ ht.le hz.2.le (n := D.P.p))
  have hn : 0 ≤ J.total := add_nonneg J.shared J.localNoise
  rw [gapTest, he, hT, zero_mul, add_zero]
  exact ⟨ht.le, ht, hz, hw', hs, hh, by linarith, h₁, h₂, Or.inr ⟨by linarith, h₃⟩⟩

end Hardware

theorem fixed_guide_family : GuideFamilyTarget := by
  intro S H r R ℓ δ η p hT _ hr hf hi hh hR hℓ hp hδ hη power area wallArea wallAverage
    capture hpower harea hwall hlimit hcapture
  obtain ⟨B,h₁,h₂,h₃,h₄,h₅,hα,hτ,ht⟩ :=
    Limits.calibrated hpower harea hwall hlimit hcapture
  let τ := B.redistribution
  have ht' : τ = min (1 / 4) (min B.γ (1 - B.capture)) / 16 := by rw [h₅]; exact hτ
  obtain ⟨hz,_,_⟩ := Limits.margin_data hα ht' ht
  let b := S.obstruction r / 2
  let w := b * τ ^ p / 4
  have hb : 0 < b := half_pos (Pulse.tilted_floor hr hT).1
  have hw : 0 < w := div_pos (mul_pos hb (pow_pos ht _)) (by norm_num)
  let P : Pulse := ⟨p, R, R, b, w, hδ.1.trans_lt hδ.2, hδ.1.trans_lt hδ.2, hb, hw.le⟩
  have hfit : P.fits S := by
    have hu := mul_le_of_le_one_right hb.le (pow_le_one₀ ht.le hz.2.le (n := p))
    change S.F + (S.L + S.T) * S.M + S.I ≤ R - w - b
    rw [hT, add_zero]
    have : 2 * b = S.obstruction r := by unfold b; ring
    unfold w
    linarith
  obtain ⟨⟨P',C,g,hG,hD⟩,hP,hg,hd,he,hspace,hm⟩ :=
    Hardware.headroom_plate P S hℓ hδ hη (s := 1 - 4 * τ) (by linarith [hz.1]) w
  change P' = P at hP
  subst P'
  let D : Hardware := ⟨P,C,g,hG,hD⟩
  have hbox : D.box S := ⟨hfit,hm.1.le⟩
  have hclear := Hardware.clear_of_spacious hspace
  obtain ⟨a₁,ha₁,hu⟩ := (diagnostic_gap D S B hbox hclear).2.2 (Or.inl hp) τ ht
  let ζ := min w (S.F - H * shear S.M)
  have hζ : ζ ∈ Ioc 0 w := ⟨lt_min hw (sub_pos.mpr hf),min_le_left _ _⟩
  refine ⟨D,B,ζ,τ,a₁,rfl,rfl,hg,hd,he,hspace,h₁,h₂,h₃,h₄,h₅,hα,hτ,rfl,ht,rfl,rfl,
    hw,hζ,ha₁,hm,?_⟩
  intro a ha hₐ J hj hH hs
  have hready := Hardware.design_ready hT hr hi hh hj hH (hs.trans (min_le_right _ _))
  have htest := Hardware.design_test (D := D) (r := r) hT hα ht' ht rfl rfl rfl hw hm
    (hs.trans hζ.2)
  exact ⟨hready, htest, hu a ha hₐ J r τ w (1 - 4 * τ) τ hready htest⟩

end Fusion.Geometry
