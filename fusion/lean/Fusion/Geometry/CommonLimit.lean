module

public import Fusion.Geometry.Rates
public import Fusion.Geometry.AxisValue
public import Fusion.Transport.UniformGuide

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Real Transport Set

variable {D : Hardware} {S : Section} {B : Limits} {c c' : Cell} {p : Shot S} {a e : ℝ}

theorem branch_invariant (ha : 0 < a) (hc : D.matchesCell S p.m p.A p.Z p.u c)
    (hc' : (D.narrow a ha).matchesCell S p.m p.A p.Z p.u c') (σ : ℝ) :
    (D.narrow a ha).extended p.m c' σ = D.extended p.m c σ := by
  obtain ⟨_, hr, hq, hp, hb, hw, hd, hy, hm⟩ := hc
  obtain ⟨_, hr', hq', hp', hb', hw', hd', hy', hm'⟩ := hc'
  unfold extended Cell.extended Cell.incident Cell.sourceY
  simp only [hr, hq, hp, hb, hw, hd, hy, hm, hr', hq', hp', hb', hw', hd', hy', hm', narrow]

theorem extended_invariant (B : Limits) (hb : D.box S) (a : ℝ) (ha : 0 < a) (X : Options S) :
    (D.narrow a ha).extendedBounds B X = D.extendedBounds B X := by
  have hx : (D.narrow a ha).box S := hb
  have he (p : Shot S) (c c' : Cell) (hc : D.matchesCell S p.m p.A p.Z p.u c)
      (hc' : (D.narrow a ha).matchesCell S p.m p.A p.Z p.u c') :
      (D.narrow a ha).extendedLoss B p.m c' = D.extendedLoss B p.m c := by
    simp only [extendedLoss, branch_invariant ha hc hc']
  ext z
  constructor
  · rintro ⟨E, hE, h⟩
    refine ⟨E, hE, fun p hp => ⟨(h p hp).1, ?_⟩⟩
    intro c hc
    obtain ⟨c', hc'⟩ := matching_cell hx p.state p.current
    exact (he p c c' hc hc').ge.trans ((h p hp).2 c' hc')
  · rintro ⟨E, hE, h⟩
    refine ⟨E, hE, fun p hp => ⟨(h p hp).1, ?_⟩⟩
    intro c' hc'
    obtain ⟨c, hc⟩ := matching_cell hb p.state p.current
    exact (he p c c' hc hc').le.trans ((h p hp).2 c hc)

theorem thin_tracks (S : Section) (hp : 0 < D.P.p ∨ 0 < D.P.w) (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ a (ha : 0 < a), a ≤ A → (D.narrow a ha).tracks S e := by
  obtain ⟨A, hA, hs⟩ := uniform_limit D.P.R D.C.Q D.P.b D.P.w D.P.p (1 / D.ℓ ^ 2) e
    D.P.span D.depth D.P.width D.P.thickness hp (by positivity) he
  refine ⟨A / √(1 + S.M ^ 2), by positivity, ?_⟩
  intro a ha hu p c K F hc hf
  obtain ⟨hw, hr, hq, ho, hb, hv, _⟩ := hc
  have hh : c.a ≤ A := hw.le.trans ((layer_roof ha p.state.1).trans
    ((le_div_iff₀ (by positivity)).mp hu))
  have hg := D.layer_pos p.m
  have ht : 1 / layer D.ℓ p.m ^ 2 ≤ 1 / D.ℓ ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos D.guide 2)
      (pow_le_pow_left₀ D.guide.le (layer_floor D.guide _) _)
  exact hs c K F _ hr hq hb hv ho hh (by positivity) ht
    (Coefficients.guide_of_normalized hg hf.1) hf.2.1 hf.2.2

theorem limit_follows (B : Limits) (hb : D.box S) (ht : D.tracks S e) : D.follows S B e := by
  have he (p : Shot S) (c : Cell) (K : Coefficients c) (F : Flux c)
      (hc : D.matchesCell S p.m p.A p.Z p.u c) (hs : D.solution p.m K F) :
      |B.robust (load F.plus) (load F.minus) F.escape - D.extendedLoss B p.m c| ≤ B.margin e :=
    B.forecast_error hs.2.2 (ht p c K F hc hs)
  exact ⟨ht, he, fun _ ha => forecast_transfer (f := D.extendedLoss B) hb ha he⟩

theorem pressure_identical (B : Limits) (hb : D.box S) (hp : 0 < D.P.p ∨ 0 < D.P.w)
    (hT : S.T < S.L) (hc : D.matchesCell S p.m p.A p.Z p.u c) (σ : ℝ) (hσ : branch σ) :
    D.pressure p.m c σ = D.extended p.m c σ := by
  by_contra he
  let δ := |D.pressure p.m c σ - D.extended p.m c σ| / 3
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr he)) (by norm_num)
  obtain ⟨A, hA, ha⟩ := thin_tracks S hp hδ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 1 ∧ 0 < D.P.w ∨ n = D.P.p ∧ 0 < n := by
    rcases hp with h | h
    · exact ⟨D.P.p, Or.inr ⟨rfl, h⟩⟩
    · exact ⟨1, Or.inl ⟨rfl, h⟩⟩
  obtain ⟨b, hb', hu⟩ := fixed_rate D S B hb n 2 hn (.inl ⟨rfl, hT⟩)
  have hk : 0 < D.rateFactor S := add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg D.conductance_nonneg (sq_nonneg _))
  let t := min 1 (δ / D.rateFactor S)
  have ht : 0 < t := lt_min zero_lt_one (div_pos hδ hk)
  have hi : t ≤ 1 := min_le_left _ _
  have hx : D.rateFactor S * t ^ 2 ≤ δ :=
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le hi (by norm_num : (2 : ℕ) ≠ 0)) hk.le).trans
      ((le_div_iff₀' hk).mp (min_le_right _ _))
  let a := min A (b * t ^ (2 * 2 * n + 1))
  have hy : 0 < a := lt_min hA (by positivity)
  have hm : (D.narrow a hy).box S := hb
  obtain ⟨c', hc'⟩ := matching_cell hm p.state p.current
  obtain ⟨K, F, hf⟩ := (D.narrow a hy).exists_solution p.m c'
  have h₁ := ((hu t ⟨ht,hi⟩ a hy (min_le_right _ _)).1.1 p c' K F hc' hf).1 σ hσ
  have h₂ := ha a hy (min_le_left _ _) p c' K F hc' hf σ hσ
  rw [pressure_invariant a hy hc hc', abs_sub_comm] at h₁
  rw [branch_invariant hy hc hc'] at h₂
  have hh := (abs_sub_le _ _ _).trans (add_le_add (h₁.trans hx) h₂)
  change |D.pressure p.m c σ - D.extended p.m c σ| ≤ δ + δ at hh
  have hh' : 3 * δ ≤ δ + δ := by unfold δ at *; linarith only [hh]
  linarith only [hh', hδ]

theorem band_features {ρ h k : ℝ} (hd : D.regularBand S ρ h k) :
    (0 < D.P.p ∨ 0 < D.P.w) ∧ S.T < S.L := by
  obtain ⟨hv,hh,hk,hw,_,hl⟩ := hd
  constructor
  · rcases hw with he | he
    · exact Or.inr (pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) he) hh.1.le)
    exact Or.inl he.1
  rcases hl with he | he
  · exact he.1
  have hh' : 0 < D.lowerHeight S :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by linarith [hv.1]) he) hk.le
  unfold lowerHeight at hh'
  linarith [mul_nonneg S.nonneg (D.distance_pos S).le]

theorem band_tracks (B : Limits) (hb : D.box S) {ρ h k : ℝ} (hd : D.regularBand S ρ h k) :
    D.tracks S (D.fixedError S ρ h) := by
  intro p c K F hc hf σ hσ
  obtain ⟨hp, ht⟩ := band_features hd
  rw [← pressure_identical B hb hp ht hc σ hσ]
  exact pressure_estimate hc hf hd σ hσ

end Fusion.Geometry.Hardware

namespace Fusion.Geometry

open Transport Set

theorem axis_values : AxisValueTarget := by
  intro D S B hb hp
  refine ⟨Hardware.extended_invariant B hb, ?_,
    fun hT _ _ hc => Hardware.pressure_identical B hb hp hT hc, ?_⟩
  · intro ε hε
    obtain ⟨A,hA,h⟩ := Hardware.thin_tracks S hp hε
    refine ⟨A, hA, ?_⟩
    intro a ha hu
    have hf := Hardware.limit_follows B (D := D.narrow a ha) hb (h a ha hu)
    refine ⟨hf, ?_⟩
    intro X Y hx hy
    have he (E : Options S) (hE : D.available E) :
        |(D.narrow a ha).value B E - D.extendedValue B E| ≤ B.margin ε := by
      have hh := (hf.2.2 E hE).2.2.2.2
      rwa [Hardware.extendedValue, Hardware.extended_invariant B hb a ha] at hh
    exact abs_le.mpr ⟨by linarith [abs_le.mp (he X hx), abs_le.mp (he Y hy)],
      by linarith [abs_le.mp (he X hx), abs_le.mp (he Y hy)]⟩
  · exact fun _ _ _ hd => Hardware.limit_follows B hb (Hardware.band_tracks B hb hd)

end Fusion.Geometry
