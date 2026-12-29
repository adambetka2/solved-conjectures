module

public import Fusion.Geometry.BentSlopes

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Source

open Set Real Transport

variable {c : Cell} {k ρ h l : ℝ}

theorem anchor {f : ℝ → ℝ} (hf : Continuous f) (z : ℝ) :
    ∃ r ∈ chartInterval c, ∀ x ∈ chartInterval c, |f x - f r| ≤ 2 * |f x - z| := by
  have he : c.d ∈ chartInterval c :=
    inside_iff.mpr (by simpa using add_nonneg c.thickness c.width.le)
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMinOn ⟨c.d,he⟩
    (hf.sub (continuous_const (y := z))).abs.continuousOn
  refine ⟨r,hr,?_⟩
  intro x hx
  have hb : |f r - z| ≤ |f x - z| := hm hx
  linarith [abs_sub_le (f x) z (f r), abs_sub_comm z (f r)]

theorem anchors (hm : 0 < c.m) (hs : c.m < 1) (hk : 0 < k)
    (hc : k * (c.R + c.Q) ≤ 1 / 2) (z : ℝ) :
    (∃ r, ∀ x ∈ chartInterval c, |x - r| ≤ 4 * |inputX c k x - z|) ∧
    (∃ r, ∀ x ∈ chartInterval c, c.m * |x - r| ≤ 2 * |inputY c k x|) := by
  constructor
  · obtain ⟨r,hr,hh⟩ := anchor (c := c) (inputX_cont c k) z
    refine ⟨r, ?_⟩
    intro x hx
    have hu := abs_le.mp (hh x hx)
    rcases le_total x r with hl|hl
    · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
      linarith [(input_slopes hm hs hk hc hx hr hl).1]
    · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      linarith [(input_slopes hm hs hk hc hr hx hl).1]
  · obtain ⟨r,hr,hh⟩ := anchor (c := c) (inputY_cont c k) 0
    refine ⟨r, ?_⟩
    intro x hx
    have hu := abs_le.mp (hh x hx)
    rw [sub_zero] at hu
    rcases le_total x r with hl|hl
    · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
      linarith [(input_slopes hm hs hk hc hx hr hl).2]
    · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      linarith [(input_slopes hm hs hk hc hr hx hl).2]

theorem two_slices (hρ : 0 < ρ) (hh : h ∈ Ioc 0 1) (hl : 0 < l) (hw : labelWidth c h l)
    (r t : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hc : ∀ x ∈ chartInterval c, |f x| < 2 * ρ → |x - r| ≤ l/2 ∨ |x - t| ≤ l/2) :
    c.incident (fun x => lowLabel ρ (f x)) ≤ 2 * h := by
  let g (a x : ℝ) := lowLabel (c.Q * l / 2) ((x - a) * c.Q)
  have hq := c.depth
  have hp : 0 < c.Q * l / 2 := by positivity
  have hg (a : ℝ) : Continuous (g a) := (lowLabel_cont _).comp (by fun_prop)
  have hb (a x : ℝ) (ha : |x - a| ≤ l / 2) : g a x = 1 := by
    refine lowLabel_full hp ?_
    rw [abs_mul, abs_of_pos hq]
    linarith [mul_le_mul_of_nonneg_right ha hq.le]
  have hs (a : ℝ) : c.incident (g a) ≤ h := slice_mass c a hp hh hl hw (by linarith)
  have he : c.incident (fun x => lowLabel ρ (f x)) ≤
      c.incident (fun x => g r x + g t x) := by
    apply c.incident_compare ((lowLabel_cont _).comp hf) ((hg r).add (hg t))
    intro x hx
    change lowLabel ρ (f x) ≤ g r x + g t x
    have h₁ : 0 ≤ g r x := (lowLabel_range _ _).1
    have h₂ : 0 ≤ g t x := (lowLabel_range _ _).1
    have h₃ := (lowLabel_range ρ (f x)).2
    rcases le_or_gt (2 * ρ) |f x| with hk|hk
    · rw [lowLabel_zero hρ hk]
      exact add_nonneg h₁ h₂
    rcases hc x (inside_iff.mpr hx) hk with h|h
    · rw [hb r x h]; linarith
    · rw [hb t x h]; linarith
  rw [c.incident_add (hg r) (hg t)] at he
  linarith [hs r, hs t]

theorem label_cover (hm : 0 < c.m) (hs : c.m < 1) (hk : 0 < k)
    (hc : k * (c.R + c.Q) ≤ 1 / 2)
    (hρ : 0 < ρ) (hh : h ∈ Ioc 0 1) (hl : 0 < l) (hw : labelWidth c h l)
    (hd : 64 * ρ ≤ c.m * l ^ 2) : c.curvedLabels k ρ ≤ 2 * h := by
  obtain ⟨⟨r,hr⟩,⟨t,ht⟩⟩ := anchors hm hs hk hc 0
  change c.incident (fun x => lowLabel ρ (inputX c k x * inputY c k x)) ≤ 2 * h
  refine two_slices (f := fun x => inputX c k x * inputY c k x) hρ hh hl hw r t
    ((inputX_cont c k).mul (inputY_cont c k)) ?_
  intro x hx hx'
  change |inputX c k x * inputY c k x| < _ at hx'
  rw [abs_mul] at hx'
  have hu := hr x hx
  rw [sub_zero] at hu
  by_contra! h
  have h₁ : l / 8 ≤ |inputX c k x| := by linarith [h.1]
  have h₂ : c.m * l / 4 ≤ |inputY c k x| := by
    linarith [ht x hx, mul_le_mul_of_nonneg_left h.2.le hm.le]
  linarith only [hd,hx',mul_le_mul h₁ h₂ (by positivity) (abs_nonneg _)]

theorem corner_cover (hm : 0 < c.m) (hs : c.m < 1) (hk : 0 < k)
    (hc : k * (c.R + c.Q) ≤ 1 / 2) (hi : bendsInside c k)
    (hρ : 0 < ρ) (hh : h ∈ Ioc 0 1) (hl : 0 < l) (hw : labelWidth c h l)
    (hd : 16 * ρ ≤ c.Q * l) : c.curvedCorners k ρ ≤ 2 * h := by
  obtain ⟨r,hr⟩ := (anchors hm hs hk hc c.R).1
  obtain ⟨t,ht⟩ := (anchors hm hs hk hc (-c.R)).1
  change c.incident (fun x => lowLabel ρ (c.R * c.Q - |inputX c k x * inputY c k x|)) ≤ 2 * h
  refine two_slices (f := fun x => c.R * c.Q - |inputX c k x * inputY c k x|) hρ hh hl hw r t
    (continuous_const.sub ((inputX_cont c k).mul (inputY_cont c k)).abs) ?_
  intro x hx hx'
  change |c.R * c.Q - abs (inputX c k x * inputY c k x)| < _ at hx'
  rw [abs_mul] at hx'
  have hi' : |inputX c k x| ≤ c.R ∧ |inputY c k x| ≤ c.Q := hi x (inside_iff.mp hx)
  have hu : c.R - |inputX c k x| ≤ l / 8 := by
    apply le_of_mul_le_mul_right _ c.depth
    linarith [(abs_lt.mp hx').2,mul_le_mul_of_nonneg_left hi'.2 (abs_nonneg (inputX c k x))]
  rcases le_total 0 (inputX c k x) with h|h
  · rw [abs_of_nonneg h] at hu hi'
    have hh' := hr x hx
    rw [abs_of_nonpos (sub_nonpos.mpr hi'.1)] at hh'
    left; linarith
  · rw [abs_of_nonpos h] at hu hi'
    have hh' := ht x hx
    rw [abs_of_nonneg (show 0 ≤ inputX c k x - -c.R by linarith [hi'.1])] at hh'
    right; linarith

end Fusion.Geometry.Source
