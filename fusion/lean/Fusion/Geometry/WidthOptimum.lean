module

public import Fusion.Geometry.WidthSlope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Mount

open Set Real Transport Island

variable {A : Mount} {j J K r a b x y z u v t h s : ℝ}

structure MinimumBand (f : ℝ → ℝ) (p q : ℝ) : Prop where
  ordered : p ≤ q
  below : ∀ {x y : ℝ}, x < y → y ≤ p → f y < f x
  above : ∀ {x y : ℝ}, q ≤ x → x < y → f x < f y
  central : ∀ {x y : ℝ}, x ∈ Icc p q → y ∈ Icc p q → f x = f y

variable {f : ℝ → ℝ} {p q : ℝ}

theorem MinimumBand.le (hf : MinimumBand f p q) (hx : x ∈ Icc p q) (y : ℝ) :
    f x ≤ f y := by
  rcases lt_or_ge y p with h|h
  · rw [hf.central hx (left_mem_Icc.mpr hf.ordered)]
    exact (hf.below h le_rfl).le
  rcases lt_or_ge q y with h'|h'
  · rw [hf.central hx (right_mem_Icc.mpr hf.ordered)]
    exact (hf.above le_rfl h').le
  exact (hf.central hx ⟨h,h'⟩).le

theorem MinimumBand.clipped (hf : MinimumBand f p q) (hab : a ≤ b) (u : ℝ) :
    IsMinOn f (Icc a b) u ∧ u ∈ Icc a b ↔ u ∈ Icc (clip a b p) (clip a b q) := by
  rw [isMinOn_iff]
  constructor
  · rintro ⟨hm,hu⟩
    constructor
    · by_contra! h
      have hh := lt_min_iff.mp h
      have hp := (lt_max_iff.mp hh.2).resolve_left hu.1.not_gt
      have he : clip a b p ≤ p := by
        rw [clip,max_eq_right (hu.1.trans hp.le)]
        exact min_le_right _ _
      exact (hf.below h he).not_ge (hm _ (clip_mem hab p))
    by_contra! h
    have hh := (min_lt_iff.mp h).resolve_left hu.2.not_gt
    have hq := (max_lt_iff.mp hh).2
    have he : q ≤ clip a b q := le_min (hq.le.trans hu.2) (le_max_right _ _)
    exact (hf.above he h).not_ge (hm _ (clip_mem hab q))
  intro hu
  have ha := (clip_mem hab p).1.trans hu.1
  have hb := hu.2.trans (clip_mem hab q).2
  refine ⟨?_,ha,hb⟩
  intro v hv
  rcases lt_or_ge u p with h|h
  · have he : u = b := by
      rcases min_le_iff.mp hu.1 with h'|h'
      · exact le_antisymm hb h'
      exact False.elim (h.not_ge ((le_max_right _ _).trans h'))
    rcases (hv.2.trans_eq he.symm).eq_or_lt with h'|h'
    · exact le_of_eq (congrArg f h'.symm)
    exact (hf.below h' h.le).le
  rcases lt_or_ge q u with h'|h'
  · have he : u = a := by
      have hi := (le_min_iff.mp hu.2).2
      exact le_antisymm ((le_max_iff.mp hi).resolve_right h'.not_ge) ha
    rcases (he.trans_le hv.1).eq_or_lt with hu'|hu'
    · exact le_of_eq (congrArg f hu')
    exact (hf.above h'.le hu').le
  exact hf.le ⟨h,h'⟩ v

theorem read_band (hr : 0 ≤ r) (hj : A.balance r j) :
    MinimumBand (A.readWidth r) j j := by
  refine ⟨le_rfl,?_,?_,?_⟩
  · intro x y he hy
    have hu := (A.compare_left (sub_le_sub hy (le_refl r))).1
    have hv := (A.compare_right (add_le_add hy (le_refl r))).1
    have hp := A.width_pos_read hr j
    rw [readWidth,← hj,max_self] at hp
    have hl := left_strict (show x-r < y-r by linarith only [he]) (hp.trans_le hu)
    rw [readWidth,max_eq_left (hv.trans (hj.symm.le.trans hu))]
    exact lt_max_of_lt_left hl
  · intro x y he hy
    have hu := (A.compare_left (sub_le_sub he (le_refl r))).1
    have hv := (A.compare_right (add_le_add he (le_refl r))).1
    have hp := A.width_pos_read hr j
    rw [readWidth,hj,max_self] at hp
    have hl := right_strict (show x+r < y+r by linarith only [hy]) (hp.trans_le hv)
    rw [readWidth,max_eq_right (hu.trans (hj.le.trans hv))]
    exact lt_max_of_lt_right hl
  intro x y hx hy
  exact congrArg _ ((le_antisymm hx.2 hx.1).trans (le_antisymm hy.1 hy.2))

theorem fixed_band (A : Mount) (hr : 0 ≤ r) :
    MinimumBand (A.fixedWidth r) (A.first r) (A.last r) := by
  rcases lt_trichotomy r A.L with h|h|h
  · rw [first,last,ite_eq_left h,ite_eq_left h.le]
    refine ⟨le_rfl,?_,fun h₁ h₂ => above_curve hr h₁ h₂,?_⟩
    · intro x y he hy
      rcases le_total y A.L with ha|ha
      · exact below_curve hr hy ha he
      exact interior_low hr hy ha h he
    intro x y hx hy
    exact congrArg _ ((le_antisymm hx.2 hx.1).trans (le_antisymm hy.1 hy.2))
  · rw [first,last,ite_eq_right (not_lt.mpr h.ge),ite_eq_left h.le]
    refine ⟨min_le_right _ _,fun he hy => below_curve hr
      (hy.trans (min_le_right _ _)) (hy.trans (min_le_left _ _)) he,
      fun h₁ h₂ => above_curve hr h₁ h₂,?_⟩
    intro x y hx hy
    rcases le_total A.L (A.switch r) with hu|hu
    · rw [min_eq_left hu] at hx hy
      exact le_antisymm (whole_plateau hr hx.2 hx.1 h y) (whole_plateau hr hy.2 hy.1 h x)
    rw [min_eq_right hu] at hx hy
    exact congrArg _ ((le_antisymm hx.2 hx.1).trans (le_antisymm hy.1 hy.2))
  rw [first,last,ite_eq_right (not_lt.mpr h.le),ite_eq_right h.not_ge]
  refine ⟨le_rfl,fun he hy => below_curve hr (hy.trans (min_le_right _ _))
    (hy.trans (min_le_left _ _)) he,?_,?_⟩
  · intro x y hx he
    rcases le_total (A.switch r) x with hu|hu
    · exact above_curve hr hu he
    rcases min_le_iff.mp hx with ha|ha
    · exact interior_high hr hu ha h he
    exact above_curve hr ha he
  intro x y hx hy
  exact congrArg _ ((le_antisymm hx.2 hx.1).trans (le_antisymm hy.1 hy.2))

theorem all_choices (hr : 0 ≤ r) (hj : A.balance r j) : A.optima r j := by
  intro a b hab u
  refine ⟨?_,(A.fixed_band hr).clipped hab u⟩
  rw [(read_band hr hj).clipped hab u]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

end Fusion.Geometry.Mount
