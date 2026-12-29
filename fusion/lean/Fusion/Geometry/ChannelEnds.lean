module

public import Fusion.Geometry.CalibrationSpots
public import Fusion.Geometry.LabelReading

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Detector

open Set

variable {J : Detector} {D : Hardware} {K V : ℝ} {B : Magnet}

theorem first_edge (J : Detector) (i : J.Channel) :
    J.weight i-J.bias = J.level i.castSucc - J.δ := by
  simp only [weight,bias,span,level,Fin.val_castSucc]
  ring

theorem last_edge (J : Detector) (i : J.Channel) :
    J.weight i+J.bias = J.level i.succ + J.δ := by
  simp only [weight,bias,span,level,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  linarith [J.partition]

theorem cut_gap (J : Detector) (i : J.Channel) :
    J.level i.succ-J.level i.castSucc = 2*J.radius := by
  simp only [level,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  ring

theorem bin_of_cut (hd : J.δ < J.A) (i : J.Channel) {t : ℝ}
    (ht : t ∈ Ico (J.level i.castSucc) (J.level i.succ)) : J.index t = i := by
  let x := (J.n + 1 : ℝ) * (t + J.A - J.δ) / (2 * (J.A-J.δ))
  have hr : 0 < 2*J.radius := mul_pos (by norm_num)
    (div_pos (sub_pos.mpr hd) (by positivity))
  have hx : 2*J.radius*x = t+J.A-J.δ := by
    have := sub_pos.mpr hd
    unfold radius x
    field_simp
  have h₁ : i.val ≤ x := by
    apply le_of_mul_le_mul_left _ hr
    have := ht.1
    simp only [level,Fin.val_castSucc] at this
    linarith
  have h₂ : x < (i.val:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left _ hr.le
    have := ht.2
    simp only [level,Fin.val_succ,Nat.cast_add,Nat.cast_one] at this
    linarith
  have h₀ : 0 ≤ x := (Nat.cast_nonneg _).trans h₁
  apply Fin.ext
  change min J.n ⌊x⌋₊ = i.val
  rw [(Nat.floor_eq_iff h₀).mpr ⟨h₁,h₂⟩,min_eq_right (Nat.le_of_lt_succ i.isLt)]

theorem spot_at (hr : D.receives K V B 1) (ha : J.A = D.P.R * D.C.Q) (hd : J.δ < J.A)
    (i : J.Channel) {t l : ℝ} (ht : t ∈ Ico (J.level i.castSucc) (J.level i.succ))
    (hl : |t-l| ≤ J.δ) :
    ∃ f, (J.possible D V B f ∧ J.optimal D B f.seen = i) ∧ D.P.R * f.z = l := by
  have h₁ := (J.level_range i.castSucc).1.trans ht.1
  have h₂ := ht.2.le.trans (J.level_range i.succ).2
  have ht' : |t| ≤ J.A := by rw [abs_le]; constructor <;> linarith [J.error.1]
  have hl' : |l| ≤ J.A := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hl).1,(abs_le.mp hl).2]
  obtain ⟨z,y,hz,hz',_⟩ := locate hr ha hl'
  obtain ⟨z',y',hu,_,hu'⟩ := locate hr ha ht'
  refine ⟨⟨z,y,y'⟩,⟨⟨hz,⟨z',hu⟩,?_⟩,?_⟩,hz'⟩
  · change |position D B y'-D.P.R*z| ≤ J.δ
    rw [hu',hz']
    exact hl
  · change J.index (position D B y') = i
    rw [hu']
    exact bin_of_cut hd i ht

theorem lit_ends (hr : D.receives K V B 1) (ha : J.A = D.P.R * D.C.Q) (hd : J.δ < J.A)
    {u : ℝ} (hu : 0 < u) (hv : u ≤ J.radius) :
    ∃ f h, J.lit D V B f (-D.P.R) ∧ J.lit D V B h D.P.R ∧
      (∀ i, D.P.R * (f i).z = J.weight i-J.bias) ∧
      (∀ i, D.P.R * (h i).z = J.weight i+J.bias-u) := by
  have hf (i : J.Channel) :
      ∃ s, (J.possible D V B s ∧ J.optimal D B s.seen = i) ∧
        D.P.R*s.z = J.weight i-J.bias := by
    refine spot_at hr ha hd i (t := J.level i.castSucc) ⟨le_rfl,?_⟩ ?_
    · linarith [J.cut_gap i]
    · rw [J.first_edge,sub_sub_cancel,abs_of_nonneg J.error.1]
  have hh (i : J.Channel) :
      ∃ s, (J.possible D V B s ∧ J.optimal D B s.seen = i) ∧
        D.P.R*s.z = J.weight i+J.bias-u := by
    refine spot_at hr ha hd i (t := J.level i.succ-u) ⟨?_,by linarith⟩ ?_
    · linarith [J.cut_gap i]
    · rw [J.last_edge,abs_le]
      constructor <;> linarith [J.error.1]
  choose f hf₁ hf₂ using hf
  choose h hh₁ hh₂ using hh
  exact ⟨f,h,⟨by rw [abs_neg,abs_of_pos D.P.span],hf₁⟩,
    ⟨(abs_of_pos D.P.span).le,hh₁⟩,hf₂,hh₂⟩

end Fusion.Geometry.Detector
