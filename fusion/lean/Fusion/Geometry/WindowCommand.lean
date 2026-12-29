module

public import Fusion.Geometry.WindowMeter
public import Fusion.Geometry.PilotPolicy

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Deployment

open Set Real Transport Island

open MeasureTheory CellTest Flight Strip Pilot

variable {c : Cell} {T : Rig} {F : Flux c} {v : Flow c} {p : Trial T}
    {k θ β u ω j y : ℝ}

def allowance (T : Rig) : ℝ := response T*(1/16+1/50)+1/180+1/100

theorem pilot_accuracy (ht : eligible T) (hβ : β ∈ Icc (40:ℝ) 50)
    (hω : |ω| ≤ 1/2) (hy : readout T β ω y) :
    |response T*ω-β*(y-datum T)| ≤ allowance T := by
  obtain ⟨w,p,hs,hh⟩ := hy
  obtain ⟨_,_,_,_,_,hp,_⟩ := record_bounds ht hβ (hω.trans (by norm_num)) hs
  have hb : 0 < β := by linarith only [hβ.1]
  have hd : 0 ≤ response T := le_trans (by norm_num : (0:ℝ) ≤ 1/6) (signal_range ht).1
  have he : |β*(y-right p.μ p.r)| ≤ 1/100 := by
    rw [abs_mul,abs_of_pos hb]
    exact (mul_le_mul hβ.2 hh (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  rw [abs_le,allowance]
  constructor <;> linarith only [abs_le.mp hp,abs_le.mp he,mul_le_mul_of_nonneg_left hω hd]

theorem pilot_drive (ht : eligible T) (hβ : β ∈ Icc (40:ℝ) 50)
    (hω : |ω| ≤ 1/2) (hy : readout T β ω y) :
    let j := setting T β y
    |j| ≤ 1/2 ∧ |ω+j| ≤ 3/16 ∧ response T*|ω+j| ≤ allowance T := by
  have hd : 0 < response T := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/6) (signal_range ht).1
  have hx : |response T*ω| ≤ response T*(1/2)+allowance T := by
    rw [abs_mul,abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left hω hd.le).trans (le_add_of_nonneg_right
      (by unfold allowance; positivity))
  have hh := Pilot.trim_command hd (by norm_num) hx (pilot_accuracy ht hβ hω hy)
  rw [← mul_add,abs_mul,abs_of_pos hd] at hh
  refine ⟨by rw [setting,abs_neg]; exact trim_range (by norm_num) _,?_,hh⟩
  apply le_of_mul_le_mul_left _ hd
  refine hh.trans ?_
  unfold allowance
  linarith only [(signal_range ht).1]

theorem production (ht : eligible T) (hβ : β ∈ Icc (40:ℝ) 50)
    (hu : |u| ≤ 3/16) (he : response T*|u| ≤ allowance T) {w : Flow T.c}
    (hs : shot T β u w p) : covered T β p := by
  obtain ⟨_,_,_,_,_,hr,hl,_⟩ := record_bounds ht hβ (hu.trans (by norm_num)) hs
  have hd := signal_range ht
  have hd' : 0 < response T := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/6) hd.1
  have hb : 0 < β := by linarith only [hβ.1]
  have hh : |response T*u| ≤ allowance T := by rwa [abs_mul,abs_of_pos hd']
  have hi : response T*(|u|/8+1/50)+1/180+allowance T ≤ 1/16 := by
    unfold allowance at he ⊢
    linarith only [hd.2,he]
  have ha (a b : ℝ) (h : β*(a-b) ≤ 1/16) : a ≤ b+1/(16*β) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [h]
  exact ⟨ha _ _ (by linarith only [hi,(abs_le.mp hr).2,(abs_le.mp hh).2]),
    ha _ (1-datum T) (by linarith only [hi,(abs_le.mp hl).2,(abs_le.mp hh).1])⟩

theorem blind_caps (ht : eligible T) (hβ : β ∈ Icc (40:ℝ) 50)
    (hu : |u| ≤ 1) {w : Flow T.c} (hs : shot T β u w p) :
    (1/2 ≤ u → datum T+1/(16*β) < right p.μ p.r) ∧
    (u ≤ -(1/2) → 1-datum T+1/(16*β) < left p.μ p.r) := by
  obtain ⟨_,_,_,_,_,hr,hl,_⟩ := record_bounds ht hβ hu hs
  have hd := (signal_range ht).1
  have hd' : 0 < response T := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/6) hd
  have hb : 0 < β := by linarith only [hβ.1]
  have ha (a b : ℝ) (h : 1/16 < β*(a-b)) : b+1/(16*β) < a := by
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
    linarith only [h]
  constructor
  · intro hh
    rw [abs_of_nonneg (by linarith only [hh] : 0 ≤ u)] at hr
    apply ha
    linarith only [hd,(abs_le.mp hr).1,mul_le_mul_of_nonneg_left hh hd'.le]
  intro hh
  rw [abs_of_nonpos (by linarith only [hh] : u ≤ 0)] at hl
  apply ha
  linarith only [hd,(abs_le.mp hl).1,mul_le_mul_of_nonneg_left hh hd'.le]

theorem fixed_failure (ht : eligible T) (hβ : β ∈ Icc (40:ℝ) 50) (hj : |j| ≤ 1/2) :
    ∃ ω, |ω| = 1/2 ∧ ∀ v p, shot T β (ω+j) v p → exceeds T β ω p := by
  rcases le_total 0 j with h|h
  · have hh : |1/2+j| ≤ 1 := abs_le.mpr (by constructor <;> linarith only [abs_le.mp hj])
    refine ⟨1/2,by norm_num,fun w p hs => ⟨fun _ => ?_,by norm_num⟩⟩
    exact (blind_caps ht hβ hh hs).1 (by linarith)
  have hh : |-(1/2)+j| ≤ 1 := abs_le.mpr (by constructor <;> linarith only [abs_le.mp hj])
  refine ⟨-(1/2),by norm_num,fun w p hs => ⟨by norm_num,fun _ => ?_⟩⟩
  exact (blind_caps ht hβ hh hs).2 (by linarith)

end Fusion.Geometry.Deployment
