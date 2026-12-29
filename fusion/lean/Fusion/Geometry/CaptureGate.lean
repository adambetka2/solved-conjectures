module

public import Fusion.Geometry.PlateCapture
public import Fusion.Transport.SmoothLength

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {c : Cell} {F : Flux c} {d : DriveRange} {v : Flow c} {M : Margins}
    {k θ β ω e b w x y q r : ℝ}

def incline (r : ℝ) (n : ℕ) (x : ℝ) : ℝ := 1-(r/x)^n

def inlet (r : ℝ) (n : ℕ) (x : ℝ) : ℝ := rise 3 (incline r n (Island.level (r/2) x))

theorem inlet_smooth (hr : 0 < r) (n : ℕ) : ContDiff ℝ 2 (inlet r n) :=
  (rise_smooth le_rfl).comp (contDiff_const.sub
    ((contDiff_const.div (level_smooth (r/2)) fun x => (level_pos (by positivity) x).ne').pow n))

theorem inlet_range (hr : 0 < r) (n : ℕ) (x : ℝ) : 0 ≤ inlet r n x ∧ inlet r n x ≤ 1 := by
  have hh : 0 < Island.level (r/2) x := level_pos (by positivity) x
  exact ⟨pow_nonneg (le_max_right _ _) _,pow_le_one₀ (le_max_right _ _)
    (max_le (sub_le_self _ (by positivity)) zero_le_one)⟩

theorem inlet_zero (hr : 0 < r) (n : ℕ) (hx : x ≤ r) : inlet r n x = 0 := by
  have hl : Island.level (r/2) x ≤ r := by
    have hh := step_range (2*x/(r/2)-1)
    unfold Island.level
    linarith only [mul_nonneg (sub_nonneg.mpr hh.2) hr.le,mul_le_mul_of_nonneg_left hx hh.1]
  have hu : incline r n (Island.level (r/2) x) ≤ 0 :=
    sub_nonpos.mpr (one_le_pow₀ ((one_le_div (level_pos (by positivity) _)).mpr hl))
  simp [inlet,rise,max_eq_right hu]

theorem inlet_active (hr : 0 < r) (n : ℕ) (hx : r ≤ x) :
    inlet r n =ᶠ[𝓝 x] rise 3 ∘ incline r n := by
  filter_upwards [lt_mem_nhds (show r/2 < x by linarith only [hr,hx])] with y hy
  rw [inlet,level_eq (by positivity) hy.le]
  rfl

theorem inlet_feed (hm : M.valid) (hx : M.l ≤ x) :
    1-M.back ≤ inlet M.α M.n x := by
  have hr := hm.1
  have hl := hm.2.1
  have hn := hr.trans_le (hl.trans hx)
  have he := (inlet_active hr M.n (hl.trans hx)).eq_of_nhds
  have hu : (M.α/x)^M.n ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hn).mpr (hl.trans hx))
  have hd := pow_le_pow_left₀ (by positivity : 0 ≤ M.α/x)
    (div_le_div_of_nonneg_left hr.le (hr.trans_le hl) hx) M.n
  rw [he,Function.comp_apply,rise,incline,max_eq_left (sub_nonneg.mpr hu),Margins.back]
  linarith only [hd,sq_nonneg ((M.α/x)^M.n),
    mul_le_mul_of_nonneg_left hu (sq_nonneg ((M.α/x)^M.n))]

end Fusion.Geometry.Flight
