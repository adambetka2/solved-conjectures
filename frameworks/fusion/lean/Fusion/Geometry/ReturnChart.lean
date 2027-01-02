module

public import Fusion.Geometry.Arrival
public import Fusion.Geometry.PhaseInverse
public import Fusion.Geometry.BentMatch

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real

variable {K k X Y H : ℝ}

theorem branch_range (hk : k ∈ Ioc 0 K) (h : K * H ≤ 1 / 2) (hs : |X + Y| ≤ H) :
    |k * (X + Y)| ≤ 1 / 2 := by
  rw [abs_mul, abs_of_pos hk.1]
  exact (mul_le_mul hk.2 hs (abs_nonneg _) (hk.1.le.trans hk.2)).trans h

theorem return_error (hk : k ∈ Ioc 0 K) (h : K * H ≤ 1 / 2) (hs : |X + Y| ≤ H) :
    |unbend k X Y| ≤ K ^ 2 * H ^ 3 := by
  have ha := branch_range hk h hs
  have he := phase_inverse ha (y := 0) (by simp)
  have hh : |arcsin (k * (X + Y))| ≤ 2 * (k * H) := by
    simp only [sub_zero, sin_zero, abs_mul, abs_of_pos hk.1] at he
    exact he.trans (by gcongr; exact hk.1.le)
  have hu := abs_sub_sin_le (arcsin (k * (X + Y)))
  rw [sin_arcsin (by linarith [abs_le.mp ha]) (by linarith [abs_le.mp ha])] at hu
  have hp := hk.1
  have hn := (abs_nonneg _).trans hs
  rw [unbend,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2), div_sub' hp.ne',
    abs_div,abs_of_pos hp]
  calc
    _ ≤ (2 * (k * H)) ^ 3 / 6 / k / 2 := by gcongr; exact hu.trans (by gcongr)
    _ = (2 / 3) * k ^ 2 * H ^ 3 := by field_simp; ring
    _ ≤ 1 * K ^ 2 * H ^ 3 := by gcongr <;> first | exact hk.2 | norm_num
    _ = _ := by ring

namespace Magnet

variable (B : Magnet)

theorem back_raw (X Y : ℝ) :
    B.X₀ (B.backX X Y) (B.backY X Y) = X + unbend B.k X Y ∧
    B.Y₀ (B.backX X Y) (B.backY X Y) = Y + unbend B.k X Y := by
  unfold X₀ Y₀ coordinate stable backY backX translation
  constructor <;> field_simp <;> ring

theorem back_chart (hk : 0 < B.k) (ha : |B.k * (X + Y)| ≤ 1 / 2) :
    B.X (B.backX X Y) (B.backY X Y) = X ∧
    B.Y (B.backX X Y) (B.backY X Y) = Y ∧ 0 < B.h (B.backX X Y) (B.backY X Y) := by
  have he : B.k * (X + unbend B.k X Y + (Y + unbend B.k X Y)) = arcsin (B.k * (X + Y)) := by
    unfold unbend
    field_simp
    ring
  have hh := phase_arcsin ha
  have hh' := one_sub_sq_div_two_le_cos (x := arcsin (B.k * (X + Y)))
  have hp : 0 < cos (arcsin (B.k * (X + Y))) := by
    nlinarith [sq_le_sq.mpr (hh.trans (le_abs_self _))]
  unfold Magnet.X Magnet.Y h bentX bentY bend
  rw [(B.back_raw X Y).1, (B.back_raw X Y).2, he,
    sin_arcsin (by linarith [abs_le.mp ha]) (by linarith [abs_le.mp ha])]
  refine ⟨?_,?_,hp⟩ <;> field_simp <;> ring

end Magnet

theorem dipole_bound {S : Section} {A Z u : ℝ} (k : ℝ)
    (hs : S.state S.M A Z) (hu : |u| ≤ S.I) :
    |(Magnet.mk k S.M A Z u).translation| ≤ S.dipoleCap := by
  have hm := S.nonneg
  have hm' : 0 ≤ 1 - S.M ^ 2 := by nlinarith [S.small]
  have hs' := S.normal
  simp only [Magnet.translation, Section.dipoleCap]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_of_nonneg hm']
    exact (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [sq_nonneg S.M])).trans hs.2.1
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * S.M)]
    gcongr; exact hs.2.2
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1 + S.M)]
    gcongr

end Fusion.Geometry
