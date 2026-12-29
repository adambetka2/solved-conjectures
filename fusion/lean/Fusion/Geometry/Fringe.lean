module

public import Fusion.Geometry.LabelBands
public import Fusion.Transport.SourceOrder

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Source

open Transport Set

def shifted (c : Cell) (δ : ℝ) : Cell :=
  ⟨c.a, c.R + |δ|, c.Q, c.p, c.b, c.w, c.d - δ, c.Q, 0,
    c.layer, add_pos_of_pos_of_nonneg c.span (abs_nonneg δ), c.depth, c.width, c.thickness,
    by linarith [abs_sub c.d δ, c.insideX], by simp [abs_of_pos c.depth]⟩

theorem shift_average (c : Cell) (δ : ℝ) (f : ℝ → ℝ) :
    (shifted c δ).incident f = c.incident (fun x => f (x - δ)) := by
  unfold Cell.incident spread
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [shifted]
  congr 2 <;> apply intervalIntegral.integral_congr <;> intro s _ <;> ring_nf

theorem slice_mass (c : Cell) (δ : ℝ) {ρ h k : ℝ} (hρ : 0 < ρ) (hh : h ∈ Ioc 0 1) (hk : 0 < k)
    (hw : labelWidth c h k) (hm : 2 * ρ ≤ c.Q * k) :
    c.incident (fun x => lowLabel ρ ((x - δ) * c.Q)) ≤ h := by
  have he := (label_upper (c := shifted c δ) hρ hh.1 hk hw).1 (by
    simp only [shifted, abs_zero, zero_mul, sub_zero, abs_of_pos c.depth]
    exact hm)
  rw [Cell.labelMass, shift_average] at he
  simpa only [Cell.sourceY, shifted, zero_mul, sub_zero] using he

theorem corner_weight {c : Cell} {ρ x : ℝ} (hρ : 0 < ρ) (hx : |x - c.d| ≤ c.w + c.b) :
    lowLabel ρ (c.R * c.Q - |x * c.sourceY x|) ≤
      lowLabel ρ ((x - c.R) * c.Q) + lowLabel ρ ((x - -c.R) * c.Q) := by
  obtain ⟨hr, hq⟩ := c.in_cell hx
  have he : |(|x| - c.R) * c.Q| ≤ |c.R * c.Q - abs (x * c.sourceY x)| := by
    rw [abs_mul, abs_of_pos c.depth, abs_of_nonpos (sub_nonpos.mpr hr), abs_mul x]
    apply le_trans _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_left hq (abs_nonneg x)]
  have hu : lowLabel ρ (c.R * c.Q - |x * c.sourceY x|) ≤ lowLabel ρ ((|x| - c.R) * c.Q) :=
    max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_left (div_le_div_of_nonneg_right he hρ.le) _))
  rcases le_total 0 x with hs | hs
  · rw [abs_of_nonneg hs] at hu
    exact hu.trans (le_add_of_nonneg_right (le_max_left _ _))
  · rw [abs_of_nonpos hs, show -x - c.R = -(x - -c.R) by ring, neg_mul] at hu
    unfold lowLabel at *
    rw [abs_neg] at hu
    exact hu.trans (le_add_of_nonneg_left (le_max_left _ _))

theorem corner_bound {c : Cell} {ρ h k : ℝ} (hρ : 0 < ρ) (hh : h ∈ Ioc 0 1) (hk : 0 < k)
    (hw : labelWidth c h k) (hm : 2 * ρ ≤ c.Q * k) : c.cornerMass ρ ≤ 2 * h := by
  have ht (δ : ℝ) : Continuous (fun x => lowLabel ρ ((x - δ) * c.Q)) := by
    unfold lowLabel
    fun_prop
  have he := c.incident_compare (f := fun x => lowLabel ρ (c.R * c.Q - |x * c.sourceY x|))
    (by unfold lowLabel Cell.sourceY; fun_prop) ((ht c.R).add (ht (-c.R)))
    (fun _ hx => corner_weight hρ hx)
  change _ ≤ c.incident (fun x => lowLabel ρ ((x - c.R) * c.Q) + lowLabel ρ ((x - -c.R) * c.Q)) at he
  rw [c.incident_add (ht _) (ht _)] at he
  rw [two_mul]
  exact he.trans (add_le_add (slice_mass c _ hρ hh hk hw hm) (slice_mass c _ hρ hh hk hw hm))

end Fusion.Geometry.Source
