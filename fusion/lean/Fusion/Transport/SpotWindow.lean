module

public import Fusion.Transport.SlabFloor
public import Fusion.Transport.FoldEnvelope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Geometry CellTest Gate Filter Topology

variable {S : Cell} {F : Flux S} {k θ σ ρ s H R z x t : ℝ}

def spot (R σ t H : ℝ) : ℝ → ℝ :=
  labelWindow R σ (σ*t/R-H) (σ*t/R+H) (H/2)

def hot (S : Cell) (k θ ρ σ t H : ℝ) : Test :=
  marked (test S.R S.Q ρ σ k θ) (spot S.R σ t H)

theorem spot_smooth (R σ t H : ℝ) : ContDiff ℝ 2 (spot R σ t H) := label_smooth _ _ _ _ _

theorem hot_smooth (S : Cell) (k θ : ℝ) (hρ : 0 < ρ) (σ t H : ℝ) :
    ContDiff ℝ 2 (hot S k θ ρ σ t H) :=
  marked_smooth (test_smooth S.span S.depth hρ σ k θ) (spot_smooth _ _ _ _)

theorem spot_range (R σ t H x : ℝ) : 0 ≤ spot R σ t H x ∧ spot R σ t H x ≤ 1 :=
  window_range _ _ _ _

theorem oriented_distance (hr : 0 < R) (hb : σ = 1 ∨ σ = -1) (t x : ℝ) :
    |σ*x/R-σ*t/R| = |x-t|/R := by
  have he : |σ| = 1 := by rcases hb with rfl | rfl <;> norm_num
  rw [← sub_div,← mul_sub,abs_div,abs_of_pos hr,abs_mul,he,one_mul]

theorem spot_full (hr : 0 < R) (hb : σ = 1 ∨ σ = -1) (hp : 0 < H)
    (hx : |x-t| ≤ R*H/2) : spot R σ t H x = 1 := by
  have he : |σ*x/R-σ*t/R| ≤ H/2 := by
    rw [oriented_distance hr hb,div_le_iff₀ hr]
    linarith
  rw [abs_le] at he
  exact window_full (by positivity) (by linarith) (by linarith)

theorem spot_quiet (hr : 0 < R) (hb : σ = 1 ∨ σ = -1) (hp : 0 < H)
    (hx : R*H < |x-t|) : spot R σ t H =ᶠ[𝓝 x] fun _ => 0 := by
  have hc : Continuous fun y => |y-t| := (continuous_id.sub continuous_const).abs
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  have he : H < |σ*y/R-σ*t/R| := by
    rw [oriented_distance hr hb,lt_div_iff₀ hr,mul_comm]
    exact hy
  rw [spot,labelWindow]
  apply window_out (by positivity)
  intro h
  exact (not_le.mpr he) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem spot_out (ha : admissible S k θ) (hs : F.curvedSteady k θ) (hρ : 0 < ρ)
    (hb : σ = 1 ∨ σ = -1) (hp : 0 < H) (t : ℝ) :
    F.output (hot S k θ ρ σ t H) ≤ F.openBand σ (σ*t/S.R-H) (σ*t/S.R+H) := by
  have he := sub_nonneg.mp
    (face_gap ha hs hρ hb (spot_smooth S.R σ t H).continuous (spot_range _ _ _ _)).1
  have hd : (fun y => spot S.R σ t H (σ*S.R*y)) =
      window (σ*t/S.R-H) (σ*t/S.R+H) (H/2) := by
    funext y
    rw [spot,labelWindow,show σ*(σ*S.R*y)/S.R = y by
      have hr := S.span
      rcases hb with rfl | rfl <;> field_simp]
  rw [hd] at he
  exact he.trans (F.open_lower σ _ _ (window_smooth _ _ _).continuous
    (fun _ => (window_range _ _ _ _).2) (fun _ => window_out (by positivity)))

end Island

end Fusion.Transport
