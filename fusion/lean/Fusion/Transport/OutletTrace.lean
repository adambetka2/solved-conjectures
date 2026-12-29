module

public import Fusion.Transport.ShearHeat

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Gate Geometry Set

def signal (R ρ t H : ℝ) : ℝ → ℝ := trim ρ (spot R 1 t H)

variable {S : Cell} {F : Flux S} {n : ℕ} {k θ Θ ρ ν l ζ t H : ℝ}

theorem signal_smooth (R ρ t H : ℝ) : ContDiff ℝ 2 (signal R ρ t H) :=
  trim_smooth _ (spot_smooth _ _ _ _)

theorem signal_range (R ρ t H x : ℝ) : 0 ≤ signal R ρ t H x ∧ signal R ρ t H x ≤ 1 :=
  ⟨mul_nonneg (shutter_range _ _).1 (spot_range _ _ _ _ _).1,
    (trim_le _ (spot_range _ _ _ _ _).1).trans (spot_range _ _ _ _ _).2⟩

theorem signal_right (F : Flux S) (n : ℕ) (hρ : 0 < ρ) (t : ℝ) (hp : 0 < H) :
    F.output (marked (rightWeight n S.R S.Q ρ) (signal S.R ρ t H)) ≤
      F.openBand 1 (t/S.R-H) (t/S.R+H) := by
  let u := marked (rightWeight n S.R S.Q ρ) (signal S.R ρ t H)
  have hc : Continuous u := (marked_smooth (right_regular _ _ _ _) (signal_smooth _ _ _ _)).continuous
  have he (P : FiniteMeasure (Segment S.R)) (y : ℝ) (hy : |y| = S.Q) :
      trace P (fun x => u (x,y)) = 0 := by
    have hh : gapSq S.Q y = 0 := by rw [gapSq,← hy,sq_abs,sub_self]
    simp [u,marked,rightWeight,rightTest,tensor,hh,trace_const]
  have hn : trace F.minus (fun y => u (-S.R,y)) = 0 := by
    have hx := (face_power_off n S.depth hρ (neg_neg_of_pos S.span)).eq_of_nhds
    simp [u,marked,rightWeight,rightTest,tensor,hx,trace_const]
  have hl := F.open_lower 1 (t/S.R-H) (t/S.R+H) (window_smooth _ _ (H/2)).continuous
    (fun _ => (window_range _ _ _ _).2) (fun _ => window_out (by positivity))
  norm_num [oriented] at hl
  change F.output u ≤ _
  rw [Flux.output,he F.high S.Q (abs_of_pos S.depth),he F.low (-S.Q)
    (by rw [abs_neg,abs_of_pos S.depth]),hn,add_zero,add_zero,add_zero]
  refine le_trans (trace_mono F.plus (hc.comp (continuous_const.prodMk continuous_id))
    (window_smooth _ _ _).continuous ?_) hl
  intro y hy
  have hm := (outlet_bound n ρ (abs_of_pos S.span).le hy).1.2
  have ht := (signal_range S.R ρ t H (S.R*y)).1
  refine (mul_le_of_le_one_left ht hm).trans ((trim_le _ (spot_range _ _ _ _ _).1).trans ?_)
  rw [spot,labelWindow,one_mul,one_mul,mul_div_cancel_left₀ y S.span.ne']

theorem signal_wall (F : Flux S) (n : ℕ) (ρ t H : ℝ) :
    F.output (marked (wallWeight n S.R S.Q) (signal S.R ρ t H)) ≤ F.escape := by
  let u := marked (wallWeight n S.R S.Q) (signal S.R ρ t H)
  have hc : Continuous u := (marked_smooth (wall_regular _ _ _) (signal_smooth _ _ _ _)).continuous
  have he (P : FiniteMeasure (Segment S.Q)) (x : ℝ) (hx : |x| = S.R) :
      trace P (fun y => u (x,y)) = 0 := by
    have hh : gapSq S.R x = 0 := by rw [gapSq,← hx,sq_abs,sub_self]
    simp [u,marked,wallWeight,wallTest,tensor,hh,trace_const]
  have hw (P : FiniteMeasure (Segment S.R)) (y : ℝ) (hy : |y| = S.Q) :
      trace P (fun x => u (x,y)) ≤ load P := by
    have hb := trace_mono P (hc.comp (continuous_id.prodMk (continuous_const (y := y))))
      (continuous_const (y := 1)) fun x hx => (mul_le_of_le_one_left
        (signal_range S.R ρ t H (x*y)).1 (outlet_bound n ρ hx hy.le).2.2).trans
          (signal_range _ _ _ _ _).2
    rw [trace_const,mul_one] at hb
    exact hb
  change F.output u ≤ _
  rw [Flux.output,he F.plus S.R (abs_of_pos S.span),he F.minus (-S.R)
    (by rw [abs_neg,abs_of_pos S.span]),zero_add,zero_add]
  exact add_le_add (hw F.high _ (abs_of_pos S.depth))
    (hw F.low _ (by rw [abs_neg,abs_of_pos S.depth]))

end Island

end Fusion.Transport
