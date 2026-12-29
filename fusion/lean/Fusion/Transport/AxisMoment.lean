module

public import Fusion.Transport.GuideBound

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open CellTest

variable {S : Cell} {K : Coefficients S} {F : Flux S} {θ Θ σ : ℝ}

theorem Flux.output_x (F : Flux S) (f : ℝ → ℝ) :
    F.output (fun z => f z.1) = F.outX f := by
  simp only [Flux.output,Flux.outX,trace_const]
  ring

theorem Flux.output_y (F : Flux S) (f : ℝ → ℝ) :
    F.output (fun z => f z.2) = F.outY f := by
  simp only [Flux.output,Flux.outY,trace_const]
  ring

theorem Flux.net_affine (hs : F.steady K) {f : ℝ → ℝ} (hf : Continuous f) (p q : ℝ) :
    F.net (fun z => p + q * f z.1) = q * (F.outX f - S.incident f) := by
  have hc : Continuous (fun z : ℝ × ℝ => f z.1) := hf.comp continuous_fst
  have he : Continuous (q • (fun z : ℝ × ℝ => f z.1)) := continuous_const.mul hc
  change F.net ((fun _ => p) + q • (fun z => f z.1)) = _
  rw [F.net_add continuous_const he, F.net_scale, Flux.net, Flux.net, F.output_x,
    Flux.output_const hs, input, input, S.incident_const]
  ring

namespace Axis

def filled (S : Cell) (σ : ℝ) : Test := fun z => blend S σ z.1

def deficit (S : Cell) : Test := fun z => loss S z.1

theorem filled_cont (S : Cell) (σ : ℝ) : Continuous (filled S σ) :=
  (blend_continuous S σ).comp continuous_fst

theorem deficit_cont (S : Cell) : Continuous (deficit S) := (loss_continuous S).comp continuous_fst

theorem filled_error (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) (hb : branch σ) :
    |F.net (filled S σ)| ≤ 3*Θ*reserve S.R S.Q Θ/S.N := by
  have h := hθ.trans ht
  have hn := S.N_pos
  have hc := (angle_smooth S.a).continuous
  by_cases hh : σ = 0
  · rw [show filled S σ = (fun _ => 1) by ext; simp [filled,blend,hh],
      Flux.net, Flux.output_const hs, input, S.incident_const, sub_self, abs_zero]
    unfold reserve
    positivity
  have he : |σ| = 1 := by rcases hb with rfl | rfl | rfl <;> norm_num at *
  have hf : filled S σ = fun z => 1/2 + σ/(2*S.N)*angle S.a z.1 := by
    funext z
    simp only [filled,blend,hh,ite_false,j]
    ring
  rw [hf, Flux.net_affine hs hc, abs_mul, abs_div, he, abs_of_pos (by positivity : 0 < 2*S.N)]
  have he' := (signed_moment hθ ht hk hv hs).1
  have hp := (abs_nonneg _).trans he'
  refine (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 1/(2*S.N))).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hn]
  linarith only [mul_nonneg hp hn.le]

theorem deficit_error (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) :
    F.output (deficit S) ≤ S.incident (loss S) + 6*Θ*reserve S.R S.Q Θ/S.N := by
  have hn := S.N_pos
  have he := (signed_moment hθ ht hk hv hs).2
  have hf : deficit S = fun z => 1 + (-1/S.N^2) * (angle S.a z.1)^2 := by
    funext z
    simp only [deficit,loss,j]
    ring
  have hc : Continuous (fun x => angle S.a x ^ 2) := (angle_smooth S.a).continuous.pow 2
  rw [← sub_le_iff_le_add', show S.incident (loss S) = input S (deficit S) from rfl, ← Flux.net,
    hf, Flux.net_affine hs hc, ← Cell.momentX]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hn]
  linarith only [mul_le_mul_of_nonneg_right he hn.le]

theorem filled_edge (S : Cell) {x : ℝ} (hb : branch σ) (hx : |x| = S.R) :
    blend S σ x = Gate.flag σ x := by
  have hd : |j S x| = 1 := by
    rw [j, abs_div, abs_of_pos S.N_pos, ← angle_abs S.layer, hx, ← Cell.N, div_self S.N_pos.ne']
  have he := blend_bound hb hx.le
  rw [loss, ← sq_abs (j S x), hd, one_pow, sub_self] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

end Axis

end Fusion.Transport
