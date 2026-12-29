module

public import Fusion.Transport.LabelTail
public import Fusion.Geometry.Flight

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

theorem cubic_tail (B : FlightBox) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Cell) (F : Flux S) (k θ e β ω : ℝ), B.contains S k θ →
      F.turns k θ e β ω B.Ω → β^3*F.lowHeat B.l ≤ C := by
  obtain ⟨C,hC,h⟩ := low_exposure B.R B.Q B.Θ B.Ω B.K B.l
    B.span B.depth B.guide B.drive B.layer B.pad
  let δ := B.l^2/2
  have hd : 0 < δ := div_pos (sq_pos_of_pos B.pad) (by norm_num)
  let c := gainFloor B.R B.Q B.Θ
  let η := gapSlope B.R B.Q δ
  let D := gapRate B.R B.Q B.Θ B.K δ
  have hc : 0 < c := gain_floor_pos B.R B.Q B.guide
  have hη : 0 < η := (gap_parameters B.span B.Q B.guide B.layer hd).1
  have hD : 0 < D := (gap_parameters B.span B.Q B.guide B.layer hd).2
  let L := 2*(streamCost B.R B.Q B.K+rateCost B.R B.Q B.Ω B.K/η)/c
  have hL : 0 < L := by
    have := B.span
    have := B.drive
    unfold L streamCost rateCost
    positivity
  let b := D*δ/2
  have hb : 0 < b := div_pos (mul_pos hD hd) (by norm_num)
  refine ⟨max (L*C) (1/(η*D*c*b)),lt_max_of_lt_left (mul_pos hL hC),?_⟩
  intro S F k θ e β ω ha hf
  obtain ⟨hs,hs',hl,hv,hθ,hp⟩ := ha
  have hβ := hf.2.1
  rcases le_total β L with hm|hm
  · have hi := h S F k θ e β ω hs hs' hl hv hθ hp hf
    refine le_max_of_le_left ?_
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left hi hβ).trans (mul_le_mul_of_nonneg_right hm hC.le)
  refine le_max_of_le_right ?_
  have he (x : ℝ) (hx : |x-S.d| ≤ S.w+S.b) : -1*sampleLabel S k x ≤ -δ-δ := by
    obtain ⟨hu,_,hy,_⟩ := hp x hx
    have hh := pad_product B.pad hu hy
    change 2*δ ≤ sampleLabel S k x at hh
    linarith only [hh]
  have hi := gap_exit B.R B.Q B.Θ B.Ω B.K B.span B.depth B.guide B.drive B.layer
    S F k θ e β ω hs hs' hl hv hθ hf (-1) (-δ) δ (by norm_num) hd he ((div_le_iff₀ hc).mp hm)
  have hj : η*D*c*β^2*F.pastHeat (-1) (-δ) ≤ exp (-β*D*δ/2) :=
    (le_add_of_nonneg_left (F.labels_nonneg _)).trans hi
  rw [show -β*D*δ/2 = -(β*b) by unfold b; ring,exp_neg] at hj
  have ht : β*b ≤ exp (β*b) := by linarith only [add_one_le_exp (β*b)]
  have hh := mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr (exp_pos (β*b)).le)
  rw [mul_inv_cancel₀ (exp_pos _).ne'] at hh
  have hu := (mul_le_mul_of_nonneg_left hj (mul_nonneg hβ hb.le)).trans hh
  change β*b*(η*D*c*β^2*F.pastHeat (-1) (-(B.l^2/2))) ≤ 1 at hu
  rw [F.past_low] at hu
  rw [le_div_iff₀ (by positivity)]
  linarith only [hu]

end Dispersion

end Fusion.Transport
