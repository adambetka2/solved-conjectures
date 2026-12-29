module

public import Fusion.Transport.GapPrice

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set Classical CellTest

variable {S : Cell}

theorem gap_exit : GapExitTarget := by
  intro R Q Θ Ω K hr hq ht ho hk S F k θ e β ω hs hs' ha hv hc hf σ v δ he hd hp c η D hm
  obtain ⟨hl,hg⟩ := gap_parameters hr Q ht hk hd
  obtain ⟨hb,hm'⟩ := gap_price hr ht ho hk he hd hm
  have hm₀ : 0 < β*D := mul_pos hb hg
  have ht' := (tilted_exit R Q Θ Ω K hr hq ht ho hk S F k θ e β ω hs hs' ha hv hc hf
    (η*(β*D)) (σ*(β*D)) (v*(β*D)) (mul_pos hl hm₀) hm').1
  obtain ⟨hh,hj⟩ := F.past_le σ v hm₀
  have he' : η*D*c*β^2 = η*(β*D)*β*c := by ring
  have hc' : 0 < c := gain_floor_pos R Q ht
  have hl' : 0 < η := hl
  have hg' : 0 < D := hg
  have hu := add_le_add hh (mul_le_mul_of_nonneg_left hj
    (show 0 ≤ η*D*c*β^2 by positivity))
  rw [he'] at hu ⊢
  refine (hu.trans ht').trans ?_
  have hi := gap_input hp hm₀
  rw [neg_mul]
  unfold η
  rw [← hs,← hs']
  exact hi

theorem Flux.labels_nonneg (F : Flux S) (E : Set ℝ) : 0 ≤ F.onLabels E := by
  unfold onLabels output
  refine add_nonneg (add_nonneg (add_nonneg (trace_nonneg _ ?_) (trace_nonneg _ ?_))
    (trace_nonneg _ ?_)) (trace_nonneg _ ?_) <;> intro t <;> simp only <;> split <;> norm_num

theorem Flux.past_low (F : Flux S) (l : ℝ) :
    F.pastHeat (-1) (-(l^2/2)) = F.lowHeat l := by
  simp [pastHeat,lowHeat]

theorem Flux.low_le (F : Flux S) (l : ℝ) : F.lowHeat l ≤ F.weighted := by
  rw [← F.past_low]
  refine integral_mono (F.past_integrable _ _) F.weighted_integrable ?_
  intro z
  simp only
  split
  · exact le_rfl
  positivity

theorem low_exposure : LowExposureTarget := by
  intro R Q Θ Ω K l hr hq ht ho hk hl
  obtain ⟨C,hC,h⟩ := dominant_face R Q Θ Ω K l hr hq ht ho hk hl
  let δ := l^2/2
  have hd : 0 < δ := by unfold δ; positivity
  let c := gainFloor R Q Θ
  let η := gapSlope R Q δ
  let D := gapRate R Q Θ K δ
  have hc : 0 < c := gain_floor_pos R Q ht
  have hη : 0 < η := (gap_parameters hr Q ht hk hd).1
  have hD : 0 < D := (gap_parameters hr Q ht hk hd).2
  let B := 2*(streamCost R Q K+rateCost R Q Ω K/η)/c
  have hB : 0 < B := by unfold B streamCost rateCost; positivity
  refine ⟨max (B*C) (1/(η*D*c)),lt_max_of_lt_left (mul_pos hB hC),?_⟩
  intro S F k θ e β ω hs hs' ha hv ht' hp hf
  rcases le_total β B with hb|hb
  · refine le_max_of_le_left ?_
    have he := (mul_le_mul_of_nonneg_left (F.low_le l) hf.2.1).trans
      (h S F k θ e β ω hs hs' ha hv ht' hp hf).1
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left he hf.2.1).trans (mul_le_mul_of_nonneg_right hb hC.le)
  refine le_max_of_le_right ?_
  have he (x : ℝ) (hx : |x-S.d| ≤ S.w+S.b) : -1*sampleLabel S k x ≤ -δ-δ := by
    obtain ⟨hu,_,hy,_⟩ := hp x hx
    have hh := pad_product hl hu hy
    change 2*δ ≤ sampleLabel S k x at hh
    linarith only [hh]
  have hi := gap_exit R Q Θ Ω K hr hq ht ho hk S F k θ e β ω hs hs' ha hv ht' hf
    (-1) (-δ) δ (by norm_num) hd he ((div_le_iff₀ hc).mp hb)
  have hj : η*D*c*β^2*F.pastHeat (-1) (-δ) ≤ exp (-β*D*δ/2) :=
    (le_add_of_nonneg_left (F.labels_nonneg _)).trans hi
  have hh : exp (-β*D*δ/2) ≤ 1 := exp_le_one_iff.mpr (by
    have hz := hf.2.1
    rw [neg_mul,neg_mul,neg_div]
    exact neg_nonpos.mpr (by positivity))
  unfold δ at hj
  rw [F.past_low] at hj
  rw [le_div_iff₀ (by positivity)]
  linarith only [hj.trans hh]

end Fusion.Transport
