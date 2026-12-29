module

public import Fusion.Transport.LabelPredict

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set Classical CellTest

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K p b t σ v δ η c R Q D m : ℝ}

theorem Island.gap_parameters (hr : 0 < R) (Q : ℝ) (ht : 0 ≤ Θ) (hk : 0 < K) (hd : 0 < δ) :
    0 < gapSlope R Q δ ∧ 0 < gapRate R Q Θ K δ := by
  have hc := gain_floor_pos R Q ht
  unfold gapRate gapSlope diffusionCap
  constructor <;> positivity

theorem Island.gap_price (hr : 0 < R) (ht : 0 ≤ Θ) (ho : 0 ≤ Ω) (hk : 0 < K)
    (hs : |σ| = 1) (hd : 0 < δ)
    (hm : 2*(streamCost R Q K+rateCost R Q Ω K/gapSlope R Q δ) ≤ β*gainFloor R Q Θ) :
    0 < β ∧
    tiltPrice R Q Ω K (gapSlope R Q δ*(β*gapRate R Q Θ K δ)) (σ*(β*gapRate R Q Θ K δ)) ≤
      gapSlope R Q δ*(β*gapRate R Q Θ K δ)*β*gainFloor R Q Θ := by
  let η := gapSlope R Q δ
  let D := gapRate R Q Θ K δ
  let B := diffusionCap R Q K
  let c := gainFloor R Q Θ
  obtain ⟨hl,hg⟩ := gap_parameters hr Q ht hk hd
  have hf := gain_floor_pos R Q ht
  have hv : 0 < β*gainFloor R Q Θ := lt_of_lt_of_le (by unfold streamCost rateCost; positivity) hm
  have hb := pos_of_mul_pos_left hv hf.le
  refine ⟨hb,?_⟩
  have hh : D*(2*(4*B*η^2+K^2)) = c*η :=
    div_mul_cancel₀ _ (show 2*(4*B*η^2+K^2) ≠ 0 by unfold B diffusionCap; positivity)
  have he : 2*(streamCost R Q K*η+rateCost R Q Ω K) ≤ β*c*η := by
    have hu := mul_le_mul_of_nonneg_right hm hl.le
    rw [mul_assoc,add_mul,div_mul_cancel₀ _ hl.ne'] at hu
    exact hu
  have hf' : 0 < β*D := mul_pos hb hg
  have ht' : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
  change tiltPrice R Q Ω K (η*(β*D)) (σ*(β*D)) ≤ η*(β*D)*β*c
  unfold tiltPrice
  rw [abs_mul,hs,one_mul,abs_of_pos hf',mul_pow σ,ht',one_mul]
  change _ + 4*B*(η*(β*D))^2 + _ + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right he hf'.le,congrArg (fun x => β^2*D*x) hh]

theorem Flux.past_le (F : Flux S) (σ v : ℝ) (hm : 0 < m) :
    F.onLabels {u | v ≤ σ*u} ≤ F.output (fun z => exp (σ*m*(z.1*z.2)-v*m)) ∧
    F.pastHeat σ v ≤ F.tiltHeat (σ*m) (v*m) := by
  have hh (t : ℝ) (h : v ≤ σ*t) : 1 ≤ exp (σ*m*t-v*m) :=
    one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_right h hm.le])
  constructor
  · have he : MeasurableSet {u | v ≤ σ*u} :=
      (isClosed_le continuous_const (by fun_prop)).measurableSet
    refine F.label_le he (by fun_prop) ?_
    intro x y _ _
    split
    · next h => exact hh _ h
    exact (exp_pos _).le
  refine integral_mono (F.past_integrable σ v) (F.tilt_integrable _ _) ?_
  intro z
  simp only
  split
  · next h => exact le_mul_of_one_le_right (by positivity) (hh _ h)
  positivity

theorem Island.gap_input {S : Cell} (hp : ∀ x, |x-S.d| ≤ S.w+S.b → σ*sampleLabel S k x ≤ v-δ)
    (hm : 0 < m) :
    exp (2*(gapSlope S.R S.Q δ*m)*S.diameterSq)*
      bentInput S k (fun x y => exp (σ*m*(x*y)-v*m)) ≤ exp (-m*δ/2) := by
  have hs : 2*(gapSlope S.R S.Q δ*m)*S.diameterSq = m*δ/2 := by
    change 2*(δ/(4*S.diameterSq)*m)*S.diameterSq = m*δ/2
    have hd := size_pos S
    field_simp
    ring
  have he : Continuous fun z : ℝ × ℝ => exp (σ*m*(z.1*z.2)-v*m) := by fun_prop
  have hr : bentInput S k (fun x y => exp (σ*m*(x*y)-v*m)) ≤ exp (-m*δ) := by
    refine (S.incident_compare (he.comp (S.bent_continuous k))
      (continuous_const (y := exp (-m*δ))) ?_).trans_eq (S.incident_const _)
    intro x hx
    change exp (σ*m*sampleLabel S k x-v*m) ≤ exp (-m*δ)
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right (hp _ hx) hm.le])
  rw [hs]
  refine (mul_le_mul_of_nonneg_left hr (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end Fusion.Transport
