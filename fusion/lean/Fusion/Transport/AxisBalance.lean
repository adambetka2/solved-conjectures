module

public import Fusion.Transport.AxisIntake
public import Fusion.Transport.SliceLoss

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

variable {S : Cell} {K : Coefficients S} {F : Flux S} {ρ θ Θ σ β : ℝ} {n : ℕ}

namespace Axis

open CellTest

theorem corner_charge (hw : S.scale β n) (hn : 2 ≤ S.N) (ha : 4*S.a*S.N^(n+1) ≤ β)
    (hcut : ρ = S.a*S.Q*S.N/4) : S.cornerMass (4*ρ) ≤ 2*(1/S.N) := by
  have hp := S.N_pos
  have hj := S.layer
  have hρ := (cut_span S hcut).1
  have hh : 1/S.N ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hp).mpr (by linarith)⟩
  have he : 2*(2*S.a*S.N) ≤ β*(1/S.N)^n := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    rw [pow_succ] at ha
    linarith
  exact Geometry.Source.corner_bound (by positivity) hh (by positivity) (S.scale_width hw he)
    (by linarith only [hcut])

theorem charge (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) (hn : 2 ≤ S.N) (hcut : ρ = S.a*S.Q*S.N/4) (hb : branch σ) :
    |F.observed σ - S.extended θ σ| ≤
      6*S.incident (loss S) + 3*S.cornerMass (4*ρ) +
      (4+Θ*S.diameterSq+21*Θ*reserve S.R S.Q Θ)/S.N +
      (secondRatio (S.factor Θ)+4032)*reserve S.R S.Q Θ*(S.a/ρ)^2 := by
  obtain ⟨hρ,hr⟩ := cut_span S hcut
  have hu := abs_le.mp (hybrid_input hθ ht hn hs hρ hcut hb)
  have ho := abs_le.mp (hybrid_output hθ ht hk hv hs hρ hcut hb)
  have he := abs_le.mp (hybrid_net hθ ht hk hv hs hρ hr hb)
  rw [Flux.net] at he
  rw [abs_le]
  simp only [div_eq_mul_inv] at he hu ho ⊢
  constructor <;> linarith only [hu.1,hu.2,ho.1,ho.2,he.1,he.2]

theorem bound (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) (hw : S.scale β n) (hn : 2 ≤ S.N)
    (ha : 4*S.a*S.N^(n+1) ≤ β) (hb : branch σ) :
    |F.observed σ - S.extended θ σ| ≤ axisError S Θ β n := by
  let ρ := S.a*S.Q*S.N/4
  have hc := charge hθ ht hk hv hs hn (ρ := ρ) rfl hb
  have hu := corner_charge hw hn ha (ρ := ρ) rfl
  have he : S.a/ρ = 4/(S.Q*S.N) := by
    have := S.layer
    have := S.depth
    have := S.N_pos
    unfold ρ
    field_simp
  rw [he] at hc
  refine hc.trans ?_
  have hl := mean_loss hw
  unfold axisError axisCost capCost Cell.factor Cell.diameterSq
  simp only [div_eq_mul_inv,mul_inv,← inv_pow] at hu hl ⊢
  linarith only [hu,hl]

end Axis

theorem axis_bound : AxisTarget :=
  ⟨fun S _ hθ => ⟨fun σ _ => S.extended_bounds hθ σ,S.realized_guide hθ⟩,
    fun _ _ _ _ _ _ _ hθ ht hk hv hs hw hn ha _ hb => Axis.bound hθ ht hk hv hs hw hn ha hb⟩

end Fusion.Transport
