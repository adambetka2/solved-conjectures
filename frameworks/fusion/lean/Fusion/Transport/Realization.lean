module

public import Fusion.Transport.Represent

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

variable {S : Cell} {K : Coefficients S} {f g : ℝ → ℝ}

theorem Coefficients.operate_continuous (hk : K.regular) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) : Continuous (K.operate f g) := by
  obtain ⟨hw, hh, hx, hy⟩ := hk
  have x : Continuous (fun z : Rect S => z.1.val) := continuous_fst.subtypeVal
  have y : Continuous (fun z : Rect S => z.2.val) := continuous_snd.subtypeVal
  have dx := (CellTest.deriv_smooth hf).continuous.comp x
  have dy := (CellTest.deriv_smooth hg).continuous.comp y
  have ddx := ((CellTest.deriv_smooth hf).continuous_deriv le_rfl).comp x
  have ddy := ((CellTest.deriv_smooth hg).continuous_deriv le_rfl).comp y
  have px := ((continuous_const (y := S.a ^ 2)).add (hw.mul (x.pow 2))).mul ddx
  have py := ((continuous_const (y := S.a ^ 2)).add (hw.mul (y.pow 2))).mul ddy
  have ax := px.add ((((hw.add hh).mul x).add hx).mul dx)
  have ay := py.add ((((hw.add hh.neg).mul y).add hy).mul dy)
  exact ((ax.mul (hg.continuous.comp y)).add ((hf.continuous.comp x).mul ay)).sub
    (((((continuous_const.mul hw).mul x).mul y).mul dx).mul dy)

open CellTest

namespace Flux

def output (F : Flux S) (u : Test) : ℝ :=
  trace F.plus (fun y => u (S.R,y)) + trace F.minus (fun y => u (-S.R,y)) +
  trace F.high (fun x => u (x,S.Q)) + trace F.low (fun x => u (x,-S.Q))

theorem output_tensor (F : Flux S) (f g : ℝ → ℝ) :
    F.output (tensor f g) = F.outflow f g := by
    simp only [output, tensor, trace, integral_const_mul, integral_mul_const, outflow]
    ring

end Flux

namespace CellTest

variable {A : HeatLaw S} {u : Test}

def bill (A : HeatLaw S) (hu : ContDiff ℝ 2 u) (hc : Continuous (A.run u)) : Record S :=
  (A.intake u,
    (((⟨fun y => -u (S.R,y), (hu.continuous.comp
         (continuous_const.prodMk continuous_subtypeVal)).neg⟩,
       ⟨fun y => -u (-S.R,y), (hu.continuous.comp
         (continuous_const.prodMk continuous_subtypeVal)).neg⟩),
      (⟨fun x => -u (x,S.Q), (hu.continuous.comp
         (continuous_subtypeVal.prodMk continuous_const)).neg⟩,
       ⟨fun x => -u (x,-S.Q), (hu.continuous.comp
         (continuous_subtypeVal.prodMk continuous_const)).neg⟩)),
      ⟨A.run u, hc⟩))

theorem bill_zero {L : Record S →ₗ[ℝ] ℝ} (hl : ∀ p ∈ cone A, 0 ≤ L p)
    (hu : ContDiff ℝ 2 u) (hc : Continuous (A.run u)) :
    L (bill A hu hc) = 0 := by
  have hp : bill A hu hc ∈ cone A :=
    ⟨u, hu, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩, fun _ => le_rfl⟩
  have hn : -bill A hu hc ∈ cone A := by
    refine ⟨_, cmp_scale hu (-1), ?_, fun y => ?_, fun x => ?_, fun z => ?_⟩
    · simp only [HeatLaw.intake, bill, Pi.smul_apply, smul_eq_mul, Prod.fst_neg, Cell.incident_scale]
      rw [neg_one_mul]
    · simp [bill]
    · simp [bill]
    · rw [A.scales hu]
      simp [bill]
  have h := hl _ hn
  rw [map_neg] at h
  exact le_antisymm (neg_nonneg.mp h) (hl _ hp)

theorem HeatLaw.balance (A : HeatLaw S) {L : Record S →ₗ[ℝ] ℝ} {F : Flux S}
    (hl : ∀ p ∈ cone A, 0 ≤ L p) (hF : ∀ p, L p = price F p) :
    ∀ u : Test, ContDiff ℝ 2 u → Continuous (A.run u) →
      Integrable (A.run u) (F.heat : Measure (Rect S)) ∧
        F.output u = A.intake u + ∫ z, A.run u z ∂(F.heat : Measure (Rect S)) := by
  refine fun u hu hc => ⟨hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_⟩
  have h := bill_zero hl hu hc
  rw [hF] at h
  simp only [price, bill, ContinuousMap.coe_mk, integral_neg] at h
  unfold Flux.output trace
  linarith only [h]

theorem HeatLaw.realize (A : HeatLaw S) :
    ∃ F : Flux S, ∀ u : Test, ContDiff ℝ 2 u → Continuous (A.run u) →
      Integrable (A.run u) (F.heat : Measure (Rect S)) ∧
        F.output u = A.intake u + ∫ z, A.run u z ∂(F.heat : Measure (Rect S)) := by
  obtain ⟨L, ht, hm, hl⟩ := cone_prices A
  obtain ⟨F, hF⟩ := represent ht hm
  exact ⟨F, A.balance hl hF⟩

end CellTest

theorem realized_flux (hk : K.regular) : ∃ F : Flux S, F.steady K := by
  obtain ⟨F, h⟩ := (affineLaw K).realize
  refine ⟨F, fun f g hf hg => ?_⟩
  have he : (affineLaw K).run (tensor f g) = K.operate f g := funext (gen_tensor K hf hg)
  have hc : Continuous ((affineLaw K).run (tensor f g)) :=
    he.symm ▸ Coefficients.operate_continuous hk hf hg
  have ht := h _ (tensor_smooth hf hg) hc
  rw [he, Flux.output_tensor] at ht
  exact ht

end Fusion.Transport
