module

public import ControlledCurvature.Statement

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

variable {m q : ℕ} {X Y : Type} [TopologicalSpace X] [EMetricSpace Y]
    [ChartedSpace (R m) X] [ChartedSpace (R q) Y]
    {g : Tensors m X} {h : Tensors q Y} {f₀ F : X → Y} {C K : ℝ} {extra : (X → Y) → Prop}

theorem CurvatureLE.mono (hc : CurvatureLE g h F C) (hK : C ≤ K) : CurvatureLE g h F K := by
  refine ⟨hc.1.trans hK,?_⟩
  intro c d x hx v
  exact (hc.2 c d x hx v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.1 hK 2) (sq_nonneg _))

omit [TopologicalSpace X] in
theorem Approximates.mono {δ r : ℝ} (hf : Approximates F f₀ δ) (hd : δ ≤ r) :
    Approximates F f₀ r :=
  fun x => (hf x).trans (ENNReal.ofReal_le_ofReal hd)

theorem Family.mono (hf : Family g h f₀ C extra) (hK : C ≤ K) : Family g h f₀ K extra := by
  obtain ⟨f,hm,hc⟩ := hf
  refine ⟨f,hm,fun ε he => ?_⟩
  filter_upwards [hc ε he,eventually_mem_nhdsWithin] with δ hd hp
  exact hd.mono (div_le_div_of_nonneg_right (by linarith) (le_of_lt (show 0 < δ from hp)))

def ReciprocalFamily (g : Tensors m X) (h : Tensors q Y) (f₀ : X → Y) (C : ℝ)
    (extra : (X → Y) → Prop) : Prop :=
  ∃ f : ℕ → X → Y,
    (∀ i : ℕ, 0 < i → IsometricImmersion g h (f i) ∧
      Approximates (f i) f₀ (i : ℝ)⁻¹ ∧ extra (f i)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, CurvatureLE g h (f i) ((C+ε) * i)

theorem family_iff_reciprocal : Family g h f₀ C extra ↔ ReciprocalFamily g h f₀ C extra := by
  constructor
  · rintro ⟨f,hm,hk⟩
    refine ⟨fun i => f (i : ℝ)⁻¹,fun i hi => hm _ (by positivity),fun ε he => ?_⟩
    have ht : Tendsto (fun i : ℕ => (i : ℝ)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
      tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv,inv_inv] using ht.eventually (hk ε he)
  rintro ⟨f,hm,hk⟩
  refine ⟨fun δ => f ⌈δ⁻¹⌉₊,?_,?_⟩
  · intro δ hd
    obtain ⟨hi,hc,he⟩ := hm _ (Nat.ceil_pos.mpr (inv_pos.mpr hd))
    exact ⟨hi,hc.mono (inv_le_of_inv_le₀ hd (Nat.le_ceil _)),he⟩
  intro ε he
  have hh : 0 < ε/2 := by positivity
  have ht : Tendsto (fun δ : ℝ => ⌈δ⁻¹⌉₊) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_nat_ceil_atTop.comp tendsto_inv_nhdsGT_zero
  have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), (C + ε/2) * δ < ε/2 := by
    have hc : Continuous (fun t : ℝ => (C + ε/2) * t) := continuous_const.mul continuous_id
    exact (hc.continuousWithinAt (x := 0)).eventually
      (gt_mem_nhds (show (C + ε/2) * 0 < ε/2 by simpa))
  filter_upwards [ht.eventually (hk _ hh),eventually_mem_nhdsWithin,hs] with δ hc hp hs
  have hd : 0 < δ := hp
  have hn : (0:ℝ) < ⌈δ⁻¹⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr (inv_pos.mpr hd)
  have hC := nonneg_of_mul_nonneg_left hc.1 hn
  have hu := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (inv_nonneg.mpr hd.le)) hd
  rw [add_mul,inv_mul_cancel₀ hd.ne',one_mul] at hu
  apply hc.mono
  rw [le_div_iff₀ hd,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu.le hC).trans (by linarith)

end Gromov.Controlled
end
