module

public import Fusion.Geometry.SpotArrival
public import Fusion.Geometry.CurrentFold

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ξ u a v : ℝ} {c : Cell}

theorem scale_window (m : ℝ) {R Q A C Z : ℝ} (hR : 0 < R) (hQ : 0 < Q)
    (hA : 0 < A) (hC : 0 < C) (hZ : 0 < Z) :
    ∃ B h₀ : ℝ, 0 < B ∧ 0 < h₀ ∧ ∀ h ∈ Ioc 0 h₀, ∀ a : ℝ, B * a ≤ h →
      0 < A*h ∧ A*h ≤ Q ∧ C * layer a m ≤ A*h ∧ √(R*(A*h)) ≤ Z := by
  refine ⟨C * √(1+m^2) / A,min (Q / A) (Z^2 / (R*A)),by positivity,by positivity,?_⟩
  intro h hh a ha
  obtain ⟨hu,hz⟩ := le_min_iff.mp hh.2
  rw [le_div_iff₀ hA] at hu
  rw [le_div_iff₀ (by positivity)] at hz
  rw [div_mul_eq_mul_div,div_le_iff₀ hA] at ha
  rw [sqrt_le_iff]
  exact ⟨mul_pos hA hh.1,by linarith, by unfold layer; linarith, hZ.le,by linarith⟩

theorem flow_admissible (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hξ : |ξ| ≤ X.U)
    (hu : |u| ≤ S.I) {ha : 0 < a}
    (hf : (D.narrow a ha).bendMatch S (X.normal S ξ) (X.tangent S ξ) u c) :
    Island.admissible c k (D.coefficient S) ∧ c.a = layer a S.M ∧
    c.R = D.P.R ∧ c.Q = D.C.Q ∧ c.m = S.M ∧ c.w = D.P.w ∧ c.b = D.P.b ∧ c.p = D.P.p :=
  ⟨admissible_bend (D := D.narrow a ha) (narrow_fit hr.1 ha) hk
    (CoilLine.state hr.2.2.2.1 hξ) hu hf,hf.1,bend_sizing (D := D.narrow a ha) hf⟩

theorem fold_clearance (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hξ : |ξ| ≤ X.U)
    (hu : |u| ≤ S.I) {ha : 0 < a}
    (hf : (D.narrow a ha).bendMatch S (X.normal S ξ) (X.tangent S ξ) u c) :
    let j := deriv (Island.sampleLabel c k)
    (∀ v, 0 ≤ v → |u - ξ - X.offset S D.P k| ≤ X.radius S D.P k - v →
      ∃ z, |z-c.d| ≤ c.w + c.b - (1+S.M)*v/2 ∧ j z = 0) ∧
    (∀ v, 0 ≤ v → X.radius S D.P k + v ≤ |u - ξ - X.offset S D.P k| →
      (j (c.d-c.w-c.b) ≤ 0 ∨ 0 ≤ j (c.d+c.w+c.b)) ∧
      ∀ x, |x-c.d| ≤ c.w+c.b → (1+S.M)*v ≤ |j x|) := by
  obtain ⟨_,_,_,_,_,hw,hb,_⟩ := flow_admissible hr hk hξ hu hf
  obtain ⟨_,_,_,_,_,h₁,h₂⟩ := focal_shape (D.narrow a ha) S X k ξ u c hr.1.1 hk.1
    hr.2.2.2.2.1 hr.2.2.2.1 hξ hu hf
  constructor
  · intro v hv h
    rw [hw,hb]
    exact h₁ v hv (sub_nonneg.mp ((abs_nonneg _).trans h)) h
  · intro v hv h
    rw [hw,hb,sub_sub, add_assoc c.d]
    exact h₂ v hv h

end Fusion.Geometry.Hardware
