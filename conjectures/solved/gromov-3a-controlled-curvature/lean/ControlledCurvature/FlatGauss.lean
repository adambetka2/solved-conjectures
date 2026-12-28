module

public import ControlledCurvature.Statement
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

variable {m q : ℕ}

def field (F : R m → Eucl q) (v : R m) (x : R m) := fderiv ℝ F x v

def FlatAt (F : R m → Eucl q) (x : R m) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y ∧ ∀ v w, ⟪field F v y, field F w y⟫_ℝ = v ⬝ᵥ w

variable {F A B : R m → Eucl q} {x : R m}

lemma field_smooth (h : ContDiffAt ℝ ∞ F x) (v : R m) :
    ContDiffAt ℝ ∞ (field F v) x :=
  (h.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffAt_const

lemma field_field (h : ContDiffAt ℝ ∞ F x) (u v : R m) :
    field (field F v) u x = fderiv ℝ (fderiv ℝ F) x u v := by
  have hd := (h.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiableAt (by simp)
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
  change fderiv ℝ (fun y => fderiv ℝ F y v) x u = _
  rw [he.fderiv]
  simp

lemma field_comm (h : ContDiffAt ℝ ∞ F x) (u v : R m) :
    field (field F v) u x = field (field F u) v x := by
  rw [field_field h, field_field h]
  exact h.isSymmSndFDerivAt (by simp) _ _

private lemma constant_inner (ha : ContDiffAt ℝ ∞ A x) (hb : ContDiffAt ℝ ∞ B x)
    {c : ℝ} (he : ∀ᶠ y in 𝓝 x, ⟪A y,B y⟫_ℝ = c) (u : R m) :
    ⟪field A u x, B x⟫_ℝ + ⟪field B u x, A x⟫_ℝ = 0 := by
  have hd := ((ha.differentiableAt (by simp)).hasFDerivAt.inner ℝ
    (hb.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hc : (fun y => ⟪A y, B y⟫_ℝ) =ᶠ[𝓝 x] fun _ => c := he
  rw [hc.fderiv_eq, fderiv_const_apply] at hd
  have ht := congrArg (fun L : R m →L[ℝ] ℝ => L u) hd.symm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at ht
  rw [add_comm,real_inner_comm (A x)]
  exact ht

theorem FlatAt.normal (h : FlatAt F x) (u v w : R m) :
    ⟪field (field F v) u x, field F w x⟫_ℝ = 0 := by
  have hs := h.self_of_nhds.1
  have H (a b c : R m) := constant_inner (field_smooth hs b) (field_smooth hs c)
    (h.mono fun _ hy => hy.2 b c) a
  have h₁ := H u v w
  have h₂ := H v u w
  have h₃ := H w u v
  rw [field_comm hs v u] at h₂
  rw [field_comm hs w u, field_comm hs w v] at h₃
  linarith

theorem FlatAt.gauss (h : FlatAt F x) (u v : R m) :
    ⟪field (field F u) u x,field (field F v) v x⟫_ℝ =
      ⟪field (field F v) u x,field (field F v) u x⟫_ℝ := by
  have hs := h.self_of_nhds.1
  have hh : ∀ᶠ y in 𝓝 x, FlatAt F y := eventually_eventually_nhds.mpr h
  have H (a b : R m) := constant_inner (field_smooth (field_smooth hs v) b)
    (field_smooth hs u) (hh.mono fun _ hy => hy.normal b v u) a
  have h₁ := H u v
  have h₂ := H v u
  rw [field_comm (field_smooth hs v) v u,field_comm hs v u] at h₂
  linarith

end Gromov.Controlled
end
