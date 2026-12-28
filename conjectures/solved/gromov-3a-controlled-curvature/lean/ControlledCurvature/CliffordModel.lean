module

public import ControlledCurvature.CircleMetrics
public import ControlledCurvature.Transfer

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

open Finset Gromov.LocalDecomp Gromov.LocalDecomp.Torus Gromov.LocalDecomp.TorusPerturb
open Gromov.LocalDecomp.Decomp75 Gromov.Curved Gromov.CurvedNonlinear
open scoped CoordinateModels

variable {m q : ℕ}

def equalWeights (q : ℕ) : Fin q → ℝ := fun _ => (q:ℝ)⁻¹

def InvariantModel (m q : ℕ) (C : ℝ) : Prop :=
  ∃ M : Fin m → Fin q → ℤ,
    let g := waveMetric M (equalWeights q)
    let f := circles M (equalWeights q)
    RiemannianTensor g ∧ IsometricImmersion g (standard (2*q)) f ∧
      (∀ p, ‖f p‖ = 1) ∧ CurvatureLE g (standard (2*q)) f C

lemma equal_weights_pos (hq : 0 < q) (i : Fin q) : 0 < equalWeights q i :=
  inv_pos.mpr (by exact_mod_cast hq)

lemma equal_weights_norm (hq : 0 < q) (M : Fin m → Fin q → ℤ) (p : Torus m) :
    ‖circles M (equalWeights q) p‖ = 1 := by
  have he := circles_norm M (equalWeights q) (fun a => (equal_weights_pos hq a).le) p
  have hn : (q:ℝ) ≠ 0 := by positivity
  simp only [equalWeights,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_inv_cancel₀ hn] at he
  nlinarith [norm_nonneg (circles M (equalWeights q) p)]

lemma equal_weights_curvature (hq : 0 < q) (M : Fin m → Fin q → ℤ) {C : ℝ} :
    CurvatureLE (waveMetric M (equalWeights q)) (standard (2*q)) (circles M (equalWeights q)) C ↔
      0 ≤ C ∧ ∀ x, (q:ℝ) * (∑ i, frequency M x i ^ 4) ≤
        C ^ 2 * (∑ i, frequency M x i ^ 2)^2 := by
  rw [circles_curvature M _ (fun a => (equal_weights_pos hq a).le)]
  refine and_congr_right (fun _ => forall_congr' fun x => ?_)
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  simp only [equalWeights,← mul_sum]
  field_simp

theorem clifford_model (hq : 0 < q) {C : ℝ} :
    CliffordBound m q C ↔ InvariantModel m q C := by
  constructor
  · rintro ⟨hc,M,hM,h⟩
    exact ⟨M,(wave_positive M _ (equal_weights_pos hq)).mpr hM,
      circles_iso M _ (fun a => (equal_weights_pos hq a).le),
      equal_weights_norm hq M,(equal_weights_curvature hq M).mpr ⟨hc,h⟩⟩
  rintro ⟨M,hM,_,_,h⟩
  obtain ⟨hc,hh⟩ := (equal_weights_curvature hq M).mp h
  exact ⟨hc,M,(wave_positive M _ (equal_weights_pos hq)).mp hM,hh⟩

theorem no_prime_model (hp : q.Prime) (hq : 3 < q) :
    ¬ InvariantModel 2 q (baseline 2) :=
  fun h => prime_obstruction hp hq ((clifford_model hp.pos).mpr h)

theorem geometric_separation {C : ℝ} (hl : Real.sqrt (3/2) < C) (hu : C < Real.sqrt 2) :
    InvariantModel 2 4 C ∧ ¬ Case3A 2 4 C :=
  ⟨(clifford_model (by decide)).mp (four_circles hl),(separation hl hu).2⟩

end Gromov.Controlled
end
