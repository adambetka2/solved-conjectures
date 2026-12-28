module

public import ControlledCurvature.CircleJets
public import ControlledCurvature.TorusBound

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

variable (M : Fin m → Fin q → ℤ) (w : Fin q → ℝ)

def circles : Torus m → Eucl (2*q) :=
  (coordinates (2*q)).symm ∘ multiCircleTorus (fun a i => M i a) w

def waveMetric : Tensors m (Torus m) := fun _ _ => waveGram M w

lemma circles_local (c : Chart m (Torus m)) (d : Chart (2*q) (Eucl (2*q))) :
    inCharts (circles M w) c d = waves M w := by
  rw [eq_frame d]
  funext y
  change coordinates (2*q) ((coordinates (2*q)).symm
    (multiCircleTorus (fun a i => M i a) w (c.val.symm y))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact congrFun (multiCircleTorus_local (fun a i => M i a) w c) y

theorem circles_smooth : Smooth m (2*q) (circles M w) := by
  have hs : ContDiff ℝ ∞ (waves M w) := multiCircleCoord_smooth _ _
  constructor
  · rw [continuous_iff_continuousAt]
    intro p
    let c : Chart m (Torus m) := ⟨chartAt (R m) p,chart_mem_atlas _ _⟩
    have hp : p ∈ c.val.source := mem_chart_source _ _
    have he : circles M w =ᶠ[𝓝 p] (coordinates (2*q)).symm ∘ waves M w ∘ c.val := by
      filter_upwards [c.val.open_source.mem_nhds hp] with y hy
      rw [← circles_local M w c (frame (2*q))]
      change circles M w y = (coordinates (2*q)).symm
        (coordinates (2*q) (circles M w (c.val.symm (c.val y))))
      rw [c.val.left_inv hy,ContinuousLinearEquiv.symm_apply_apply]
    exact ((coordinates (2*q)).symm.continuous.continuousAt.comp
      (hs.continuous.continuousAt.comp (c.val.continuousAt hp))).congr he.symm
  intro c d
  rw [circles_local]
  exact hs.contDiffOn

theorem circles_pullback (hw : ∀ a, 0 ≤ w a) :
    pullback (standard (2*q)) (circles M w) = waveMetric M w := by
  funext c x
  simp only [pullback,circles_local]
  exact waves_induced M w hw x

theorem circles_iso (hw : ∀ a, 0 ≤ w a) :
    IsometricImmersion (waveMetric M w) (standard (2*q)) (circles M w) := by
  refine ⟨circles_smooth M w,?_⟩
  rw [circles_pullback M w hw]
  exact fun _ => Set.eqOn_refl _ _

lemma matrix_contract {n : ℕ} (g : Mat n) (u v : R n) :
    (∑ i, ∑ j, u i * v j * g i j) = contract g u v := by
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma wave_positive (hw : ∀ a, 0 < w a) :
    RiemannianTensor (waveMetric M w) ↔ Function.Injective (frequency M) := by
  constructor
  · intro h x y he
    by_contra hn
    let p : Torus m := Classical.arbitrary _
    let c : Chart m (Torus m) := ⟨chartAt (R m) p,chart_mem_atlas _ _⟩
    have hh := h.2 c _ (c.val.map_source (show p ∈ c.val.source from mem_chart_source _ _))
      (x-y) (sub_ne_zero.mpr hn)
    have hz : frequency M (x-y) = 0 := by
      ext a
      simp only [frequency,Pi.sub_apply,sub_mul,sum_sub_distrib,Pi.zero_apply]
      exact sub_eq_zero.mpr (congrFun he a)
    rw [matrix_contract,waveMetric,waveGram_contract,hz] at hh
    simp at hh
  intro hi
  refine ⟨?_,fun c x _ v hv => ?_⟩
  · rw [← circles_pullback M w (fun a => (hw a).le)]
    exact CurvedNonlinearAudit.pullback_smoothTensor (standard_metric _).1 (circles_smooth M w)
  rw [matrix_contract,waveMetric,waveGram_contract]
  have hne : frequency M v ≠ 0 := by
    rw [← show frequency M 0 = 0 by ext; simp [frequency]]
    exact hi.ne hv
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  change frequency M v a ≠ 0 at ha
  simp only [mul_assoc,← sq]
  exact sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
    ⟨a,mem_univ _,mul_pos (hw a) (sq_pos_of_ne_zero ha)⟩

theorem circles_norm (hw : ∀ a, 0 ≤ w a) (p : Torus m) :
    ‖circles M w p‖ ^ 2 = ∑ a, w a := by
  rw [← real_inner_self_eq_norm_sq,← flat_inner,flat_contract]
  change ((coordinates (2*q)) ((coordinates (2*q)).symm (waves M w (centerOf p)))) ⬝ᵥ
    ((coordinates (2*q)) ((coordinates (2*q)).symm (waves M w (centerOf p)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,waves_dot M w hw]

lemma constant_gamma (g : Mat m) (x u : R m) : gamma (fun _ => g) (x,u) = 0 := by
  ext i
  simp [gamma,koszul,contract]

theorem circles_curvature (hw : ∀ a, 0 ≤ w a) {K : ℝ} :
    CurvatureLE (waveMetric M w) (standard (2*q)) (circles M w) K ↔
      0 ≤ K ∧ ∀ u, ∑ a, w a * frequency M u a ^ 4 ≤
        K ^ 2 * (∑ a, w a * (frequency M u a)^2)^2 := by
  have hwc (c) : waveMetric M w c = fun _ => waveGram M w := rfl
  have hsc (d) : standard (2*q) d = fun _ => flatMetric (2*q) := rfl
  simp only [CurvatureLE,acceleration,circles_local,hsc,hwc,constant_gamma,
    map_zero,add_zero,sub_zero,flat_contract,waves_acceleration M w hw,waveGram_contract,
    mul_assoc,← sq]
  refine and_congr_right (fun _ => ⟨fun h u => ?_,fun h _ _ _ _ u => h u⟩)
  let p : Torus m := Classical.arbitrary _
  let c : Chart m (Torus m) := ⟨chartAt (R m) p,chart_mem_atlas _ _⟩
  exact h c (frame _) (c.val p) (in_domain _ (c.val.map_source
    (show p ∈ c.val.source from mem_chart_source _ _))) u

end Gromov.Controlled
end
