module

public import FiniteGLR.GradientBound
public import Gromov.CurvedNonlinear.RiemannianPrediction

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Physics Gromov.Curved Gromov.Targets Module Set Filter Topology

namespace FiniteGLR

open Elliptic

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ,R n) ∞ M] {g : Metric n M} {S : SpinAtlas g}
    {i : S.Patch} {x : R n}

theorem chart_metric (g : Metric n M) (d : Chart n M) (hx : x ∈ d.val.target) :
    IsMetricAt (chartTensor g.inner d) x := by
  have ha : SmoothSymmetric 𝓘(ℝ,R n) M g.inner := ⟨g.contMDiff,g.symm⟩
  have ht := d.val.open_target.eventually_mem hx
  refine ⟨ht.mono (fun y hy => (chartTensor_smooth ha d).contDiffAt (d.val.open_target.mem_nhds hy)),?_⟩
  filter_upwards [ht] with y hy
  refine ⟨fun _ _ => g.symm _ _ _,?_⟩
  intro v hv
  let p := d.val.symm y
  have hp : p ∈ d.val.source := d.val.map_target hy
  have he := chartTensor_eval g.inner hp v v
  rw [show d.val p = y from d.val.right_inv hy] at he
  have hn : frameVector d p v ≠ 0 := by
    intro h
    exact hv ((frameVector_bijective hp).1 (h.trans (by simp [frameVector])))
  have hh := g.pos p _ hn
  rw [← he] at hh
  exact lt_of_lt_of_eq hh (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring)

def leftMul : Cl n →L[ℝ] (Cl n →L[ℝ] Cl n) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ (Cl n)))

def symbols (i : Fin n) : Cl n →L[ℝ] Cl n := leftMul (generator i)

theorem symbols_valid : Generators (symbols (n := n)) := by
  constructor
  · intro j v
    change generator j * (generator j * v) = -v
    rw [← mul_assoc, generator_square, neg_one_mul]
  · intro j k hjk v
    change generator j * (generator k * v) = -(generator k * (generator j * v))
    rw [← mul_assoc, generator_skew hjk, neg_mul, mul_assoc]

theorem smooth_test {u : R n → Cl n}
    (hu : ∀ L : Cl n →ₗ[ℝ] ℝ, ContDiffAt ℝ ∞ (L ∘ u) x) : ContDiffAt ℝ ∞ u x := by
  let b := finBasis ℝ (Cl n)
  have he : u = fun y => ∑ j, b.coord j (u y) • b j := by
    ext y
    exact (b.sum_repr (u y)).symm
  rw [he]
  exact ContDiffAt.sum fun j _ => (hu (b.coord j)).smul contDiffAt_const

namespace SpinAtlas

def frameFields (S : SpinAtlas g) (i : S.Patch) : Frame n :=
  fun a x => S.frame i x (eVec a)

def zerothOrder (S : SpinAtlas g) (i : S.Patch) (x : R n) : Cl n →L[ℝ] Cl n :=
  ∑ a, (symbols a).comp (leftMul (S.spinTerm i x a))

def coordinatePatch (S : SpinAtlas g) (i : S.Patch) : Set (R n) :=
  {x ∈ (S.chart i).val.target | (S.chart i).val.symm x ∈ S.domain i}

theorem frame_spans (S : SpinAtlas g) (i : S.Patch) (x : R n) :
    Spans (S.frameFields i) x := by
  intro y
  obtain ⟨v,rfl⟩ := (S.frame i x).surjective y
  refine ⟨v,?_⟩
  conv_lhs => rw [vector_expand v]
  simp [map_sum, map_smul, frameFields]

theorem frame_smooth (hx : x ∈ S.coordinatePatch i) (a : Fin n) :
    ContDiffAt ℝ ∞ (S.frameFields i a) x := by
  have h := S.smooth i _ hx.2 (eVec a)
  rwa [(S.chart i).val.right_inv hx.1] at h

theorem connection_smooth (hx : x ∈ S.coordinatePatch i) (a b d : Fin n) :
    ContDiffAt ℝ ∞ (fun y => S.connection i y a b d) x := by
  have he (j k : Fin n) := contDiffAt_pi.mp (frame_smooth hx j) k
  have hm := chart_metric g (S.chart i) hx.1
  have ht (r s : Fin n) := contDiffAt_pi.mp (contDiffAt_pi.mp hm.contDiffAt r) s
  refine ContDiffAt.sum fun r _ => ContDiffAt.sum fun s _ => ContDiffAt.sum fun t _ => ?_
  exact (((he a r).mul (ht s t)).mul (he d t)).mul ((pderiv_contDiffAt r (he b s)).add
    (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hm s r l).mul (he b l)))

theorem spinTerm_smooth (hx : x ∈ S.coordinatePatch i) (a : Fin n) :
    ContDiffAt ℝ ∞ (fun y => S.spinTerm i y a) x :=
  by
    refine ContDiffAt.smul (contDiffAt_const (c := (1 / 4 : ℝ)))
      (g := fun y => ∑ b, ∑ d, S.connection i y a b d • (generator b * generator d)) ?_
    exact ContDiffAt.sum fun b _ => ContDiffAt.sum fun d _ =>
      (connection_smooth hx a b d).smul (contDiffAt_const (c := generator b * generator d))

theorem zerothOrder_smooth (hx : x ∈ S.coordinatePatch i) :
    ContDiffAt ℝ ∞ (S.zerothOrder i) x :=
  ContDiffAt.sum fun a _ => contDiffAt_const.clm_comp
    (contDiffAt_const.clm_apply (spinTerm_smooth hx a))

theorem DiracZeroAt.frame {u : R n → Cl n} (hu : S.DiracZeroAt i u x) :
    frameDirac (S.frameFields i) symbols (S.zerothOrder i) u x = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro L
  have hD := hu.2 L
  have hs := smooth_test hu.1
  have he (a : Fin n) :
      fderiv ℝ (fun y => L (generator a * u y)) x (S.frame i x (eVec a)) =
        L (symbols a (fderiv ℝ u x (S.frameFields i a x))) :=
    dir_const_apply ((LinearMap.toContinuousLinearMap L).comp (symbols a)) _ (diff hs)
  simp_rw [he,Finset.sum_add_distrib] at hD
  rw [frameDirac, zerothOrder, sum_clm_apply, map_add, map_sum, map_sum]
  exact hD

end SpinAtlas

end FiniteGLR
end
