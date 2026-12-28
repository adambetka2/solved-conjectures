module

public import Gromov.CurvedNonlinear.LiftStatement

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Set Gromov.Targets CurvedNonlinearAudit Filter Topology

namespace Gromov.Curved

variable {q : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
    {h : Tensors q N} {d e : Chart q N} {z : R q × R q}

private lemma smooth_pairing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : E → Mat q} {u v : E → R q} {x : E}
    (hm : ContDiffAt ℝ ∞ m x) (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun w => contract (m w) (u w) (v w)) x := by
  apply ContDiffAt.sum
  intro i _
  exact ContDiffAt.sum fun j _ =>
    ((contDiffAt_pi.mp (contDiffAt_pi.mp hm i) j).mul
      (contDiffAt_pi.mp hu i)).mul (contDiffAt_pi.mp hv j)

theorem lifted_smooth (hh : SmoothTensor h) (d : Chart q N) :
    ContDiffOn ℝ ∞
      (fun w : (R q × R q) × (R q × R q) × (R q × R q) =>
        lifted (h d) w.1 w.2.1 w.2.2) {w | w.1.1 ∈ d.val.target} := by
  intro w hw
  have hc := (hh.1 d).contDiffAt (d.val.open_target.mem_nhds hw)
  have hy : ContDiffAt ℝ ∞ (fun t => t.1.1) w := contDiffAt_fst.fst
  have hm := hc.comp w hy
  have hk := ((hc.fderiv_right (m := ∞) (by simp)).comp w hy).clm_apply contDiffAt_fst.snd
  apply ContDiffAt.contDiffWithinAt
  exact ((smooth_pairing hk contDiffAt_snd.fst.fst contDiffAt_snd.snd.fst).add
    (smooth_pairing hm contDiffAt_snd.fst.snd contDiffAt_snd.snd.fst)).add
    (smooth_pairing hm contDiffAt_snd.fst.fst contDiffAt_snd.snd.snd)

lemma tangent_transition_deriv {φ : R q → R q} (hp : ContDiffAt ℝ ∞ φ z.1)
    (A : R q × R q) :
    fderiv ℝ (tangentTransition φ) z A =
      (fderiv ℝ φ z.1 A.1, fderiv ℝ φ z.1 A.2 + fderiv ℝ (fderiv ℝ φ) z.1 z.2 A.1) := by
  have hx : DifferentiableAt ℝ Prod.fst z := differentiableAt_fst
  have hv : DifferentiableAt ℝ Prod.snd z := differentiableAt_snd
  have hd := (hp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hf := (hp.differentiableAt (by simp)).comp z hx
  have hg := hd.comp z hx
  change fderiv ℝ (fun x : R q × R q =>
    ((φ ∘ Prod.fst) x, (fderiv ℝ φ ∘ Prod.fst) x x.2)) z A = _
  rw [hf.fderiv_prodMk (hg.clm_apply hv), fderiv_clm_apply hg hv,
    fderiv_comp _ (hp.differentiableAt (by simp)) hx, fderiv_comp _ hd hx, fderiv_fst, fderiv_snd]
  exact Prod.ext rfl (congrArg (_ + ·) (hp.isSymmSndFDerivAt (by simp) _ _))

theorem lifted_transition [IsManifold 𝓘(ℝ, R q) ∞ N] (hh : SmoothTensor h)
    (hz : z.1 ∈ overlap d e) (A B : R q × R q) :
    let T := tangentTransition (changeCoord d e)
    lifted (h d) z A B = lifted (h e) (T z) (fderiv ℝ T z A) (fderiv ℝ T z B) := by
  have hp := change_smooth hz
  dsimp only
  rw [tangent_transition_deriv hp,tangent_transition_deriv hp]
  simp only [lifted,tangentTransition]
  rw [Atlas.pairing_diff hh hz,Atlas.pairing hh hz,Atlas.pairing hh hz]
  simp only [contract,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  abel

theorem lifted_nondegenerate (hh : PseudoMetric h) (hz : z.1 ∈ d.val.target)
    (A : R q × R q) (ha : ∀ B, lifted (h d) z A B = 0) : A = 0 := by
  have h1 := hh.2 d z.1 hz A.1 fun b => by simpa [lifted,contract] using ha (0,b)
  have h2 := hh.2 d z.1 hz A.2 fun b => by simpa [lifted,contract,h1] using ha (b,0)
  exact Prod.ext h1 h2

private def splitFrame (m k : Mat q) : (R q × R q) →ₗ[ℝ] (R q × R q) where
  toFun A :=
    let p := fun i => lower m A.2 i + lower k A.1 i / 2
    (fun i => p i + A.1 i / 2, fun i => p i - A.1 i / 2)
  map_add' A B := by
    ext i <;> simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,lower,mul_add,
      Finset.sum_add_distrib] <;> ring
  map_smul' t A := by
    have hl (H : Mat q) (u : R q) (i : Fin q) : lower H (t • u) i = t * lower H u i := by
      simp only [lower,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    ext i <;> simp only [Prod.smul_fst,Prod.smul_snd,hl,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply] <;> ring

private lemma splitFrame_pairing {m k : Mat q} (hm : ∀ i j, m i j = m j i)
    (hk : ∀ i j, k i j = k j i) (A B : R q × R q) :
    contract k A.1 B.1 + contract m A.2 B.1 + contract m A.1 B.2 =
      ∑ i, ((splitFrame m k A).1 i * (splitFrame m k B).1 i -
        (splitFrame m k A).2 i * (splitFrame m k B).2 i) := by
  calc
    _ = contract k A.1 B.1 / 2 + contract k B.1 A.1 / 2 +
          contract m B.1 A.2 + contract m A.1 B.2 := by
      rw [contract_comm hk B.1,contract_comm hm B.1]
      ring
    _ = _ := by
      simp only [← contraction,Finset.sum_div,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [splitFrame,LinearMap.coe_mk,AddHom.coe_mk]
        ring

lemma metric_derivative_symm (hh : SmoothTensor h) (hz : z.1 ∈ d.val.target) (i j : Fin q) :
    fderiv ℝ (h d) z.1 z.2 i j = fderiv ℝ (h d) z.1 z.2 j i := by
  have hd := ((hh.1 d).contDiffAt (d.val.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hl := line z.1 z.2
  have dh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  refine (apply_component (apply_component dh i) j).unique
    ((apply_component (apply_component dh j) i).congr_of_eventuallyEq ?_)
  filter_upwards [hl.continuousAt.preimage_mem_nhds
    (d.val.open_target.mem_nhds (by simpa using hz))] with t ht
  exact hh.2.1 d _ ht i j

theorem lifted_signature (hh : PseudoMetric h) (hz : z.1 ∈ d.val.target) :
    ∃ L : (R q × R q) ≃ₗ[ℝ] (R q × R q), ∀ A B, lifted (h d) z A B =
      ∑ i, ((L A).1 i * (L B).1 i - (L A).2 i * (L B).2 i) := by
  let L := splitFrame (h d z.1) (fderiv ℝ (h d) z.1 z.2)
  have he (A B : R q × R q) : lifted (h d) z A B =
      ∑ i, ((L A).1 i * (L B).1 i - (L A).2 i * (L B).2 i) :=
    splitFrame_pairing (hh.1.2.1 d _ hz) (metric_derivative_symm hh.1 hz) A B
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro A ha
    apply lifted_nondegenerate hh hz
    intro B
    simp [he,ha]
  exact ⟨LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,he⟩

theorem lift_metric [IsManifold 𝓘(ℝ,R q) ∞ N] (hh : PseudoMetric h) : LiftMetric h :=
  ⟨lifted_smooth hh.1,fun _ _ _ hd he => lifted_transition hh.1 ⟨hd,he⟩,
    fun _ _ hz => lifted_signature hh hz⟩

end Gromov.Curved
end
