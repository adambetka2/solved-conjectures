module

public import Gromov.EqualMetrics.ShiftRank
public import Gromov.EqualMetrics.Hypersurface

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Module
variable {F G : R n → R q} {p : ℕ}

def tangentMap (F G : R n → R q) (x : R n) : First n q :=
  (fderiv ℝ F x).toLinearMap.prod (fderiv ℝ G x).toLinearMap

def curvatureMap (F G : R n → R q) (x : R n) : Second n q where
  toFun u := (fderiv ℝ (fderiv ℝ F) x u).toLinearMap.prod
    (fderiv ℝ (fderiv ℝ G) x u).toLinearMap
  map_add' := by intro a b; ext v <;> simp
  map_smul' := by intro a b; ext v <;> simp

lemma Pair.flat (p : Pair F G) (x : R n) :
    FlatData (tangentMap F G x) (curvatureMap F G x) where
  inj := p.fi x
  gram u v := sub_eq_zero.mpr (p.gram x u v)
  tangent z v u := sub_eq_zero.mpr (p.tangent x z v u)
  symm z v := Prod.ext (hess_sym p.cf x z v) (hess_sym p.cg x z v)
  gauss a b u v := p.gauss_hess x a b u v

def condition (F G : R n → R q) (z : R n × R q) :=
  pull (tangentMap F G z.1) (z.2,G z.1)

def scalarForm (F G : R n → R q) (z : R n × R q) :=
  difference (curvatureMap F G z.1) (z.2,G z.1)

def dropTail (n p : ℕ) : R (n+p) →L[ℝ] R n :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Fin.castAdd p i))

def center (F : R n → R (n+p)) (z : R n × R (n+p)) := dropTail n p (F z.1 - z.2)

lemma center_smooth {A : R n → R (n+p)} (ha : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (center A) :=
  (dropTail n p).contDiff.comp ((ha.comp contDiff_fst).sub contDiff_snd)

lemma center_deriv {A : R n → R (n+p)} (ha : ContDiff ℝ ∞ A)
    (z v : R n × R (n+p)) :
    fderiv ℝ (center A) z v = dropTail n p (fderiv ℝ A z.1 v.1 - v.2) := by
  have he := (dropTail n p).hasFDerivAt.comp z
    ((((ha.differentiable (by simp)) z.1).hasFDerivAt.comp z
      (hasFDerivAt_fst (𝕜 := ℝ) (E := R n) (F := R (n+p)))).sub hasFDerivAt_snd)
  exact congrArg (fun M : R n × R (n+p) →L[ℝ] R n => M v) he.fderiv

lemma condition_apply (F G : R n → R q) (z : R n × R q) (i : Fin n) :
    condition F G z i = z.2 ⬝ᵥ fderiv ℝ F z.1 (basisVector i) -
      G z.1 ⬝ᵥ fderiv ℝ G z.1 (basisVector i) := rfl

lemma scalar_apply (F G : R n → R q) (z : R n × R q) (u : R n) (i : Fin n) :
    scalarForm F G z u i = z.2 ⬝ᵥ hess F z.1 u (basisVector i) -
      G z.1 ⬝ᵥ hess G z.1 u (basisVector i) := rfl

lemma condition_smooth (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (condition F G) := by
  have df := hf.fderiv_right (m := ∞) (by simp)
  have dg := hg.fderiv_right (m := ∞) (by simp)
  apply contDiff_pi.mpr
  intro i
  simp only [condition_apply,dotProduct]
  fun_prop

lemma scalar_continuous (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) :
    Continuous (fun z => (scalarForm F G z).toContinuousLinearMap) := by
  have df := (hf.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have dg := (hg.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have cg := hg.continuous
  apply continuous_clm_apply.mpr
  intro u
  apply continuous_pi
  intro i
  change Continuous (fun z => scalarForm F G z u i)
  simp only [scalar_apply,hess,dotProduct]
  fun_prop


lemma Pair.condition_deriv (p : Pair F G) (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (z v : R n × R q) (h : fderiv ℝ (condition F G) z v = 0) :
    leftPull (tangentMap F G z.1) (fderiv ℝ F z.1 v.1 - v.2) = scalarForm F G z v.1 := by
  ext i
  let a := basisVector i
  have hh := congrFun h i
  rw [← coord_deriv ((condition_smooth hf hg).differentiable (by simp))] at hh
  let π := (Prod.fst : R n × R q → R n)
  let β := (Prod.snd : R n × R q → R q)
  let U (x : R n) := fderiv ℝ F x a
  let V (x : R n) := fderiv ℝ G x a
  have dπ : Differentiable ℝ π := differentiable_fst
  have dβ : Differentiable ℝ β := differentiable_snd
  have dU : Differentiable ℝ U := along_d p.cf a
  have dV : Differentiable ℝ V := along_d p.cg a
  have dG : Differentiable ℝ G := hg.differentiable (by simp)
  have he := (dot_diff dβ (dU.comp dπ) z).sub (dot_diff (dG.comp dπ) (dV.comp dπ) z)
  have eq : fderiv ℝ (fun z => condition F G z i) z =
      part (U ∘ π) β z + part β (U ∘ π) z -
        (part (V ∘ π) (G ∘ π) z + part (G ∘ π) (V ∘ π) z) := he.fderiv
  rw [eq] at hh
  change part (U ∘ π) β z v + part β (U ∘ π) z v -
    (part (V ∘ π) (G ∘ π) z v + part (G ∘ π) (V ∘ π) z v) = 0 at hh
  rw [part_apply (dU.comp dπ),part_apply dβ,part_apply (dV.comp dπ),part_apply (dG.comp dπ),
    fderiv_comp _ (dU _) (dπ _),fderiv_comp _ (dV _) (dπ _),fderiv_comp _ (dG _) (dπ _)] at hh
  have hπ : fderiv ℝ π z v = v.1 := by rw [show fderiv ℝ π z = _ from hasFDerivAt_fst.fderiv]; rfl
  have hβ : fderiv ℝ β z v = v.2 := by rw [show fderiv ℝ β z = _ from hasFDerivAt_snd.fderiv]; rfl
  simp only [ContinuousLinearMap.comp_apply,hπ,hβ] at hh
  change z.2 ⬝ᵥ fderiv ℝ (fun y => fderiv ℝ F y a) z.1 v.1 + fderiv ℝ F z.1 a ⬝ᵥ v.2 -
    (G z.1 ⬝ᵥ fderiv ℝ (fun y => fderiv ℝ G y a) z.1 v.1 +
      fderiv ℝ G z.1 a ⬝ᵥ fderiv ℝ G z.1 v.1) = 0 at hh
  rw [along_apply p.cf,along_apply p.cg,dotProduct_comm _ v.2,
    dotProduct_comm _ (fderiv ℝ G z.1 v.1)] at hh
  change (fderiv ℝ F z.1 v.1 - v.2) ⬝ᵥ fderiv ℝ F z.1 a -
    (0:R q) ⬝ᵥ fderiv ℝ G z.1 a = z.2 ⬝ᵥ hess F z.1 v.1 a - G z.1 ⬝ᵥ hess G z.1 v.1 a
  rw [sub_dotProduct,zero_dotProduct,sub_zero,p.gram]
  linarith

end Gromov.EqualMetrics.Normal
end
