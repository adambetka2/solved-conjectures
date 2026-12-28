module

public import ControlledCurvature.FlatMetrics
public import Gromov.LocalDecomp.TorusPerturb

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

open Finset Gromov.LocalDecomp Gromov.LocalDecomp.Torus Gromov.LocalDecomp.TorusPerturb
open Gromov.LocalDecomp.LocalEmbed Gromov.Curved

variable {m q : ℕ}

def circlePair (q : ℕ) : Fin q × Fin 2 ≃ Fin (2*q) :=
  finProdFinEquiv.trans (finCongr (mul_comm q 2))

private lemma pair_div (a : Fin q) (b : Fin 2) : (circlePair q (a,b)).val / 2 = a.val := by
  change (b.val + 2*a.val) / 2 = a.val
  omega

private lemma pair_mod (a : Fin q) (b : Fin 2) : (circlePair q (a,b)).val % 2 = b.val := by
  change (b.val + 2*a.val) % 2 = b.val
  omega

lemma circle_sum (f : Fin (2*q) → ℝ) :
    ∑ r, f r = ∑ a : Fin q, (f (circlePair q (a,0)) + f (circlePair q (a,1))) := by
  rw [← Equiv.sum_comp (circlePair q),Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

def waves (M : Fin m → Fin q → ℤ) (w : Fin q → ℝ) :=
  multiCircleCoord (fun a i => M i a) w

def waveGram (M : Fin m → Fin q → ℤ) (w : Fin q → ℝ) : Mat m :=
  fun i j => ∑ a, w a * M i a * M j a

variable (M : Fin m → Fin q → ℤ) (w : Fin q → ℝ)

lemma waves_pair (hw : ∀ a, 0 ≤ w a) (x : R m) (a : Fin q) :
    (waves M w x (circlePair q (a,0)))^2 + (waves M w x (circlePair q (a,1)))^2 = w a := by
  simp only [waves,multiCircleCoord,pair_div,pair_mod,Fin.val_zero,Fin.val_one,one_ne_zero,Fin.eta,
    ↓reduceIte,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,Real.sq_sqrt (hw a)]

theorem waves_dot (hw : ∀ a, 0 ≤ w a) (x : R m) :
    waves M w x ⬝ᵥ waves M w x = ∑ a, w a := by
  rw [dotProduct,circle_sum]
  exact sum_congr rfl fun a _ => by simpa only [sq] using waves_pair M w hw x a

theorem waves_induced (hw : ∀ a, 0 ≤ w a) (x : R m) :
    induced (fun _ => flatMetric (2*q)) (waves M w) x = waveGram M w := by
  funext i j
  rw [induced,flat_contract,dotProduct,circle_sum,waveGram]
  refine sum_congr rfl fun a _ => ?_
  simp only [waves,multiCircleCoord_fderiv,pair_div,pair_mod,Fin.val_zero,Fin.val_one,one_ne_zero,Fin.eta,↓reduceIte]
  let t := ∑ l, (M l a:ℝ)*x l
  calc
    _ = (Real.sqrt (w a))^2 * M i a * M j a * (Real.sin t ^ 2 + Real.cos t ^ 2) := by
      unfold t
      ring
    _ = _ := by rw [Real.sq_sqrt (hw a),Real.sin_sq_add_cos_sq,mul_one]

lemma waveGram_contract (u v : R m) :
    contract (waveGram M w) u v = ∑ a, w a * frequency M u a * frequency M v a := by
  simp only [contract,waveGram,frequency,sum_mul,mul_sum]
  conv_lhs => enter [2,i]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

private lemma derivative_component {F : R m → R q} (hf : ContDiff ℝ ∞ F)
    (x u v : R m) (r : Fin q) :
    second F x u v r = fderiv ℝ (fun y => fderiv ℝ F y v r) x u := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) r
  have hh := ((hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiable (by simp) x).hasFDerivAt
  have ht := L.hasFDerivAt.comp x (hh.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x))
  rw [show (fun y => fderiv ℝ F y v r) = L ∘ (fun y => fderiv ℝ F y v) from rfl,ht.fderiv]
  simp [second,L]

lemma waves_second (x u v : R m) (a : Fin q) (b : Fin 2) :
    second (waves M w) x u v (circlePair q (a,b)) =
      -waves M w x (circlePair q (a,b)) * frequency M u a * frequency M v a := by
  have he (i j : Fin m) :
      second (waves M w) x (basisVector i) (basisVector j) (circlePair q (a,b)) =
        -waves M w x (circlePair q (a,b)) * M i a * M j a := by
    unfold waves
    rw [derivative_component (multiCircleCoord_smooth _ _), multiCircleCoord_snd_fderiv]
    simp only [multiCircleCoord,pair_div,pair_mod,Fin.eta]
    split <;> ring
  let L := fderiv ℝ (fderiv ℝ (waves M w)) x
  have hL : L u v (circlePair q (a,b)) =
      ∑ i, u i * (∑ j, v j * second (waves M w) x (basisVector i) (basisVector j)
        (circlePair q (a,b))) := by
    let B : R m →L[ℝ] R (2*q) := (ContinuousLinearMap.apply ℝ (R (2*q)) v).comp L
    change B u (circlePair q (a,b)) = _
    rw [clm_apply_coord_sum]
    exact sum_congr rfl fun i _ => congrArg (u i * ·)
      (clm_apply_coord_sum (L (basisVector i)) v (circlePair q (a,b)))
  rw [show second (waves M w) x u v = L u v from rfl,hL]
  simp only [he,frequency,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem waves_acceleration (hw : ∀ a, 0 ≤ w a) (x u : R m) :
    second (waves M w) x u u ⬝ᵥ second (waves M w) x u u =
      ∑ a, w a * (frequency M u a)^4 := by
  rw [dotProduct,circle_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [waves_second,waves_second,← waves_pair M w hw x a]
  ring

end Gromov.Controlled
end
