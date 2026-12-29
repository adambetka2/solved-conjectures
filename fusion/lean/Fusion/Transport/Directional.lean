module

public import Fusion.Transport.Illumination
public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace CellTest

abbrev Test := ℝ × ℝ → ℝ

variable {S : Cell} {K : Coefficients S} {u v : Test} {f g : ℝ → ℝ}

def point (z : Rect S) : ℝ × ℝ := (z.1, z.2)

def along (z : Rect S) (i j : ℝ) (u : Test) (t : ℝ) : ℝ :=
  u (z.1.val + t * i, z.2.val + t * j)

def gen (K : Coefficients S) (u : Test) (z : Rect S) : ℝ :=
  let x := z.1.val
  let y := z.2.val
  S.a ^ 2 * (deriv (deriv (along z 1 0 u)) 0 + deriv (deriv (along z 0 1 u)) 0) +
  K.weight z * deriv (deriv (along z x (-y) u)) 0 +
  ((K.weight z + K.variation z) * x + K.driftX z) * deriv (along z 1 0 u) 0 +
  ((K.weight z - K.variation z) * y + K.driftY z) * deriv (along z 0 1 u) 0

def tensor (f g : ℝ → ℝ) : Test := fun x => f x.1 * g x.2

theorem tensor_smooth (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (tensor f g) :=
  (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)

theorem along_smooth (hu : ContDiff ℝ 2 u) (z : Rect S) (i j : ℝ) :
    ContDiff ℝ 2 (along z i j u) :=
  hu.comp ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk
    (contDiff_const.add (contDiff_id.mul contDiff_const)))

theorem deriv_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv (n := 1) |>.mp hf).2.2

theorem gen_add (K : Coefficients S) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (z : Rect S) :
    gen K (u + v) z = gen K u z + gen K v z := by
  have h (i j : ℝ) :
      deriv (along z i j (u + v)) = deriv (along z i j u) + deriv (along z i j v) :=
    funext fun t => deriv_add ((along_smooth hu z i j).differentiable (by decide) t)
      ((along_smooth hv z i j).differentiable (by decide) t)
  have h' (i j : ℝ) : deriv (deriv (along z i j u) + deriv (along z i j v)) 0 =
      deriv (deriv (along z i j u)) 0 + deriv (deriv (along z i j v)) 0 :=
    deriv_add ((deriv_smooth (along_smooth hu z i j)).differentiable one_ne_zero 0)
      ((deriv_smooth (along_smooth hv z i j)).differentiable one_ne_zero 0)
  simp only [gen, h, h', Pi.add_apply]
  ring

theorem gen_scale (K : Coefficients S) (hu : ContDiff ℝ 2 u) (c : ℝ) (z : Rect S) :
    gen K (c • u) z = c * gen K u z := by
  have h (i j : ℝ) :
      deriv (along z i j (c • u)) = fun t => c * deriv (along z i j u) t :=
    funext fun t => deriv_const_mul c ((along_smooth hu z i j).differentiable (by decide) t)
  have h' (i j : ℝ) : deriv (fun t => c * deriv (along z i j u) t) 0 =
      c * deriv (deriv (along z i j u)) 0 :=
    deriv_const_mul c ((deriv_smooth (along_smooth hu z i j)).differentiable one_ne_zero 0)
  simp only [gen, h, h']
  ring

theorem gen_const (K : Coefficients S) (c : ℝ) (z : Rect S) : gen K (fun _ => c) z = 0 := by
  have h (i j : ℝ) : along z i j (fun _ => c) = fun _ => c := rfl
  simp [gen, h]

theorem tensor_deriv (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : Rect S)
    (i j t : ℝ) :
    deriv (along z i j (tensor f g)) t =
      deriv f (z.1.val + t * i) * i * g (z.2.val + t * j) +
      f (z.1.val + t * i) * (deriv g (z.2.val + t * j) * j) := by
  have dx := ((hasDerivAt_id' t).mul_const i).const_add z.1.val
  have dy := ((hasDerivAt_id' t).mul_const j).const_add z.2.val
  rw [one_mul] at dx dy
  exact (((hf.differentiable (by decide) _).hasDerivAt.comp t dx).mul
    ((hg.differentiable (by decide) _).hasDerivAt.comp t dy)).deriv

theorem tensor_second (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : Rect S)
    (i j : ℝ) :
    deriv (deriv (along z i j (tensor f g))) 0 =
      deriv (deriv f) z.1 * i ^ 2 * g z.2 + 2 * i * j * deriv f z.1 * deriv g z.2 +
      f z.1 * (deriv (deriv g) z.2 * j ^ 2) := by
  have dx := ((hasDerivAt_id' (0 : ℝ)).mul_const i).const_add z.1.val
  have dy := ((hasDerivAt_id' (0 : ℝ)).mul_const j).const_add z.2.val
  rw [one_mul] at dx dy
  have df := (hf.differentiable (by decide) _).hasDerivAt.comp 0 dx
  have dg := (hg.differentiable (by decide) _).hasDerivAt.comp 0 dy
  have ddf := ((deriv_smooth hf).differentiable one_ne_zero _).hasDerivAt.comp 0 dx
  have ddg := ((deriv_smooth hg).differentiable one_ne_zero _).hasDerivAt.comp 0 dy
  rw [funext (tensor_deriv hf hg z i j)]
  refine ((((ddf.mul_const i).mul dg).add (df.mul (ddg.mul_const j))).deriv).trans ?_
  simp only [Function.comp_apply, zero_mul, add_zero]
  ring

theorem gen_tensor (K : Coefficients S) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : Rect S) :
    gen K (tensor f g) z = K.operate f g z := by
  simp only [gen, tensor_second hf hg, tensor_deriv hf hg, zero_mul, add_zero,
    Coefficients.operate, projected]
  ring

end CellTest

end Fusion.Transport
