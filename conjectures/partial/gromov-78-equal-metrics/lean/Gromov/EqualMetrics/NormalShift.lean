module

public import Gromov.EqualMetrics.PairedShapes

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

variable {F G : Surface n} {y : R n → R n} {b : R n → ℝ}

def shift (F : Surface n) (y : R n → R n) (b : R n → ℝ) (s : ℝ) (x : R n) :=
  F x - (fderiv ℝ F x (y x) + (s * b x) • normal F x)

lemma shift_diff (hf : ContDiff ℝ 2 F) (hi : ∀ x, Function.Injective (fderiv ℝ F x))
    (hy : Differentiable ℝ y) (hb : Differentiable ℝ b) (s : ℝ) :
    Differentiable ℝ (shift F y b s) :=
  (hf.differentiable (by norm_num)).sub (((dframe hf).clm_apply hy).add
    (((differentiable_const s).mul hb).smul (normal_diff hf hi)))

lemma normal_orth (hf : ContDiff ℝ 2 F) (hi : ∀ x, Function.Injective (fderiv ℝ F x))
    (x u : R n) : normal F x ⬝ᵥ fderiv ℝ (normal F) x u = 0 := by
  have he := dot_deriv (normal_diff hf hi) (normal_diff hf hi) x u
  rw [show (fun z => normal F z ⬝ᵥ normal F z) = fun _ => 1 from funext (fun z => unit (hi z)),
    fderiv_fun_const] at he
  change (0 : ℝ) = _ at he
  linarith only [he]

lemma normal_tan (hf : ContDiff ℝ 2 F) (hi : ∀ x, Function.Injective (fderiv ℝ F x))
    (x u v : R n) : fderiv ℝ F x v ⬝ᵥ fderiv ℝ (normal F) x u = -shape F x u v := by
  have he := dot_deriv (normal_diff hf hi) (along_d hf v) x u
  rw [show (fun z => normal F z ⬝ᵥ fderiv ℝ F z v) = fun _ => 0 from funext (fun z => perp F z v),
    fderiv_fun_const,along_apply hf] at he
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he.symm)

lemma velocity (hf : ContDiff ℝ 2 F) (hi : ∀ x, Function.Injective (fderiv ℝ F x))
    (hy : Differentiable ℝ y) (hb : Differentiable ℝ b) (s : ℝ) (x u : R n) :
    fderiv ℝ (shift F y b s) x u = fderiv ℝ F x u -
      ((fderiv ℝ F x (fderiv ℝ y x u) + hess F x u (y x)) +
        ((s * b x) • fderiv ℝ (normal F) x u + (s * fderiv ℝ b x u) • normal F x)) := by
  have hf' := hf.differentiable (by norm_num)
  have he := (hf' x).hasFDerivAt.sub (((dframe hf x).hasFDerivAt.clm_apply
    (hy x).hasFDerivAt).add (((hb x).hasFDerivAt.const_mul s).smul
    (normal_diff hf hi x).hasFDerivAt))
  exact congrArg (fun L : R n →L[ℝ] R (n+1) => L u) he.fderiv

lemma vertical (hf : ContDiff ℝ 2 F) (hi : ∀ x, Function.Injective (fderiv ℝ F x))
    (hy : Differentiable ℝ y) (hb : Differentiable ℝ b) (s : ℝ) (x u : R n) :
    normal F x ⬝ᵥ fderiv ℝ (shift F y b s) x u =
      -(shape F x u (y x) + s * fderiv ℝ b x u) := by
  rw [velocity hf hi hy hb]
  simp only [dotProduct_sub,dotProduct_add,perp,dotProduct_smul,normal_orth hf hi,unit (hi x),
    smul_eq_mul,mul_zero,mul_one,zero_add,zero_sub,shape]

lemma horizontal (hf : ContDiff ℝ 2 F) (hi : ∀ x, Function.Injective (fderiv ℝ F x))
    (hy : Differentiable ℝ y) (hb : Differentiable ℝ b) (s : ℝ) (x u v : R n) :
    fderiv ℝ F x v ⬝ᵥ fderiv ℝ (shift F y b s) x u =
      fderiv ℝ F x v ⬝ᵥ fderiv ℝ F x u -
      (fderiv ℝ F x v ⬝ᵥ fderiv ℝ F x (fderiv ℝ y x u) +
       fderiv ℝ F x v ⬝ᵥ hess F x u (y x)) + s * b x * shape F x u v := by
  rw [velocity hf hi hy hb]
  simp only [dotProduct_sub,dotProduct_add,dotProduct_smul,normal_tan hf hi,
    dotProduct_comm (fderiv ℝ F x v) (normal F x),perp,smul_eq_mul]
  ring

lemma Pair.row (p : Pair F G) (hy : Differentiable ℝ y) (hb : Differentiable ℝ b)
    (hc : ∀ x, G x = fderiv ℝ G x (y x) + b x • normal G x)
    {s : ℝ} (hs : s*s = 1) (x : R n) (i : Fin (n+1)) :
    ∃ a : R n, ∀ u, fderiv ℝ (shift F y b s) x u i =
      shape F x u a - s * shape G x u a := by
  obtain ⟨v,r,hr⟩ := frame_coords (p.fi x) (basisVector i)
  refine ⟨(s*b x) • v - r • y x,fun u => ?_⟩
  have hz : shift G y b 1 = fun _ => 0 := by
    funext z
    unfold shift
    rw [one_mul,← hc,sub_self]
  have hv := vertical p.cg p.gi hy hb 1 x u
  have ht := horizontal p.cg p.gi hy hb 1 x u v
  rw [hz,fderiv_fun_const] at hv ht
  change normal G x ⬝ᵥ 0 = _ at hv
  change fderiv ℝ G x v ⬝ᵥ 0 = _ at ht
  rw [dotProduct_zero,one_mul] at hv ht
  have he : fderiv ℝ b x u = -shape G x u (y x) := by linarith only [hv]
  have hi : fderiv ℝ F x v ⬝ᵥ fderiv ℝ (shift F y b s) x u =
      s*b x * shape F x u v - b x * shape G x u v := by
    rw [horizontal p.cf p.fi hy hb,p.gram,p.gram,p.tangent]
    linarith only [ht]
  rw [← show basisVector i ⬝ᵥ fderiv ℝ (shift F y b s) x u =
    fderiv ℝ (shift F y b s) x u i by simp [basisVector],hr,add_dotProduct,hi,
    smul_dotProduct,vertical p.cf p.fi hy hb,he,smul_eq_mul]
  unfold shape hess
  rw [map_sub,map_smul,map_smul,map_sub,map_smul,map_smul,dotProduct_sub,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul]
  simp only [smul_eq_mul]
  linear_combination b x * (normal G x ⬝ᵥ fderiv ℝ (fderiv ℝ G) x u v) * hs

end Gromov.EqualMetrics.Normal
end
