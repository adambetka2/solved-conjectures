module

public import Gromov.Physics.Core.Calculus
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Physics Set Topology Filter

namespace FiniteGLR.Elliptic

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {x : Vec n}

abbrev Frame (n : ℕ) := Fin n → Vec n → Vec n

def dir (v : Vec n) (u : Vec n → V) (x : Vec n) : V := fderiv ℝ u x v

def hess (u : Vec n → V) (x : Vec n) := fderiv ℝ (fderiv ℝ u) x

def lap (F : Frame n) (u : Vec n → V) (x : Vec n) : V :=
  ∑ i, hess u x (F i x) (F i x)

variable {u v : Vec n → V} {f g : Vec n → ℝ}

theorem smooth_d (h : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (fderiv ℝ u) x :=
  h.fderiv_right (by simp)

theorem smooth_dir (a : Vec n) (h : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (dir a u) x :=
  (smooth_d h).clm_apply contDiffAt_const

theorem smooth_hess (h : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (hess u) x :=
  smooth_d (smooth_d h)

theorem diff (h : ContDiffAt ℝ ∞ u x) : DifferentiableAt ℝ u x :=
  h.differentiableAt (by simp)

theorem near_diff (h : ContDiffAt ℝ ∞ u x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y := by
  filter_upwards [(h.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with _ hy
  exact hy.differentiableAt one_ne_zero

theorem dir_congr (a : Vec n) (h : u =ᶠ[𝓝 x] v) : dir a u x = dir a v x := by
  rw [dir, dir, h.fderiv_eq]

theorem dir_dir (a b : Vec n) (hu : ContDiffAt ℝ ∞ u x) :
    dir a (dir b u) x = hess u x a b := by
  let e := ContinuousLinearMap.apply ℝ V b
  have he := e.hasFDerivAt.comp x (diff (smooth_d hu)).hasFDerivAt
  change fderiv ℝ (e ∘ fderiv ℝ u) x a = _
  rw [he.fderiv]
  rfl

theorem dir_swap (a b : Vec n) (hu : ContDiffAt ℝ ∞ u x) :
    dir a (dir b u) x = dir b (dir a u) x := by
  rw [dir_dir a b hu, dir_dir b a hu]
  exact (hu.isSymmSndFDerivAt (by simp)).eq a b

theorem dir_add (a : Vec n) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dir a (fun y => u y + v y) x = dir a u x + dir a v x := by
  rw [dir, fderiv_fun_add hu hv]
  rfl

theorem dir_sum {ι : Type} [Fintype ι] {w : ι → Vec n → V} (a : Vec n)
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) :
    dir a (fun y => ∑ i, w i y) x = ∑ i, dir a (w i) x := by
  unfold dir
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hw i).hasFDerivAt).fderiv]
  exact map_sum (ContinuousLinearMap.apply ℝ V a) _ _

theorem dir_mul (a : Vec n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir a (fun y => f y * g y) x = dir a f x * g x + f x * dir a g x := by
  change fderiv ℝ (f * g) x a = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  change f x * fderiv ℝ g x a + g x * fderiv ℝ f x a = _
  unfold dir
  ring

theorem dir_apply {B : Vec n → V →L[ℝ] W} (a : Vec n)
    (hB : DifferentiableAt ℝ B x) (hu : DifferentiableAt ℝ u x) :
    dir a (fun y => B y (u y)) x = B x (dir a u x) + (dir a B x) (u x) := by
  rw [dir, fderiv_clm_apply hB hu]
  rfl

theorem dir_const_apply (B : V →L[ℝ] W) (a : Vec n) (hu : DifferentiableAt ℝ u x) :
    dir a (fun y => B (u y)) x = B (dir a u x) := by
  change fderiv ℝ (B ∘ u) x a = _
  rw [(B.hasFDerivAt.comp x hu.hasFDerivAt).fderiv]
  rfl

theorem lap_dir (F : Frame n) (hu : ContDiffAt ℝ ∞ u x) :
    lap F u x = ∑ i, dir (F i x) (dir (F i x) u) x :=
  Finset.sum_congr rfl fun _ _ => (dir_dir _ _ hu).symm

theorem lap_add (F : Frame n) (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    lap F (fun y => u y + v y) x = lap F u x + lap F v x := by
  rw [lap_dir F (hu.add hv), lap_dir F hu, lap_dir F hv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := F i x
  have he : dir a (fun y => u y + v y) =ᶠ[𝓝 x] fun y => dir a u y + dir a v y := by
    filter_upwards [near_diff hu, near_diff hv] with y hy hz
    exact dir_add a hy hz
  exact (dir_congr a he).trans (dir_add a (diff (smooth_dir _ hu)) (diff (smooth_dir _ hv)))

theorem lap_sum (F : Frame n) {ι : Type} [Fintype ι] {w : ι → Vec n → V}
    (hw : ∀ i, ContDiffAt ℝ ∞ (w i) x) :
    lap F (fun y => ∑ i, w i y) x = ∑ i, lap F (w i) x := by
  have hu : ContDiffAt ℝ ∞ (fun y => ∑ i, w i y) x := ContDiffAt.sum fun i _ => hw i
  rw [lap_dir F hu]
  simp_rw [fun i => lap_dir F (hw i)]
  rw [Finset.sum_comm (f := fun i j => dir (F j x) (dir (F j x) (w i)) x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := F i x
  have he : dir a (fun y => ∑ j, w j y) =ᶠ[𝓝 x] fun y => ∑ j, dir a (w j) y := by
    filter_upwards [Filter.eventually_all.mpr (fun j => near_diff (hw j))] with y hy
    exact dir_sum a hy
  exact (dir_congr a he).trans (dir_sum a (fun j => diff (smooth_dir _ (hw j))))

theorem lap_const_mul (F : Frame n) (c : ℝ) (hf : ContDiffAt ℝ ∞ f x) :
    lap F (fun y => c * f y) x = c * lap F f x := by
  rw [lap_dir F (contDiffAt_const.mul hf), lap_dir F hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := F i x
  let m := c • ContinuousLinearMap.id ℝ ℝ
  have he : dir a (fun y => c * f y) =ᶠ[𝓝 x] fun y => m (dir a f y) := by
    filter_upwards [near_diff hf] with y hy
    exact dir_const_apply m _ hy
  exact (dir_congr a he).trans (dir_const_apply m _ (diff (smooth_dir a hf)))

theorem lap_mul (F : Frame n) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    lap F (fun y => f y * g y) x =
      lap F f x * g x + f x * lap F g x + 2 * ∑ i, dir (F i x) f x * dir (F i x) g x := by
  rw [lap_dir F (hf.mul hg), lap_dir F hf, lap_dir F hg, Finset.sum_mul, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := F i x
  have he : dir a (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => dir a f y * g y + f y * dir a g y := by
    filter_upwards [near_diff hf, near_diff hg] with y hy hz
    exact dir_mul a hy hz
  have hdf := diff (smooth_dir a hf)
  have hdg := diff (smooth_dir a hg)
  rw [dir_congr a he, dir_add (u := fun y => dir a f y * g y) (v := fun y => f y * dir a g y) a (hdf.mul (diff hg)) ((diff hf).mul hdg),
    dir_mul a hdf (diff hg), dir_mul a (diff hf) hdg]
  dsimp only [a]
  ring

section Norm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : Vec n → E}

theorem dir_inner (a : Vec n) {z : Vec n → E} (hw : DifferentiableAt ℝ w x)
    (hz : DifferentiableAt ℝ z x) :
    dir a (fun y => inner ℝ (w y) (z y)) x =
      inner ℝ (dir a w x) (z x) + inner ℝ (w x) (dir a z x) := by
  rw [dir, (hw.hasFDerivAt.inner ℝ hz.hasFDerivAt).fderiv]
  rw [add_comm]
  rfl

theorem dir_sq (a : Vec n) (hw : DifferentiableAt ℝ w x) :
    dir a (fun y => ‖w y‖ ^ 2) x = 2 * inner ℝ (w x) (dir a w x) := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [dir_inner a hw hw, real_inner_comm (dir a w x), two_mul]

theorem lap_sq (F : Frame n) (hw : ContDiffAt ℝ ∞ w x) :
    lap F (fun y => ‖w y‖ ^ 2) x =
      2 * ∑ i, ‖dir (F i x) w x‖ ^ 2 + 2 * inner ℝ (w x) (lap F w x) := by
  rw [lap_dir F (hw.norm_sq ℝ), lap_dir F hw, inner_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := F i x
  have he : dir a (fun y => ‖w y‖ ^ 2) =ᶠ[𝓝 x] fun y => 2 * inner ℝ (w y) (dir a w y) := by
    filter_upwards [near_diff hw] with y hy
    exact dir_sq a hy
  let m := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  rw [dir_congr a he]
  refine (dir_const_apply m a (diff (hw.inner ℝ (smooth_dir a hw)))).trans ?_
  rw [dir_inner a (diff hw) (diff (smooth_dir a hw)), real_inner_self_eq_norm_sq]
  exact mul_add _ _ _

end Norm

theorem real_second_nonpos {φ : ℝ → ℝ} (hm : IsLocalMax φ 0) (hc : ContinuousAt φ 0) :
    deriv (deriv φ) 0 ≤ 0 := by
  by_contra! h
  have hn := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have he : φ =ᶠ[𝓝 0] fun _ => φ 0 := by
    filter_upwards [hm, hn] with y hy hz
    exact le_antisymm hy hz
  have h0 := he.deriv.deriv_eq
  simp at h0
  exact h.ne' h0

theorem hess_nonpos (a : Vec n) (hf : ContDiffAt ℝ ∞ f x) (hm : IsLocalMax f x) :
    hess f x a a ≤ 0 := by
  let l := fun t : ℝ => x + t • a
  have h0 : l 0 = x := by simp [l]
  have hl (t : ℝ) : HasDerivAt l a t := by
    simpa [l] using (((hasDerivAt_id' t).smul_const a).const_add x)
  have ht : Tendsto l (𝓝 0) (𝓝 x) := h0 ▸ (hl 0).continuousAt
  have hmax : IsLocalMax (f ∘ l) 0 := by
    change ∀ᶠ t in 𝓝 0, f (l t) ≤ f (l 0)
    rw [h0]
    exact ht.eventually hm
  have he : deriv (f ∘ l) =ᶠ[𝓝 0] dir a f ∘ l := by
    filter_upwards [ht.eventually (near_diff hf)] with t h
    exact (h.hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hc : ContinuousAt (f ∘ l) 0 :=
    (show ContinuousAt f (l 0) from h0.symm ▸ hf.continuousAt).comp (hl 0).continuousAt
  have hd : DifferentiableAt ℝ (dir a f) (l 0) := by rw [h0]; exact diff (smooth_dir a hf)
  have hr := real_second_nonpos hmax hc
  rw [he.deriv_eq, (hd.hasFDerivAt.comp_hasDerivAt 0 (hl 0)).deriv, h0] at hr
  exact (dir_dir a a hf) ▸ hr

theorem lap_nonpos (F : Frame n) (hf : ContDiffAt ℝ ∞ f x) (hm : IsLocalMax f x) :
    lap F f x ≤ 0 := Finset.sum_nonpos fun _ _ => hess_nonpos _ hf hm

theorem fderiv_dir (a : Vec n) (hu : ContDiffAt ℝ ∞ u x) :
    fderiv ℝ (dir a u) x = hess u x a := by
  ext b
  exact (dir_swap b a hu).trans (dir_dir a b hu)

theorem hess_dir (a b c : Vec n) (hu : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y) :
    hess (dir a u) x b c = dir a (hess u) x b c := by
  have he : fderiv ℝ (dir a u) =ᶠ[𝓝 x] dir a (fderiv ℝ u) := by
    filter_upwards [hu] with y hy
    exact fderiv_dir a hy
  rw [hess, he.fderiv_eq, fderiv_dir a (smooth_d hu.self_of_nhds)]
  rfl

theorem dir_lap (a : Vec n) {F : Frame n} (hF : ∀ i, ContDiffAt ℝ ∞ (F i) x)
    (hu : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y) :
    dir a (lap F u) x = lap F (dir a u) x +
      ∑ i, (hess u x (F i x) (dir a (F i) x) + hess u x (dir a (F i) x) (F i x)) := by
  have hh := smooth_hess hu.self_of_nhds
  unfold lap
  rw [dir_sum (w := fun i y => hess u y (F i y) (F i y)) a
    (fun i => diff ((hh.clm_apply (hF i)).clm_apply (hF i))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dir_apply (B := fun y => hess u y (F i y)) a (diff (hh.clm_apply (hF i))) (diff (hF i)),
    dir_apply a (diff hh) (diff (hF i)), hess_dir a _ _ hu]
  rw [show ∀ (T S : Vec n →L[ℝ] V) v, (T + S) v = T v + S v from fun _ _ _ => rfl]
  abel

end FiniteGLR.Elliptic
end
