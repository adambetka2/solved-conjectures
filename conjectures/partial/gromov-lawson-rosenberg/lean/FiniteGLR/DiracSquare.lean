module

public import FiniteGLR.FrameLaplacian

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Physics Set Topology Filter

namespace FiniteGLR.Elliptic

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {x : Vec n}

abbrev First (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V × (Vec n →L[ℝ] V)

abbrev Source (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Vec n → First n V →L[ℝ] V

def first (u : Vec n → V) (x : Vec n) : First n V := (u x, fderiv ℝ u x)

def frameDirac (F : Frame n) (c : Fin n → V →L[ℝ] V) (B : Vec n → V →L[ℝ] V)
    (u : Vec n → V) (x : Vec n) : V :=
  (∑ i, c i (fderiv ℝ u x (F i x))) + B x (u x)

def evaluate (v : Vec n) : First n V →L[ℝ] V :=
  (ContinuousLinearMap.apply ℝ V v).comp (ContinuousLinearMap.snd ℝ _ _)

def lower (F : Frame n) (c : Fin n → V →L[ℝ] V) (B : Vec n → V →L[ℝ] V) :
    Source n V := fun x => ∑ i, (c i).comp
      ((∑ j, (c j).comp (evaluate (dir (F i x) (F j) x))) +
        (B x).comp (evaluate (F i x)) +
        (dir (F i x) B x).comp (ContinuousLinearMap.fst ℝ _ _))

structure Generators (c : Fin n → V →L[ℝ] V) : Prop where
  sq : ∀ i v, c i (c i v) = -v
  skew : ∀ i j, i ≠ j → ∀ v, c i (c j v) = -(c j (c i v))

variable {F : Frame n} {c : Fin n → V →L[ℝ] V} {B : Vec n → V →L[ℝ] V}
    {u : Vec n → V}

theorem first_smooth (hu : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (first u) x :=
  hu.prodMk (smooth_d hu)

theorem dir_first (a : Vec n) (hu : ContDiffAt ℝ ∞ u x) :
    dir a (first u) x = (dir a u x, hess u x a) := by
  unfold dir first
  rw [((diff hu).hasFDerivAt.prodMk (diff (smooth_d hu)).hasFDerivAt).fderiv]
  rfl

theorem evaluate_smooth {v : Vec n → Vec n} (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => evaluate (V := V) (v y)) x :=
  by
    let A : Vec n →L[ℝ] (Vec n →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V
    have hA := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := Vec n)
      (F := (Vec n →L[ℝ] V) →L[ℝ] V) A
    have hh := hA.contDiffAt.comp x hv
    exact hh.clm_comp (contDiffAt_const (c := ContinuousLinearMap.snd ℝ V (Vec n →L[ℝ] V)))

theorem lower_smooth (hF : ∀ i, ContDiffAt ℝ ∞ (F i) x) (hB : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (lower F c B) x := by
  have hd (i j : Fin n) : ContDiffAt ℝ ∞ (fun y => dir (F i y) (F j) y) x :=
    (smooth_d (hF j)).clm_apply (hF i)
  apply ContDiffAt.sum
  intro i _
  exact contDiffAt_const.clm_comp <| ((ContDiffAt.sum fun j _ =>
    contDiffAt_const.clm_comp (evaluate_smooth (hd i j))).add
      (hB.clm_comp (evaluate_smooth (hF i)))).add
        (((smooth_d hB).clm_apply (hF i)).clm_comp contDiffAt_const)

theorem sum_clm_apply {ι : Type} [Fintype ι] (A : ι → V →L[ℝ] W) (v : V) :
    (∑ i, A i) v = ∑ i, A i v := map_sum (ContinuousLinearMap.apply ℝ W v) _ _

theorem lower_apply (F : Frame n) (c : Fin n → V →L[ℝ] V) (B : Vec n → V →L[ℝ] V)
    (u : Vec n → V) (x : Vec n) :
    lower F c B x (first u x) =
      ∑ i, c i ((∑ j, c j (fderiv ℝ u x (dir (F i x) (F j) x))) +
        B x (dir (F i x) u x) + (dir (F i x) B x) (u x)) := by
  simp only [lower, sum_clm_apply, ContinuousLinearMap.comp_apply,
    show ∀ (T S : First n V →L[ℝ] V) v, (T + S) v = T v + S v from fun _ _ _ => rfl]
  rfl

theorem Generators.hessian (hc : Generators c) (F : Frame n) (hu : ContDiffAt ℝ ∞ u x) :
    (∑ i, ∑ j, c i (c j (hess u x (F i x) (F j x)))) = -lap F u x := by
  let T (i j : Fin n) := c i (c j (hess u x (F i x) (F j x)))
  have off (i j) : T i j + T j i =
      if i = j then -(hess u x (F i x) (F i x) + hess u x (F i x) (F i x)) else 0 := by
    split
    · subst j
      simp only [T, hc.sq, neg_add]
    · rename_i h
      have hh : hess u x (F i x) (F j x) = hess u x (F j x) (F i x) :=
        (hu.isSymmSndFDerivAt (by simp)).eq _ _
      unfold T
      rw [hc.skew _ _ h, hh, neg_add_cancel]
  change (∑ i, ∑ j, T i j) = _
  refine (smul_right_injective V (show (2 : ℝ) ≠ 0 by norm_num)) ?_
  dsimp only
  rw [two_smul, two_smul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, off]
  simp [lap, Finset.sum_neg_distrib, Finset.sum_add_distrib]

theorem dir_frameDirac (a : Vec n) (c : Fin n → V →L[ℝ] V)
    (hF : ∀ i, ContDiffAt ℝ ∞ (F i) x) (hB : ContDiffAt ℝ ∞ B x) (hu : ContDiffAt ℝ ∞ u x) :
    dir a (frameDirac F c B u) x =
      (∑ j, c j (hess u x a (F j x))) +
        ((∑ j, c j (fderiv ℝ u x (dir a (F j) x))) +
          B x (dir a u x) + (dir a B x) (u x)) := by
  let z := fun j y => fderiv ℝ u y (F j y)
  have hz (j) : DifferentiableAt ℝ (z j) x := diff ((smooth_d hu).clm_apply (hF j))
  have hs (j) : DifferentiableAt ℝ (fun y => c j (z j y)) x :=
    (c j).differentiableAt.comp x (hz j)
  have hm : DifferentiableAt ℝ (fun y => ∑ j, c j (z j y)) x :=
    DifferentiableAt.fun_sum fun j _ => hs j
  unfold frameDirac
  rw [dir_add a hm (diff (hB.clm_apply hu)), dir_sum (w := fun j y => c j (z j y)) a hs,
    dir_apply a (diff hB) (diff hu)]
  have he (j) : dir a (fun y => c j (z j y)) x =
      c j (hess u x a (F j x)) + c j (fderiv ℝ u x (dir a (F j) x)) := by
    rw [dir_const_apply (c j) a (hz j)]
    unfold z
    rw [dir_apply a (diff (smooth_d hu)) (diff (hF j)), map_add, add_comm]
    rfl
  simp_rw [he, Finset.sum_add_distrib]
  abel

theorem Generators.square (hc : Generators c)
    (hF : ∀ i, ContDiffAt ℝ ∞ (F i) x) (hB : ContDiffAt ℝ ∞ B x)
    (hu : ContDiffAt ℝ ∞ u x) (hD : frameDirac F c B u =ᶠ[𝓝 x] 0) :
    lap F u x = lower F c B x (first u x) := by
  have he : (∑ i, c i (dir (F i x) (frameDirac F c B u) x)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dir_congr (F i x) hD]
    simp [dir]
  have hs : (∑ i, c i (dir (F i x) (frameDirac F c B u) x)) =
      -lap F u x + lower F c B x (first u x) := by
    rw [lower_apply, ← hc.hessian F hu, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dir_frameDirac _ c hF hB hu, map_add, map_sum]
  exact neg_add_eq_zero.mp (hs.symm.trans he)

end FiniteGLR.Elliptic
end
