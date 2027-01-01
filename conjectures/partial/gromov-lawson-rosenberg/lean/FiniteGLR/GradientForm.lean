module

public import FiniteGLR.DiracSquare
public import FiniteGLR.JetBound

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Physics Set Topology Filter

namespace FiniteGLR.Elliptic

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Frame n} {T : Source n E} {χ : Vec n → ℝ} {u : Vec n → E} {x : Vec n}

local notation "⟪" a ", " b "⟫" => inner ℝ a b

abbrev Jet (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  First n E × (Vec n →L[ℝ] Vec n →L[ℝ] E)

def jet (χ : Vec n → ℝ) (u : Vec n → E) (x : Vec n) : Jet n E :=
  (first u x, χ x • hess u x)

def drift (F : Frame n) (T : Source n E) (χ : Vec n → ℝ) (a x : Vec n) (z : Jet n E) : E :=
  T x (χ x • z.1.2 a, z.2 a) + χ x • (dir a T x) z.1 -
    ∑ i, (z.2 (F i x) (dir a (F i) x) + z.2 (dir a (F i) x) (F i x))

def fieldForm (F : Frame n) (T : Source n E) (x : Vec n) (z : Jet n E) : ℝ :=
  2 * ∑ i, ‖z.1.2 (F i x)‖ ^ 2 + 2 * ⟪z.1.1, T x z.1⟫

def gradientTerm (F : Frame n) (T : Source n E) (χ : Vec n → ℝ) (a x : Vec n) (z : Jet n E) : ℝ :=
  lap F (fun y => χ y * χ y) x * ‖z.1.2 a‖ ^ 2 +
    (2 * ∑ i, ‖z.2 a (F i x)‖ ^ 2 + 2 * χ x * ⟪z.1.2 a, drift F T χ a x z⟫) +
    8 * ∑ i, dir (F i x) χ x * ⟪z.1.2 a, z.2 a (F i x)⟫

def gradientForm (F : Frame n) (T : Source n E) (χ : Vec n → ℝ) (x : Vec n) (z : Jet n E) : ℝ :=
  ∑ j, (gradientTerm F T χ (eVec j) x z - ‖z.1.2 (eVec j)‖ ^ 2)

def slopeSum (u : Vec n → E) (x : Vec n) : ℝ := ∑ j, ‖dir (eVec j) u x‖ ^ 2

def test (χ : Vec n → ℝ) (u : Vec n → E) (A : ℝ) (x : Vec n) : ℝ :=
  χ x * χ x * slopeSum u x + A * ‖u x‖ ^ 2

theorem drift_jet (a : Vec n) (χ : Vec n → ℝ) (hF : ∀ i, ContDiffAt ℝ ∞ (F i) x)
    (hT : ContDiffAt ℝ ∞ T x) (hu : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y)
    (he : lap F u =ᶠ[𝓝 x] fun y => T y (first u y)) :
    drift F T χ a x (jet χ u x) = χ x • lap F (dir a u) x := by
  have hd := dir_congr a he
  rw [dir_lap a hF hu, dir_apply a (diff hT) (diff (first_smooth hu.self_of_nhds)),
    dir_first a hu.self_of_nhds] at hd
  rw [eq_sub_of_add_eq hd, smul_sub, smul_add, Finset.smul_sum]
  unfold drift
  congr 1
  · rw [← map_smul (T x)]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_add]
    rfl

theorem fieldForm_jet (χ : Vec n → ℝ) (hu : ContDiffAt ℝ ∞ u x)
    (he : lap F u x = T x (first u x)) :
    lap F (fun y => ‖u y‖ ^ 2) x = fieldForm F T x (jet χ u x) := by
  rw [lap_sq F hu, he]
  rfl

theorem slope_smooth (hu : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (slopeSum u) x :=
  ContDiffAt.sum fun j _ => (smooth_dir (eVec j) hu).norm_sq ℝ

theorem test_smooth (A : ℝ) (hχ : ContDiffAt ℝ ∞ χ x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (test χ u A) x :=
  ((hχ.mul hχ).mul (slope_smooth hu)).add (contDiffAt_const.mul (hu.norm_sq ℝ))

theorem gradientTerm_jet (a : Vec n) (hF : ∀ i, ContDiffAt ℝ ∞ (F i) x)
    (hT : ContDiffAt ℝ ∞ T x) (hχ : ContDiffAt ℝ ∞ χ x) (hu : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y)
    (he : lap F u =ᶠ[𝓝 x] fun y => T y (first u y)) :
    lap F (fun y => χ y * χ y * ‖dir a u y‖ ^ 2) x =
      gradientTerm F T χ a x (jet χ u x) := by
  have hv := smooth_dir a hu.self_of_nhds
  have h2 (i) : (jet χ u x).2 a (F i x) = χ x • dir (F i x) (dir a u) x := by
    rw [dir_swap _ _ hu.self_of_nhds, dir_dir _ _ hu.self_of_nhds]
    rfl
  have h1 : (jet χ u x).1.2 a = dir a u x := rfl
  rw [lap_mul F (hχ.mul hχ) (hv.norm_sq ℝ), lap_sq F hv, gradientTerm, drift_jet a χ hF hT hu he]
  simp only [dir_mul _ (diff hχ) (diff hχ), dir_sq _ (diff hv), h1, h2, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  congr 1
  · rw [← Finset.mul_sum]
    ring
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem lap_test (A : ℝ) (hF : ∀ i, ContDiffAt ℝ ∞ (F i) x)
    (hT : ContDiffAt ℝ ∞ T x) (hχ : ContDiffAt ℝ ∞ χ x) (hu : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y)
    (he : lap F u =ᶠ[𝓝 x] fun y => T y (first u y)) :
    lap F (test χ u A) x = gradientForm F T χ x (jet χ u x) + slopeSum u x +
      A * fieldForm F T x (jet χ u x) := by
  have hh := hu.self_of_nhds
  unfold test
  rw [lap_add F ((hχ.mul hχ).mul (slope_smooth hh)) (contDiffAt_const.mul (hh.norm_sq ℝ)),
    lap_const_mul F A (hh.norm_sq ℝ), fieldForm_jet χ hh he.self_of_nhds]
  congr 1
  unfold slopeSum gradientForm
  simp_rw [Finset.mul_sum]
  rw [lap_sum F (w := fun i y => χ y * χ y * ‖dir (eVec i) u y‖ ^ 2)
    (fun i => (hχ.mul hχ).mul ((smooth_dir _ hh).norm_sq ℝ)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [gradientTerm_jet _ hF hT hχ hu he,
      show (jet χ u x).1.2 (eVec i) = dir (eVec i) u x from rfl, sub_add_cancel]

theorem applied_smul {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (r : ℝ) (g : V →L[ℝ] W) (v : V) :
    (r • g) v = r • g v := rfl

theorem drift_smul (F : Frame n) (T : Source n E) (χ : Vec n → ℝ)
    (a x : Vec n) (r : ℝ) (z : Jet n E) :
    drift F T χ a x (r • z) = r • drift F T χ a x z := by
  have he : (r • χ x • z.1.2 a, r • z.2 a) = r • (χ x • z.1.2 a, z.2 a) := rfl
  simp only [drift, Prod.smul_fst, Prod.smul_snd, applied_smul, he, map_smul, smul_sub,
    smul_add, Finset.smul_sum, smul_comm (χ x) r]

theorem fieldForm_smul (F : Frame n) (T : Source n E) (x : Vec n) (r : ℝ) (z : Jet n E) :
    fieldForm F T x (r • z) = r ^ 2 * fieldForm F T x z := by
  simp only [fieldForm, Prod.smul_fst, Prod.smul_snd, applied_smul, map_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right,
    ← Finset.mul_sum]
  ring

theorem gradientTerm_smul (F : Frame n) (T : Source n E) (χ : Vec n → ℝ)
    (a x : Vec n) (r : ℝ) (z : Jet n E) :
    gradientTerm F T χ a x (r • z) = r ^ 2 * gradientTerm F T χ a x z := by
  simp only [gradientTerm, Prod.smul_fst, Prod.smul_snd, applied_smul, drift_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right,
    ← Finset.mul_sum]
  rw [mul_add]
  congr 1
  · ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem gradientForm_smul (F : Frame n) (T : Source n E) (χ : Vec n → ℝ)
    (x : Vec n) (r : ℝ) (z : Jet n E) :
    gradientForm F T χ x (r • z) = r ^ 2 * gradientForm F T χ x z := by
  simp only [gradientForm, Prod.smul_fst, Prod.smul_snd, applied_smul, gradientTerm_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum, mul_sub]

theorem drift_continuous (a : Vec n) (hF : ∀ i, ContDiffAt ℝ ∞ (F i) x)
    (hT : ContDiffAt ℝ ∞ T x) (hχ : ContDiffAt ℝ ∞ χ x) (z : Jet n E) :
    ContinuousAt (fun p : Vec n × Jet n E => drift F T χ a p.1 p.2) (x,z) := by
  have hc (i) := (hF i).continuousAt
  have hd (i) := (smooth_dir a (hF i)).continuousAt
  have ht := hT.continuousAt
  have ht' := (smooth_dir a hT).continuousAt
  have hm := hχ.continuousAt
  unfold Source at T
  unfold drift
  fun_prop

theorem lap_continuous (hF : ∀ i, ContDiffAt ℝ ∞ (F i) x)
    (hχ : ContDiffAt ℝ ∞ χ x) : ContinuousAt (lap F χ) x := by
  have hc (i) := (hF i).continuousAt
  have hd := (smooth_hess hχ).continuousAt
  unfold lap
  fun_prop

theorem fieldForm_continuous (hF : ∀ i, ContDiffAt ℝ ∞ (F i) x)
    (hT : ContDiffAt ℝ ∞ T x) (z : Jet n E) :
    ContinuousAt (fun p : Vec n × Jet n E => fieldForm F T p.1 p.2) (x,z) := by
  have hc (i) := (hF i).continuousAt
  have ht := hT.continuousAt
  unfold Source at T
  unfold fieldForm
  fun_prop

theorem gradientTerm_continuous (a : Vec n) (hF : ∀ i, ContDiffAt ℝ ∞ (F i) x)
    (hT : ContDiffAt ℝ ∞ T x) (hχ : ContDiffAt ℝ ∞ χ x) (z : Jet n E) :
    ContinuousAt (fun p : Vec n × Jet n E => gradientTerm F T χ a p.1 p.2) (x,z) := by
  have hc (i) := (hF i).continuousAt
  have hm := hχ.continuousAt
  have hl := lap_continuous hF (hχ.mul hχ)
  have hd := drift_continuous a hF hT hχ z
  have hχ' := (smooth_d hχ).continuousAt
  unfold gradientTerm dir
  fun_prop

theorem gradientForm_continuous (hF : ∀ i, ContDiffAt ℝ ∞ (F i) x)
    (hT : ContDiffAt ℝ ∞ T x) (hχ : ContDiffAt ℝ ∞ χ x) (z : Jet n E) :
    ContinuousAt (fun p : Vec n × Jet n E => gradientForm F T χ p.1 p.2) (x,z) := by
  have hh (i : Fin n) := gradientTerm_continuous (eVec i) hF hT hχ z
  unfold gradientForm
  fun_prop

end FiniteGLR.Elliptic
end
