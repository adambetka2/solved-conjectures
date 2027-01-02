module

public import ConformalDecomposition.OrderZeroFree
public import Gromov.Rate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open Filter Topology Set Metric Matrix
open Gromov Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.MongeAmpere
open Wave3.Pullbacks

namespace ConformalDecomposition

section JetDerivators

def totalDeriv {k : ℕ} (l : Fin 3) (F : Tower 3 k (R 8) → ℝ)
    (z : Tower 3 (k + 1) (R 8)) : ℝ :=
  fderiv ℝ F (truncateTower (Nat.le_succ k) z) (rate 3 k (R 8) (basisVector l) z)

lemma contDiff_totalDeriv {k : ℕ} (l : Fin 3) {F : Tower 3 k (R 8) → ℝ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (totalDeriv l F) :=
  ((hF.fderiv_right (m := ∞) (by simp)).comp (truncateTower (Nat.le_succ k)).contDiff).clm_apply
    (rate 3 k (R 8) (basisVector l)).contDiff

lemma totalDeriv_apply {k : ℕ} (l : Fin 3) {F : Tower 3 k (R 8) → ℝ}
    (hF : ContDiff ℝ ∞ F) {X : R 3 → R 8} {x : R 3} (hX : ContDiffAt ℝ ∞ X x) :
    d1 l (fun y => F (jet k X y)) x = totalDeriv l F (jet (k + 1) X x) := by
  have h1 : HasFDerivAt (fun y => F (jet k X y))
      ((fderiv ℝ F (jet k X x)).comp (fderiv ℝ (jet k X) x)) x :=
    (hF.differentiable (by simp) (jet k X x)).hasFDerivAt.comp x
      ((jet_smooth hX k).differentiableAt (by simp)).hasFDerivAt
  unfold d1 totalDeriv
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, rate_jet hX k (basisVector l), truncate_jet]

lemma totalDeriv_rescaleMap {k m : ℕ} (l : Fin 3) {F : Tower 3 k (R 8) → ℝ}
    (hF : ContDiff ℝ ∞ F) {r : ℝ} {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X)
    (hscale : ∀ y : R 3, F (jet k (rescaleMap 2 6 r X) y) = r ^ m * F (jet k X (r • y)))
    (x : R 3) :
    totalDeriv l F (jet (k + 1) (rescaleMap 2 6 r X) x) =
      r ^ (m + 1) * totalDeriv l F (jet (k + 1) X (r • x)) := by
  have hXr : ContDiff ℝ ∞ (rescaleMap 2 6 r X) := contDiff_rescaleMap hX
  rw [← totalDeriv_apply l hF hXr.contDiffAt, ← totalDeriv_apply l hF hX.contDiffAt]
  have hfn : (fun y : R 3 => F (jet k (rescaleMap 2 6 r X) y)) =
      fun y => r ^ m * (fun z => F (jet k X z)) ((r • ContinuousLinearMap.id ℝ (R 3)) y) :=
    funext fun y => hscale y
  rw [hfn]
  let g : R 3 → ℝ := fun z => F (jet k X z)
  let L : R 3 →L[ℝ] R 3 := r • ContinuousLinearMap.id ℝ (R 3)
  have hg_diff : DifferentiableAt ℝ g (r • x) :=
    (hF.differentiable (by simp) (jet k X (r • x))).comp (r • x)
      ((jet_smooth hX.contDiffAt k).differentiableAt (by simp))
  have hcomp : HasFDerivAt (fun y => r ^ m * g (L y))
      (r ^ m • ((fderiv ℝ g (r • x)).comp L)) x := by
    have h1 := hg_diff.hasFDerivAt.comp x L.hasFDerivAt
    exact h1.const_smul (r ^ m)
  unfold d1
  rw [hcomp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, L,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, pow_succ]
  ring

def totalDerivOp {k : ℕ} (l : Fin 3)
    (F : Tower 3 k (R 8) → (Tower 3 k (Mat 3) →L[ℝ] ℝ))
    (z : Tower 3 (k + 1) (R 8)) : Tower 3 (k + 1) (Mat 3) →L[ℝ] ℝ :=
  (fderiv ℝ F (truncateTower (Nat.le_succ k) z) (rate 3 k (R 8) (basisVector l) z)).comp
    (truncateTower (Nat.le_succ k)) +
  (F (truncateTower (Nat.le_succ k) z)).comp (rate 3 k (Mat 3) (basisVector l))

lemma contDiff_totalDerivOp {k : ℕ} (l : Fin 3)
    {F : Tower 3 k (R 8) → (Tower 3 k (Mat 3) →L[ℝ] ℝ)} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (totalDerivOp l F) := by
  have h1 : ContDiff ℝ ∞ (fun z : Tower 3 (k + 1) (R 8) =>
      fderiv ℝ F (truncateTower (Nat.le_succ k) z) (rate 3 k (R 8) (basisVector l) z)) :=
    ((hF.fderiv_right (m := ∞) (by simp)).comp (truncateTower (Nat.le_succ k)).contDiff).clm_apply
      (rate 3 k (R 8) (basisVector l)).contDiff
  have h2 : ContDiff ℝ ∞ (fun z : Tower 3 (k + 1) (R 8) => F (truncateTower (Nat.le_succ k) z)) :=
    hF.comp (truncateTower (n := 3) (F := R 8) (Nat.le_succ k)).contDiff
  exact (h1.clm_comp contDiff_const).add (h2.clm_comp contDiff_const)

lemma totalDerivOp_apply {k : ℕ} (l : Fin 3)
    {F : Tower 3 k (R 8) → (Tower 3 k (Mat 3) →L[ℝ] ℝ)} (hF : ContDiff ℝ ∞ F)
    {X : R 3 → R 8} {h : R 3 → Mat 3} {x : R 3}
    (hX : ContDiffAt ℝ ∞ X x) (hh : ContDiffAt ℝ ∞ h x) :
    d1 l (fun y => F (jet k X y) (jet k h y)) x =
      totalDerivOp l F (jet (k + 1) X x) (jet (k + 1) h x) := by
  have hu : HasFDerivAt (fun y => F (jet k X y))
      ((fderiv ℝ F (jet k X x)).comp (fderiv ℝ (jet k X) x)) x :=
    (hF.differentiable (by simp) (jet k X x)).hasFDerivAt.comp x
      ((jet_smooth hX k).differentiableAt (by simp)).hasFDerivAt
  have hv : HasFDerivAt (jet k h) (fderiv ℝ (jet k h) x) x :=
    ((jet_smooth hh k).differentiableAt (by simp)).hasFDerivAt
  have happ := hu.clm_apply hv
  unfold d1 totalDerivOp
  rw [happ.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, rate_jet hX k (basisVector l), rate_jet hh k (basisVector l),
    truncate_jet]
  ring

end JetDerivators

section ThreeDimJetObjects

abbrev c32 : Assignment 2 6 := conformalAssignment 3 2

def pair6 : Fin 6 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (0, 2)
  | ⟨3, _⟩ => (1, 1)
  | ⟨4, _⟩ => (1, 2)
  | ⟨5, _⟩ => (2, 2)

def symTo6 (H : Mat 3) : Fin 6 → ℝ :=
  fun s => H (pair6 s).1 (pair6 s).2

def jet0_1 (z : Tower 3 1 (R 8)) (idx : Fin 8) : ℝ :=
  z ⟨0, by omega⟩ 0 idx

def jet1_1 (z : Tower 3 1 (R 8)) (i : Fin 3) (idx : Fin 8) : ℝ :=
  z ⟨1, by omega⟩ ![basisVector i] idx

lemma contDiff_jet0_1 (idx : Fin 8) : ContDiff ℝ ∞ (fun z : Tower 3 1 (R 8) => jet0_1 z idx) :=
  (contDiff_apply ℝ (fun _ : Fin 8 => ℝ) idx).comp
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => R 3) (R 8) 0).contDiff.comp
      (contDiff_apply ℝ (fun j : Fin 2 => ContinuousMultilinearMap ℝ (fun _ : Fin j.val => R 3) (R 8)) ⟨0, by omega⟩))

lemma contDiff_jet1_1 (i : Fin 3) (idx : Fin 8) :
    ContDiff ℝ ∞ (fun z : Tower 3 1 (R 8) => jet1_1 z i idx) :=
  (contDiff_apply ℝ (fun _ : Fin 8 => ℝ) idx).comp
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => R 3) (R 8) ![basisVector i]).contDiff.comp
      (contDiff_apply ℝ (fun j : Fin 2 => ContinuousMultilinearMap ℝ (fun _ : Fin j.val => R 3) (R 8)) ⟨1, by omega⟩))

lemma jet0_1_apply (X : R 3 → R 8) (x : R 3) (idx : Fin 8) :
    jet0_1 (jet 1 X x) idx = X x idx := by
  simp [jet0_1, jet, iteratedFDeriv_zero_apply]

lemma jet1_1_apply (X : R 3 → R 8) (x : R 3) (i : Fin 3) (idx : Fin 8) :
    jet1_1 (jet 1 X x) i idx = d1 i X x idx := by
  simp [jet1_1, jet, d1, iteratedFDeriv_one_apply]

def potIdx3 (ν : Fin 2) (k : Fin 3) : Fin 8 :=
  Fin.natAdd 2 (⟨ν.val * 3 + k.val, by have := ν.isLt; have := k.isLt; omega⟩ : Fin 6)

def wtIdx3 (ν : Fin 2) : Fin 8 :=
  Fin.castAdd 6 ν

def g3D (ν : Fin 2) (z : Tower 3 1 (R 8)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    (jet0_1 z (wtIdx3 ν)) ^ 2 *
      ∑ k : Fin 3, jet1_1 z i (potIdx3 ν k) * jet1_1 z j (potIdx3 ν k)

lemma contDiff_g3D_entry (ν : Fin 2) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun z : Tower 3 1 (R 8) => g3D ν z i j) :=
  ((contDiff_jet0_1 (wtIdx3 ν)).pow 2).mul
    (ContDiff.sum fun k _ => (contDiff_jet1_1 i (potIdx3 ν k)).mul (contDiff_jet1_1 j (potIdx3 ν k)))

lemma g3D_symm (ν : Fin 2) (z : Tower 3 1 (R 8)) (i j : Fin 3) :
    g3D ν z i j = g3D ν z j i := by
  simp only [g3D, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma g3D_rescaleMap (ν : Fin 2) {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X)
    (y : R 3) (i j : Fin 3) :
    g3D ν (jet 1 (rescaleMap 2 6 r X) y) i j = r ^ 0 * g3D ν (jet 1 X (r • y)) i j := by
  rw [pow_zero, one_mul]
  simp only [g3D, Matrix.of_apply, jet0_1_apply, jet1_1_apply, wtIdx3, potIdx3, rescaleMap_weight]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hz (l : Fin 3) := zDeriv_rescaleMap (x := y) (a := 2) (d := 6) hr hX.contDiffAt
    ⟨ν.val * 3 + k.val, by have := ν.isLt; have := k.isLt; omega⟩ l
  simpa [zDeriv] using congrArg₂ (· * ·) (hz i) (hz j)

lemma sqPhi_c32_eq_g3D (X : R 3 → R 8) (x : R 3) (i j : Fin 3) :
    sqPhi c32 X x i j = g3D 0 (jet 1 X x) i j + g3D 1 (jet 1 X x) i j := by
  unfold sqPhi g3D wVal zDeriv c32 conformalAssignment wtIdx3 potIdx3
  simp only [Matrix.of_apply, jet0_1_apply, jet1_1_apply, Fin.sum_univ_six, Fin.sum_univ_three]
  change X x 0 * X x 0 * (d1 i X x 2 * d1 j X x 2) + X x 0 * X x 0 * (d1 i X x 3 * d1 j X x 3) +
    X x 0 * X x 0 * (d1 i X x 4 * d1 j X x 4) + X x 1 * X x 1 * (d1 i X x 5 * d1 j X x 5) +
    X x 1 * X x 1 * (d1 i X x 6 * d1 j X x 6) + X x 1 * X x 1 * (d1 i X x 7 * d1 j X x 7) =
    X x 0 ^ 2 * (d1 i X x 2 * d1 j X x 2 + d1 i X x 3 * d1 j X x 3 + d1 i X x 4 * d1 j X x 4) +
    X x 1 ^ 2 * (d1 i X x 5 * d1 j X x 5 + d1 i X x 6 * d1 j X x 6 + d1 i X x 7 * d1 j X x 7)
  ring

lemma contDiff_det_matrix {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix ι ι ℝ} (hM : ∀ i j, ContDiff ℝ ∞ (fun z => M z i j)) :
    ContDiff ℝ ∞ (fun z => (M z).det) := by
  have heq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M z (σ i) i := by
    funext z; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hM (σ i) i)

def dg3D (ν : Fin 2) (m i j : Fin 3) (z : Tower 3 2 (R 8)) : ℝ :=
  totalDeriv m (fun w => g3D ν w i j) z

lemma contDiff_dg3D (ν : Fin 2) (m i j : Fin 3) : ContDiff ℝ ∞ (dg3D ν m i j) :=
  contDiff_totalDeriv m (contDiff_g3D_entry ν i j)

lemma dg3D_rescaleMap (ν : Fin 2) (m i j : Fin 3) {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8}
    (hX : ContDiff ℝ ∞ X) (y : R 3) :
    dg3D ν m i j (jet 2 (rescaleMap 2 6 r X) y) = r ^ 1 * dg3D ν m i j (jet 2 X (r • y)) :=
  totalDeriv_rescaleMap m (contDiff_g3D_entry ν i j) hX (fun u => g3D_rescaleMap ν hr hX u i j) y

def gam2_3D (ν : Fin 2) (i j m : Fin 3) (z : Tower 3 2 (R 8)) : ℝ :=
  dg3D ν i j m z + dg3D ν j i m z - dg3D ν m i j z

lemma contDiff_gam2_3D (ν : Fin 2) (i j m : Fin 3) : ContDiff ℝ ∞ (gam2_3D ν i j m) :=
  ((contDiff_dg3D ν i j m).add (contDiff_dg3D ν j i m)).sub (contDiff_dg3D ν m i j)

lemma gam2_3D_rescaleMap (ν : Fin 2) (i j m : Fin 3) {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8}
    (hX : ContDiff ℝ ∞ X) (y : R 3) :
    gam2_3D ν i j m (jet 2 (rescaleMap 2 6 r X) y) = r ^ 1 * gam2_3D ν i j m (jet 2 X (r • y)) := by
  unfold gam2_3D
  rw [dg3D_rescaleMap ν i j m hr hX y, dg3D_rescaleMap ν j i m hr hX y, dg3D_rescaleMap ν m i j hr hX y]
  ring

def g3D_at2 (ν : Fin 2) (z : Tower 3 2 (R 8)) : Matrix (Fin 3) (Fin 3) ℝ :=
  g3D ν (truncateTower (by omega : 1 ≤ 2) z)

lemma contDiff_g3D_at2 (ν : Fin 2) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun z : Tower 3 2 (R 8) => g3D_at2 ν z i j) :=
  (contDiff_g3D_entry ν i j).comp (truncateTower (n := 3) (F := R 8) (by omega : 1 ≤ 2)).contDiff

def detG1_at2 (z : Tower 3 2 (R 8)) : ℝ := (g3D_at2 1 z).det

lemma contDiff_detG1_at2 : ContDiff ℝ ∞ detG1_at2 :=
  contDiff_det_matrix (contDiff_g3D_at2 1)

lemma detG1_at2_rescaleMap {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X) (y : R 3) :
    detG1_at2 (jet 2 (rescaleMap 2 6 r X) y) = r ^ 0 * detG1_at2 (jet 2 X (r • y)) := by
  rw [pow_zero, one_mul]
  unfold detG1_at2 g3D_at2
  rw [truncate_jet, truncate_jet]
  congr 1
  ext i j
  simpa using g3D_rescaleMap 1 hr hX y i j

def adjG1_at2 (z : Tower 3 2 (R 8)) : Matrix (Fin 3) (Fin 3) ℝ := (g3D_at2 1 z).adjugate

lemma contDiff_adjG1_at2 (i j : Fin 3) :
    ContDiff ℝ ∞ (fun z : Tower 3 2 (R 8) => adjG1_at2 z i j) :=
  contDiff_adjugate_entry (contDiff_g3D_at2 1) i j

lemma adjG1_at2_rescaleMap {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X) (y : R 3) :
    adjG1_at2 (jet 2 (rescaleMap 2 6 r X) y) = adjG1_at2 (jet 2 X (r • y)) := by
  unfold adjG1_at2 g3D_at2
  rw [truncate_jet, truncate_jet]
  congr 1
  ext i j
  simpa using g3D_rescaleMap 1 hr hX y i j

def L0_3D (z : Tower 3 2 (R 8)) : Matrix (Fin 6) (Fin 5) ℝ :=
  Matrix.of fun s col =>
    let i := (pair6 s).1
    let j := (pair6 s).2
    match col with
    | ⟨0, _⟩ => g3D_at2 0 z i j
    | ⟨1, _⟩ => g3D_at2 1 z i j
    | ⟨2, _⟩ =>
      (∑ l : Fin 3, ∑ k : Fin 3, gam2_3D 1 i j l z * adjG1_at2 z l k * g3D_at2 0 z k 0) -
        detG1_at2 z * gam2_3D 0 i j 0 z
    | ⟨3, _⟩ =>
      (∑ l : Fin 3, ∑ k : Fin 3, gam2_3D 1 i j l z * adjG1_at2 z l k * g3D_at2 0 z k 1) -
        detG1_at2 z * gam2_3D 0 i j 1 z
    | ⟨4, _⟩ =>
      (∑ l : Fin 3, ∑ k : Fin 3, gam2_3D 1 i j l z * adjG1_at2 z l k * g3D_at2 0 z k 2) -
        detG1_at2 z * gam2_3D 0 i j 2 z

lemma contDiff_L0_3D (s : Fin 6) (col : Fin 5) :
    ContDiff ℝ ∞ (fun z : Tower 3 2 (R 8) => L0_3D z s col) := by
  fin_cases col
  · exact contDiff_g3D_at2 0 (pair6 s).1 (pair6 s).2
  · exact contDiff_g3D_at2 1 (pair6 s).1 (pair6 s).2
  · exact (ContDiff.sum fun l _ => ContDiff.sum fun k _ =>
      ((contDiff_gam2_3D 1 _ _ l).mul (contDiff_adjG1_at2 l k)).mul (contDiff_g3D_at2 0 k 0)).sub
      (contDiff_detG1_at2.mul (contDiff_gam2_3D 0 _ _ 0))
  · exact (ContDiff.sum fun l _ => ContDiff.sum fun k _ =>
      ((contDiff_gam2_3D 1 _ _ l).mul (contDiff_adjG1_at2 l k)).mul (contDiff_g3D_at2 0 k 1)).sub
      (contDiff_detG1_at2.mul (contDiff_gam2_3D 0 _ _ 1))
  · exact (ContDiff.sum fun l _ => ContDiff.sum fun k _ =>
      ((contDiff_gam2_3D 1 _ _ l).mul (contDiff_adjG1_at2 l k)).mul (contDiff_g3D_at2 0 k 2)).sub
      (contDiff_detG1_at2.mul (contDiff_gam2_3D 0 _ _ 2))

def colScale5 (r : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => r
  | ⟨3, _⟩ => r
  | ⟨4, _⟩ => r

lemma L0_3D_rescaleMap {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X) (y : R 3) :
    L0_3D (jet 2 (rescaleMap 2 6 r X) y) = L0_3D (jet 2 X (r • y)) * Matrix.diagonal (colScale5 r) := by
  ext s col
  rw [Matrix.mul_diagonal]
  have hg (ν : Fin 2) (a b : Fin 3) :
      g3D_at2 ν (jet 2 (rescaleMap 2 6 r X) y) a b = g3D_at2 ν (jet 2 X (r • y)) a b := by
    unfold g3D_at2; rw [truncate_jet, truncate_jet]
    simpa using g3D_rescaleMap ν hr hX y a b
  have hdet : detG1_at2 (jet 2 (rescaleMap 2 6 r X) y) = detG1_at2 (jet 2 X (r • y)) := by
    simpa using detG1_at2_rescaleMap hr hX y
  have hadj : adjG1_at2 (jet 2 (rescaleMap 2 6 r X) y) = adjG1_at2 (jet 2 X (r • y)) :=
    adjG1_at2_rescaleMap hr hX y
  fin_cases col
  · simp [L0_3D, colScale5, hg]
  · simp [L0_3D, colScale5, hg]
  · simp only [L0_3D, Matrix.of_apply, colScale5, gam2_3D_rescaleMap _ _ _ _ hr hX y, pow_one,
      hg, hdet, hadj]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  · simp only [L0_3D, Matrix.of_apply, colScale5, gam2_3D_rescaleMap _ _ _ _ hr hX y, pow_one,
      hg, hdet, hadj]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  · simp only [L0_3D, Matrix.of_apply, colScale5, gam2_3D_rescaleMap _ _ _ _ hr hX y, pow_one,
      hg, hdet, hadj]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    · ring

def e3D (s : Fin 6) (z : Tower 3 2 (R 8)) : ℝ :=
  (-1 : ℝ) ^ s.val * ((L0_3D z).submatrix s.succAbove id).det

lemma contDiff_e3D (s : Fin 6) : ContDiff ℝ ∞ (e3D s) :=
  contDiff_const.mul (contDiff_det_matrix fun r c => contDiff_L0_3D (s.succAbove r) c)

lemma e3D_rescaleMap (s : Fin 6) {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X)
    (y : R 3) :
    e3D s (jet 2 (rescaleMap 2 6 r X) y) = r ^ 3 * e3D s (jet 2 X (r • y)) := by
  unfold e3D
  rw [L0_3D_rescaleMap hr hX y]
  have hsub : (L0_3D (jet 2 X (r • y)) * Matrix.diagonal (colScale5 r)).submatrix s.succAbove id =
      (L0_3D (jet 2 X (r • y))).submatrix s.succAbove id * Matrix.diagonal (colScale5 r) := by
    ext i j; simp [Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : ∏ i : Fin 5, colScale5 r i = r ^ 3 := by
    simp [Fin.prod_univ_five, colScale5]; ring
  rw [hprod]
  ring

lemma e3D_orth (z : Tower 3 2 (R 8)) (col : Fin 5) :
    ∑ s : Fin 6, e3D s z * L0_3D z s col = 0 := by
  let A : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun s j =>
      match j with
      | ⟨0, _⟩ => L0_3D z s col
      | ⟨k + 1, hk⟩ => L0_3D z s ⟨k, by omega⟩
  have hdet0 : A.det = 0 := by
    apply Matrix.det_zero_of_column_eq (i := (0 : Fin 6)) (j := col.succ) (Fin.succ_ne_zero col).symm
    intro s
    simp [A, Fin.succ]
  rw [Matrix.det_succ_column_zero] at hdet0
  have hsum : ∑ s : Fin 6, (-1 : ℝ) ^ s.val * A s 0 * (A.submatrix s.succAbove Fin.succ).det =
      ∑ s : Fin 6, e3D s z * L0_3D z s col := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsub : A.submatrix s.succAbove Fin.succ = (L0_3D z).submatrix s.succAbove id := by
      ext i j; simp [A, Fin.succ]
    rw [hsub]
    change (-1 : ℝ) ^ s.val * L0_3D z s col * ((L0_3D z).submatrix s.succAbove id).det =
      (-1 : ℝ) ^ s.val * ((L0_3D z).submatrix s.succAbove id).det * L0_3D z s col
    ring
  rw [← hsum]
  exact hdet0

def E3D (z : Tower 3 2 (R 8)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 2 * e3D 0 z
    | ⟨0, _⟩, ⟨1, _⟩ => e3D 1 z
    | ⟨0, _⟩, ⟨2, _⟩ => e3D 2 z
    | ⟨1, _⟩, ⟨0, _⟩ => e3D 1 z
    | ⟨1, _⟩, ⟨1, _⟩ => 2 * e3D 3 z
    | ⟨1, _⟩, ⟨2, _⟩ => e3D 4 z
    | ⟨2, _⟩, ⟨0, _⟩ => e3D 2 z
    | ⟨2, _⟩, ⟨1, _⟩ => e3D 4 z
    | ⟨2, _⟩, ⟨2, _⟩ => 2 * e3D 5 z

lemma contDiff_E3D_entry (i j : Fin 3) : ContDiff ℝ ∞ (fun z : Tower 3 2 (R 8) => E3D z i j) := by
  fin_cases i <;> fin_cases j <;> simp [E3D]
  · exact contDiff_const.mul (contDiff_e3D 0)
  · exact contDiff_e3D 1
  · exact contDiff_e3D 2
  · exact contDiff_e3D 1
  · exact contDiff_const.mul (contDiff_e3D 3)
  · exact contDiff_e3D 4
  · exact contDiff_e3D 2
  · exact contDiff_e3D 4
  · exact contDiff_const.mul (contDiff_e3D 5)

lemma E3D_symm (z : Tower 3 2 (R 8)) (i j : Fin 3) : E3D z i j = E3D z j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma E3D_rescaleMap {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X) (y : R 3)
    (i j : Fin 3) :
    E3D (jet 2 (rescaleMap 2 6 r X) y) i j = r ^ 3 * E3D (jet 2 X (r • y)) i j := by
  fin_cases i <;> fin_cases j <;> simp [E3D, e3D_rescaleMap _ hr hX y] <;> ring

lemma E3D_inner_eq (z : Tower 3 2 (R 8)) {H : Mat 3} (hH : IsSymMat H) :
    ∑ i : Fin 3, ∑ j : Fin 3, E3D z i j * H i j = 2 * ∑ s : Fin 6, e3D s z * symTo6 H s := by
  have h10 := hH 1 0
  have h20 := hH 2 0
  have h21 := hH 2 1
  simp only [Fin.sum_univ_three, Fin.sum_univ_six, E3D, Matrix.of_apply, symTo6, pair6]
  rw [h10, h20, h21]
  ring

def detE3D (z : Tower 3 2 (R 8)) : ℝ := (E3D z).det

lemma contDiff_detE3D : ContDiff ℝ ∞ detE3D := contDiff_det_matrix contDiff_E3D_entry

lemma detE3D_rescaleMap {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X) (y : R 3) :
    detE3D (jet 2 (rescaleMap 2 6 r X) y) = r ^ 9 * detE3D (jet 2 X (r • y)) := by
  unfold detE3D
  have hmat : E3D (jet 2 (rescaleMap 2 6 r X) y) = r ^ 3 • E3D (jet 2 X (r • y)) := by
    ext i j; exact E3D_rescaleMap hr hX y i j
  rw [hmat, Matrix.det_smul, Fintype.card_fin, ← pow_mul]

def adjE3D (z : Tower 3 2 (R 8)) : Matrix (Fin 3) (Fin 3) ℝ := (E3D z).adjugate

lemma contDiff_adjE3D (i j : Fin 3) : ContDiff ℝ ∞ (fun z : Tower 3 2 (R 8) => adjE3D z i j) :=
  contDiff_adjugate_entry contDiff_E3D_entry i j

lemma adjE3D_rescaleMap {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X) (y : R 3)
    (i j : Fin 3) :
    adjE3D (jet 2 (rescaleMap 2 6 r X) y) i j = r ^ 6 * adjE3D (jet 2 X (r • y)) i j := by
  unfold adjE3D
  have hmat : E3D (jet 2 (rescaleMap 2 6 r X) y) = r ^ 3 • E3D (jet 2 X (r • y)) := by
    ext a b; exact E3D_rescaleMap hr hX y a b
  rw [hmat, Matrix.adjugate_smul]
  simp only [Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, ← pow_mul]
def dE3D (l i j : Fin 3) (z : Tower 3 3 (R 8)) : ℝ :=
  totalDeriv l (fun w => E3D w i j) z

lemma contDiff_dE3D (l i j : Fin 3) : ContDiff ℝ ∞ (dE3D l i j) :=
  contDiff_totalDeriv l (contDiff_E3D_entry i j)

lemma dE3D_rescaleMap (l i j : Fin 3) {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X)
    (y : R 3) :
    dE3D l i j (jet 3 (rescaleMap 2 6 r X) y) = r ^ 4 * dE3D l i j (jet 3 X (r • y)) :=
  totalDeriv_rescaleMap l (contDiff_E3D_entry i j) hX (fun u => E3D_rescaleMap hr hX u i j) y

def N_om3D (k : Fin 3) (z : Tower 3 3 (R 8)) : ℝ :=
  let z2 := truncateTower (by omega : 2 ≤ 3) z
  (- ∑ j : Fin 3, adjE3D z2 j k *
      (detG1_at2 z2 * (∑ i : Fin 3, dE3D i i j z) +
       (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
         E3D z2 i l * gam2_3D 1 i l m z2 * adjG1_at2 z2 m j))

lemma contDiff_N_om3D (k : Fin 3) : ContDiff ℝ ∞ (N_om3D k) := by
  have ht := (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 3)).contDiff (n := ∞)
  refine (ContDiff.sum fun j _ => ((contDiff_adjE3D j k).comp ht).mul ?_).neg
  refine ((contDiff_detG1_at2.comp ht).mul (ContDiff.sum fun i _ => contDiff_dE3D i i j)).add ?_
  exact contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun l _ => ContDiff.sum fun m _ =>
    (((contDiff_E3D_entry i l).comp ht).mul ((contDiff_gam2_3D 1 i l m).comp ht)).mul
      ((contDiff_adjG1_at2 m j).comp ht))

lemma N_om3D_rescaleMap (k : Fin 3) {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X)
    (y : R 3) :
    N_om3D k (jet 3 (rescaleMap 2 6 r X) y) = r ^ 10 * N_om3D k (jet 3 X (r • y)) := by
  unfold N_om3D
  simp only [truncate_jet, adjE3D_rescaleMap hr hX y, detG1_at2_rescaleMap hr hX y, pow_zero,
    one_mul, dE3D_rescaleMap _ _ _ hr hX y, E3D_rescaleMap hr hX y,
    gam2_3D_rescaleMap _ _ _ _ hr hX y, pow_one, adjG1_at2_rescaleMap hr hX y]
  rw [mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  have hsum2 : ∑ i : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
      r ^ 3 * E3D (jet 2 X (r • y)) i l * (r * gam2_3D 1 i l m (jet 2 X (r • y))) *
        adjG1_at2 (jet 2 X (r • y)) m j =
      r ^ 4 * ∑ i : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
        E3D (jet 2 X (r • y)) i l * gam2_3D 1 i l m (jet 2 X (r • y)) *
          adjG1_at2 (jet 2 X (r • y)) m j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsum2]
  ring

def Q_om3D (z : Tower 3 3 (R 8)) : ℝ :=
  let z2 := truncateTower (by omega : 2 ≤ 3) z
  detG1_at2 z2 * detE3D z2

lemma contDiff_Q_om3D : ContDiff ℝ ∞ Q_om3D :=
  (contDiff_detG1_at2.comp (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 3)).contDiff).mul
    (contDiff_detE3D.comp (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 3)).contDiff)

lemma Q_om3D_rescaleMap {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X) (y : R 3) :
    Q_om3D (jet 3 (rescaleMap 2 6 r X) y) = r ^ 9 * Q_om3D (jet 3 X (r • y)) := by
  unfold Q_om3D
  simp only [truncate_jet, detG1_at2_rescaleMap hr hX y, detE3D_rescaleMap hr hX y, pow_zero, one_mul]
  ring

def N_c3D (z : Tower 3 4 (R 8)) : ℝ :=
  let z3 := truncateTower (by omega : 3 ≤ 4) z
  (totalDeriv 0 (N_om3D 1) z * Q_om3D z3 - N_om3D 1 z3 * totalDeriv 0 Q_om3D z) -
  (totalDeriv 1 (N_om3D 0) z * Q_om3D z3 - N_om3D 0 z3 * totalDeriv 1 Q_om3D z)

lemma contDiff_N_c3D : ContDiff ℝ ∞ N_c3D := by
  have ht := (truncateTower (n := 3) (F := R 8) (by omega : 3 ≤ 4)).contDiff (n := ∞)
  exact (((contDiff_totalDeriv 0 (contDiff_N_om3D 1)).mul (contDiff_Q_om3D.comp ht)).sub
    (((contDiff_N_om3D 1).comp ht).mul (contDiff_totalDeriv 0 contDiff_Q_om3D))).sub
    (((contDiff_totalDeriv 1 (contDiff_N_om3D 0)).mul (contDiff_Q_om3D.comp ht)).sub
    (((contDiff_N_om3D 0).comp ht).mul (contDiff_totalDeriv 1 contDiff_Q_om3D)))

lemma N_c3D_rescaleMap {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X) (y : R 3) :
    N_c3D (jet 4 (rescaleMap 2 6 r X) y) = r ^ 20 * N_c3D (jet 4 X (r • y)) := by
  unfold N_c3D
  simp only [truncate_jet,
    totalDeriv_rescaleMap 0 (contDiff_N_om3D 1) hX (fun u => N_om3D_rescaleMap 1 hr hX u) y,
    totalDeriv_rescaleMap 1 (contDiff_N_om3D 0) hX (fun u => N_om3D_rescaleMap 0 hr hX u) y,
    totalDeriv_rescaleMap 0 contDiff_Q_om3D hX (fun u => Q_om3D_rescaleMap hr hX u) y,
    totalDeriv_rescaleMap 1 contDiff_Q_om3D hX (fun u => Q_om3D_rescaleMap hr hX u) y,
    N_om3D_rescaleMap 0 hr hX y, N_om3D_rescaleMap 1 hr hX y, Q_om3D_rescaleMap hr hX y]
  ring

def D_3D4 (z : Tower 3 4 (R 8)) : ℝ :=
  let z2 := truncateTower (by omega : 2 ≤ 4) z
  detG1_at2 z2 * e3D 0 z2 * detE3D z2 * N_c3D z

lemma contDiff_D_3D4 : ContDiff ℝ ∞ D_3D4 := by
  have ht := (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 4)).contDiff (n := ∞)
  exact (((contDiff_detG1_at2.comp ht).mul ((contDiff_e3D 0).comp ht)).mul
    (contDiff_detE3D.comp ht)).mul contDiff_N_c3D

def D_3D (z : Tower 3 6 (R 8)) : ℝ :=
  D_3D4 (truncateTower (by omega : 4 ≤ 6) z)

lemma contDiff_D_3D : ContDiff ℝ ∞ D_3D :=
  contDiff_D_3D4.comp (truncateTower (n := 3) (F := R 8) (by omega : 4 ≤ 6)).contDiff

lemma D_3D_rescaleMap {r : ℝ} (hr : r ≠ 0) {X : R 3 → R 8} (hX : ContDiff ℝ ∞ X) (y : R 3) :
    D_3D (jet 6 (rescaleMap 2 6 r X) y) = r ^ 32 * D_3D (jet 6 X (r • y)) := by
  unfold D_3D D_3D4
  simp only [truncate_jet, detG1_at2_rescaleMap hr hX y, pow_zero, one_mul,
    e3D_rescaleMap 0 hr hX y, detE3D_rescaleMap hr hX y, N_c3D_rescaleMap hr hX y]
  ring

end ThreeDimJetObjects

section ThreeDimRightInverse

def evalH0 (k : ℕ) (i j : Fin 3) : Tower 3 k (Mat 3) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.proj i)).comp
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => R 3) (Mat 3) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin (k+1) => ContinuousMultilinearMap ℝ (fun _ : Fin j.val => R 3) (Mat 3)) ⟨0, Nat.zero_lt_succ k⟩))

lemma evalH0_apply (k : ℕ) (i j : Fin 3) (h : R 3 → Mat 3) (x : R 3) :
    evalH0 k i j (jet k h x) = h x i j := by
  change iteratedFDeriv ℝ 0 h x 0 i j = _
  rw [iteratedFDeriv_zero_apply]

private local instance {k : ℕ} : IsBoundedSMul ℝ (Tower 3 k (Mat 3) →L[ℝ] ℝ) where
  dist_smul_pair' r f g := by
    rw [dist_eq_norm (r • f) (r • g), (smul_sub r f g).symm, dist_eq_norm r 0, sub_zero, dist_eq_norm f g]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖r * (f - g) v‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg r)
  dist_pair_smul' r t f := by
    rw [dist_eq_norm (r • f) (t • f), (sub_smul r t f).symm, dist_eq_norm f 0, sub_zero f, dist_eq_norm r t]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖(r - t) * f v‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg _)

def numPhiOp (z : Tower 3 4 (R 8)) : Tower 3 4 (Mat 3) →L[ℝ] ℝ :=
  let z2 := truncateTower (by omega : 2 ≤ 4) z
  let z3 := truncateTower (by omega : 3 ≤ 4) z
  (Q_om3D z3 ^ 2) • ∑ s : Fin 6, e3D s z2 • evalH0 4 (pair6 s).1 (pair6 s).2

lemma contDiff_numPhiOp : ContDiff ℝ ∞ numPhiOp := by
  have ht2 := (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 4)).contDiff (n := ∞)
  have ht3 := (truncateTower (n := 3) (F := R 8) (by omega : 3 ≤ 4)).contDiff (n := ∞)
  exact ((contDiff_Q_om3D.comp ht3).pow 2).smul
    (ContDiff.sum fun s _ => ((contDiff_e3D s).comp ht2).smul contDiff_const)

def numDphiOp (l : Fin 3) (z : Tower 3 5 (R 8)) : Tower 3 5 (Mat 3) →L[ℝ] ℝ :=
  let z4 := truncateTower (by omega : 4 ≤ 5) z
  N_c3D z4 • totalDerivOp l numPhiOp z -
    totalDeriv l N_c3D z • ((numPhiOp z4).comp (truncateTower (by omega : 4 ≤ 5)))

lemma contDiff_numDphiOp (l : Fin 3) : ContDiff ℝ ∞ (numDphiOp l) := by
  have ht4 := (truncateTower (n := 3) (F := R 8) (by omega : 4 ≤ 5)).contDiff (n := ∞)
  exact ((contDiff_N_c3D.comp ht4).smul (contDiff_totalDerivOp l contDiff_numPhiOp)).sub
    ((contDiff_totalDeriv l contDiff_N_c3D).smul ((contDiff_numPhiOp.comp ht4).clm_comp contDiff_const))

def numUOp (k : Fin 3) (z : Tower 3 5 (R 8)) : Tower 3 5 (Mat 3) →L[ℝ] ℝ :=
  let z3 := truncateTower (by omega : 3 ≤ 5) z
  let z4 := truncateTower (by omega : 4 ≤ 5) z
  match k with
  | ⟨0, _⟩ =>
    Q_om3D z3 • numDphiOp 1 z +
      (N_om3D 1 z3 * N_c3D z4) • ((numPhiOp z4).comp (truncateTower (by omega : 4 ≤ 5)))
  | ⟨1, _⟩ =>
    -(Q_om3D z3 • numDphiOp 0 z +
      (N_om3D 0 z3 * N_c3D z4) • ((numPhiOp z4).comp (truncateTower (by omega : 4 ≤ 5))))
  | ⟨2, _⟩ => 0

lemma contDiff_numUOp (k : Fin 3) : ContDiff ℝ ∞ (numUOp k) := by
  have ht3 := (truncateTower (n := 3) (F := R 8) (by omega : 3 ≤ 5)).contDiff (n := ∞)
  have ht4 := (truncateTower (n := 3) (F := R 8) (by omega : 4 ≤ 5)).contDiff (n := ∞)
  fin_cases k
  · exact ((contDiff_Q_om3D.comp ht3).smul (contDiff_numDphiOp 1)).add
      ((((contDiff_N_om3D 1).comp ht3).mul (contDiff_N_c3D.comp ht4)).smul
        ((contDiff_numPhiOp.comp ht4).clm_comp contDiff_const))
  · exact (((contDiff_Q_om3D.comp ht3).smul (contDiff_numDphiOp 0)).add
      ((((contDiff_N_om3D 0).comp ht3).mul (contDiff_N_c3D.comp ht4)).smul
        ((contDiff_numPhiOp.comp ht4).clm_comp contDiff_const))).neg
  · exact contDiff_const

def numWOp (j : Fin 3) (z : Tower 3 5 (R 8)) : Tower 3 5 (Mat 3) →L[ℝ] ℝ :=
  let z2 := truncateTower (by omega : 2 ≤ 5) z
  ∑ k : Fin 3, adjE3D z2 j k • numUOp k z

lemma contDiff_numWOp (j : Fin 3) : ContDiff ℝ ∞ (numWOp j) := by
  have ht2 := (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 5)).contDiff (n := ∞)
  exact ContDiff.sum fun k _ => ((contDiff_adjE3D j k).comp ht2).smul (contDiff_numUOp k)

def Q_W5 (z : Tower 3 5 (R 8)) : ℝ :=
  let z2 := truncateTower (by omega : 2 ≤ 5) z
  let z4 := truncateTower (by omega : 4 ≤ 5) z
  detG1_at2 z2 * detE3D z2 ^ 2 * N_c3D z4 ^ 2

lemma contDiff_Q_W5 : ContDiff ℝ ∞ Q_W5 := by
  have ht2 := (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 5)).contDiff (n := ∞)
  have ht4 := (truncateTower (n := 3) (F := R 8) (by omega : 4 ≤ 5)).contDiff (n := ∞)
  exact ((contDiff_detG1_at2.comp ht2).mul ((contDiff_detE3D.comp ht2).pow 2)).mul
    ((contDiff_N_c3D.comp ht4).pow 2)

def numDWOp (i j : Fin 3) (z : Tower 3 6 (R 8)) : Tower 3 6 (Mat 3) →L[ℝ] ℝ :=
  let z5 := truncateTower (by omega : 5 ≤ 6) z
  Q_W5 z5 • totalDerivOp i (numWOp j) z -
    totalDeriv i Q_W5 z • ((numWOp j z5).comp (truncateTower (by omega : 5 ≤ 6)))

lemma contDiff_numDWOp (i j : Fin 3) : ContDiff ℝ ∞ (numDWOp i j) := by
  have ht5 := (truncateTower (n := 3) (F := R 8) (by omega : 5 ≤ 6)).contDiff (n := ∞)
  exact ((contDiff_Q_W5.comp ht5).smul (contDiff_totalDerivOp i (contDiff_numWOp j))).sub
    ((contDiff_totalDeriv i contDiff_Q_W5).smul (((contDiff_numWOp j).comp ht5).clm_comp contDiff_const))

def numROp (s : Fin 6) (z : Tower 3 6 (R 8)) : Tower 3 6 (Mat 3) →L[ℝ] ℝ :=
  let i := (pair6 s).1
  let j := (pair6 s).2
  let z2 := truncateTower (by omega : 2 ≤ 6) z
  let z5 := truncateTower (by omega : 5 ≤ 6) z
  (detG1_at2 z2 * Q_W5 z5 ^ 2) • evalH0 6 i j -
    detG1_at2 z2 • (numDWOp i j z + numDWOp j i z) +
    Q_W5 z5 • ∑ m : Fin 3, ∑ k : Fin 3,
      (gam2_3D 1 i j m z2 * adjG1_at2 z2 m k) •
        ((numWOp k z5).comp (truncateTower (by omega : 5 ≤ 6)))

lemma contDiff_numROp (s : Fin 6) : ContDiff ℝ ∞ (numROp s) := by
  have ht2 := (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 6)).contDiff (n := ∞)
  have ht5 := (truncateTower (n := 3) (F := R 8) (by omega : 5 ≤ 6)).contDiff (n := ∞)
  refine (((((contDiff_detG1_at2.comp ht2).mul ((contDiff_Q_W5.comp ht5).pow 2)).smul contDiff_const).sub
    ((contDiff_detG1_at2.comp ht2).smul
      ((contDiff_numDWOp (pair6 s).1 (pair6 s).2).add (contDiff_numDWOp (pair6 s).2 (pair6 s).1)))).add ?_)
  exact (contDiff_Q_W5.comp ht5).smul (ContDiff.sum fun m _ => ContDiff.sum fun k _ =>
    (((contDiff_gam2_3D 1 (pair6 s).1 (pair6 s).2 m).comp ht2).mul
      ((contDiff_adjG1_at2 m k).comp ht2)).smul (((contDiff_numWOp k).comp ht5).clm_comp contDiff_const))

def M5_3D (z : Tower 3 2 (R 8)) : Matrix (Fin 5) (Fin 5) ℝ :=
  (L0_3D z).submatrix Fin.succ id

lemma det_M5_3D (z : Tower 3 2 (R 8)) : (M5_3D z).det = e3D 0 z := by
  unfold M5_3D e3D
  simp [Fin.succAbove_zero]

def numU5Op (c : Fin 5) (z : Tower 3 6 (R 8)) : Tower 3 6 (Mat 3) →L[ℝ] ℝ :=
  let z2 := truncateTower (by omega : 2 ≤ 6) z
  ∑ r : Fin 5, (M5_3D z2).adjugate c r • numROp r.succ z

lemma contDiff_numU5Op (c : Fin 5) : ContDiff ℝ ∞ (numU5Op c) := by
  have ht2 := (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 6)).contDiff (n := ∞)
  exact ContDiff.sum fun r _ =>
    ((contDiff_adjugate_entry (M := M5_3D) (fun a b => contDiff_L0_3D a.succ b) c r).comp ht2).smul
      (contDiff_numROp r.succ)

def numAlphaOp (ν : Fin 2) (z : Tower 3 6 (R 8)) : Tower 3 6 (Mat 3) →L[ℝ] ℝ :=
  let z2 := truncateTower (by omega : 2 ≤ 6) z
  ((1 / 2 : ℝ) * detG1_at2 z2 * e3D 0 z2 ^ 3) •
    numU5Op (match ν with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1) z

lemma contDiff_numAlphaOp (ν : Fin 2) : ContDiff ℝ ∞ (numAlphaOp ν) := by
  have ht2 := (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 6)).contDiff (n := ∞)
  exact ((contDiff_const.mul (contDiff_detG1_at2.comp ht2)).mul
    (((contDiff_e3D 0).comp ht2).pow 3)).smul (contDiff_numU5Op _)

def numV0Op (m : Fin 3) (z : Tower 3 6 (R 8)) : Tower 3 6 (Mat 3) →L[ℝ] ℝ :=
  let z2 := truncateTower (by omega : 2 ≤ 6) z
  (detG1_at2 z2 ^ 2 * e3D 0 z2 ^ 3) • numU5Op ⟨m.val + 2, by have := m.isLt; omega⟩ z

lemma contDiff_numV0Op (m : Fin 3) : ContDiff ℝ ∞ (numV0Op m) := by
  have ht2 := (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 6)).contDiff (n := ∞)
  exact (((contDiff_detG1_at2.comp ht2).pow 2).mul
    (((contDiff_e3D 0).comp ht2).pow 3)).smul (contDiff_numU5Op _)

def numV1Op (l : Fin 3) (z : Tower 3 6 (R 8)) : Tower 3 6 (Mat 3) →L[ℝ] ℝ :=
  let z2 := truncateTower (by omega : 2 ≤ 6) z
  let z5 := truncateTower (by omega : 5 ≤ 6) z
  ∑ k : Fin 3, adjG1_at2 z2 l k •
    ((detG1_at2 z2 * e3D 0 z2 ^ 4 * Q_W5 z5) •
        ((numWOp k z5).comp (truncateTower (by omega : 5 ≤ 6))) -
      ∑ m : Fin 3, (g3D_at2 0 z2 k m * detG1_at2 z2 * e3D 0 z2 ^ 3) •
        numU5Op ⟨m.val + 2, by have := m.isLt; omega⟩ z)

lemma contDiff_numV1Op (l : Fin 3) : ContDiff ℝ ∞ (numV1Op l) := by
  have ht2 := (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 6)).contDiff (n := ∞)
  have ht5 := (truncateTower (n := 3) (F := R 8) (by omega : 5 ≤ 6)).contDiff (n := ∞)
  refine ContDiff.sum fun k _ => ((contDiff_adjG1_at2 l k).comp ht2).smul ?_
  refine ((((contDiff_detG1_at2.comp ht2).mul (((contDiff_e3D 0).comp ht2).pow 4)).mul
      (contDiff_Q_W5.comp ht5)).smul (((contDiff_numWOp k).comp ht5).clm_comp contDiff_const)).sub ?_
  exact ContDiff.sum fun m _ =>
    ((((contDiff_g3D_at2 0 k m).comp ht2).mul (contDiff_detG1_at2.comp ht2)).mul
      (((contDiff_e3D 0).comp ht2).pow 3)).smul (contDiff_numU5Op _)

def numVOp (ν : Fin 2) (m : Fin 3) (z : Tower 3 6 (R 8)) : Tower 3 6 (Mat 3) →L[ℝ] ℝ :=
  match ν with
  | ⟨0, _⟩ => numV0Op m z
  | ⟨1, _⟩ => numV1Op m z

lemma contDiff_numVOp (ν : Fin 2) (m : Fin 3) : ContDiff ℝ ∞ (numVOp ν m) := by
  fin_cases ν
  · exact contDiff_numV0Op m
  · exact contDiff_numV1Op m

def N_3D_coord (idx : Fin 8) (z : Tower 3 6 (R 8)) : Tower 3 6 (Mat 3) →L[ℝ] ℝ :=
  let z1 := truncateTower (by omega : 1 ≤ 6) z
  Fin.addCases
    (fun ν : Fin 2 =>
      jet0_1 z1 (wtIdx3 ν) • numAlphaOp ν z +
        ∑ m : Fin 3, jet1_1 z1 m (wtIdx3 ν) • numVOp ν m z)
    (fun r : Fin 6 =>
      let ν : Fin 2 := ⟨r.val / 3, by have := r.isLt; omega⟩
      ∑ m : Fin 3, jet1_1 z1 m (Fin.natAdd 2 r) • numVOp ν m z)
    idx

lemma contDiff_N_3D_coord (idx : Fin 8) : ContDiff ℝ ∞ (N_3D_coord idx) := by
  have ht1 := (truncateTower (n := 3) (F := R 8) (by omega : 1 ≤ 6)).contDiff (n := ∞)
  refine Fin.addCases (m := 2) (n := 6) (motive := fun i => ContDiff ℝ ∞ (N_3D_coord i)) (fun ν => ?_) (fun r => ?_) idx
  · unfold N_3D_coord
    simp only [Fin.addCases_left]
    exact (((contDiff_jet0_1 (wtIdx3 ν)).comp ht1).smul (contDiff_numAlphaOp ν)).add
      (ContDiff.sum fun m _ => ((contDiff_jet1_1 m (wtIdx3 ν)).comp ht1).smul (contDiff_numVOp ν m))
  · unfold N_3D_coord
    simp only [Fin.addCases_right]
    exact ContDiff.sum fun m _ =>
      ((contDiff_jet1_1 m (Fin.natAdd 2 r)).comp ht1).smul (contDiff_numVOp _ m)

def N_3D (z : Tower 3 6 (R 8)) : Lin (Tower 3 6 (Mat 3)) (R 8) :=
  ContinuousLinearMap.pi fun idx => N_3D_coord idx z

lemma contDiff_N_3D : ContDiff ℝ ∞ N_3D := by
  refine contDiff_clm_apply_iff.mpr fun H => contDiff_pi.mpr fun idx => ?_
  exact (contDiff_N_3D_coord idx).clm_apply contDiff_const

lemma lie_variation_formula {X : R 3 → R 8} {x : R 3} (hX : Reg X x)
    (ν : Fin 2) {α : R 3 → ℝ} {V : Fin 3 → R 3 → ℝ}
    (hV : ∀ m, DifferentiableAt ℝ (V m) x)
    {Y : R 3 → R 8}
    (hYw : Y x (wtIdx3 ν) = X x (wtIdx3 ν) * α x + ∑ m : Fin 3, d1 m X x (wtIdx3 ν) * V m x)
    (hYf : ∀ k : Fin 3, (fun y => Y y (potIdx3 ν k)) =ᶠ[𝓝 x]
      fun y => ∑ m : Fin 3, d1 m X y (potIdx3 ν k) * V m y)
    (i j : Fin 3) :
    2 * X x (wtIdx3 ν) * Y x (wtIdx3 ν) *
        (∑ k : Fin 3, d1 i X x (potIdx3 ν k) * d1 j X x (potIdx3 ν k)) +
      (X x (wtIdx3 ν)) ^ 2 *
        ∑ k : Fin 3, (d1 i X x (potIdx3 ν k) * d1 j (fun y => Y y (potIdx3 ν k)) x +
          d1 j X x (potIdx3 ν k) * d1 i (fun y => Y y (potIdx3 ν k)) x) =
      2 * α x * g3D ν (jet 1 X x) i j +
        ∑ m : Fin 3, (g3D ν (jet 1 X x) i m * d1 j (V m) x +
          g3D ν (jet 1 X x) j m * d1 i (V m) x +
          dg3D ν m i j (jet 2 X x) * V m x) := by
  have hdY (k : Fin 3) (l : Fin 3) :
      d1 l (fun y => Y y (potIdx3 ν k)) x =
        ∑ m : Fin 3, (d2 l m X x (potIdx3 ν k) * V m x +
          d1 m X x (potIdx3 ν k) * d1 l (V m) x) := by
    rw [d1_congr (hYf k) l]
    have htd (m : Fin 3) : DifferentiableAt ℝ (fun y => d1 m X y (potIdx3 ν k) * V m y) x :=
      ((reg_coord (reg_d1 hX m) (potIdx3 ν k)).atPt.differentiableAt (by simp)).mul (hV m)
    rw [d1_sum htd l]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [d1_fun_mul ((reg_coord (reg_d1 hX m) (potIdx3 ν k)).atPt.differentiableAt (by simp)) (hV m) l]
    have hd2 : d1 l (fun y => d1 m X y (potIdx3 ν k)) x = d2 l m X x (potIdx3 ν k) :=
      d1_eval_coord ((reg_d1 hX m).atPt.differentiableAt (by simp)) l (potIdx3 ν k)
    rw [hd2]
  have hdg (m : Fin 3) :
      dg3D ν m i j (jet 2 X x) =
        2 * X x (wtIdx3 ν) * d1 m X x (wtIdx3 ν) *
          (∑ k : Fin 3, d1 i X x (potIdx3 ν k) * d1 j X x (potIdx3 ν k)) +
        (X x (wtIdx3 ν)) ^ 2 *
          ∑ k : Fin 3, (d2 m i X x (potIdx3 ν k) * d1 j X x (potIdx3 ν k) +
            d1 i X x (potIdx3 ν k) * d2 m j X x (potIdx3 ν k)) := by
    unfold dg3D
    rw [← totalDeriv_apply m (contDiff_g3D_entry ν i j) hX.atPt]
    have hfn : (fun y => g3D ν (jet 1 X y) i j) =
        fun y => (X y (wtIdx3 ν) * X y (wtIdx3 ν)) *
          ∑ k : Fin 3, d1 i X y (potIdx3 ν k) * d1 j X y (potIdx3 ν k) := by
      funext y; simp [g3D, jet0_1_apply, jet1_1_apply, sq]
    rw [hfn]
    have hw_d : DifferentiableAt ℝ (fun y => X y (wtIdx3 ν)) x :=
      (reg_coord hX (wtIdx3 ν)).atPt.differentiableAt (by simp)
    have hzi_d (k : Fin 3) : DifferentiableAt ℝ (fun y => d1 i X y (potIdx3 ν k)) x :=
      (reg_coord (reg_d1 hX i) (potIdx3 ν k)).atPt.differentiableAt (by simp)
    have hzj_d (k : Fin 3) : DifferentiableAt ℝ (fun y => d1 j X y (potIdx3 ν k)) x :=
      (reg_coord (reg_d1 hX j) (potIdx3 ν k)).atPt.differentiableAt (by simp)
    have hsum_d : DifferentiableAt ℝ (fun y => ∑ k : Fin 3, d1 i X y (potIdx3 ν k) * d1 j X y (potIdx3 ν k)) x :=
      DifferentiableAt.fun_sum fun k _ => (hzi_d k).fun_mul (hzj_d k)
    rw [d1_fun_mul (hw_d.fun_mul hw_d) hsum_d m, d1_fun_mul hw_d hw_d m,
      d1_sum (fun k => (hzi_d k).fun_mul (hzj_d k)) m]
    have hdw : d1 m (fun y => X y (wtIdx3 ν)) x = d1 m X x (wtIdx3 ν) :=
      d1_eval_coord (hX.atPt.differentiableAt (by simp)) m (wtIdx3 ν)
    have hterm (k : Fin 3) :
        d1 m (fun y => d1 i X y (potIdx3 ν k) * d1 j X y (potIdx3 ν k)) x =
          d2 m i X x (potIdx3 ν k) * d1 j X x (potIdx3 ν k) +
          d1 i X x (potIdx3 ν k) * d2 m j X x (potIdx3 ν k) := by
      rw [d1_fun_mul (hzi_d k) (hzj_d k) m,
        d1_eval_coord ((reg_d1 hX i).atPt.differentiableAt (by simp)) m (potIdx3 ν k),
        d1_eval_coord ((reg_d1 hX j).atPt.differentiableAt (by simp)) m (potIdx3 ν k)]
      rfl
    simp_rw [hterm, hdw]
    ring
  have hcomm_i (k m : Fin 3) : d2 j m X x (potIdx3 ν k) = d2 m j X x (potIdx3 ν k) := by
    rw [d2_comm hX.atPt j m]
  have hcomm_j (k m : Fin 3) : d2 i m X x (potIdx3 ν k) = d2 m i X x (potIdx3 ν k) := by
    rw [d2_comm hX.atPt i m]
  simp_rw [hYw, hdY, hdg, hcomm_i, hcomm_j]
  simp only [g3D, Matrix.of_apply, jet0_1_apply, jet1_1_apply, Fin.sum_univ_three]
  ring

private lemma d1_quotient {f g : R 3 → ℝ} {x : R 3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (h : g x ≠ 0) (i : Fin 3) :
    d1 i (fun y => f y / g y) x = (d1 i f x * g x - f x * d1 i g x) / g x ^ 2 := by
  have he : (fun y => f y / g y * g y) =ᶠ[𝓝 x] f := by
    filter_upwards [hg.continuousAt.eventually_ne h] with y hy using div_mul_cancel₀ _ hy
  have hd : DifferentiableAt ℝ (fun y => f y / g y) x := by
    simp only [div_eq_mul_inv]
    exact hf.fun_mul (hg.inv h)
  have he' := d1_congr he i
  rw [d1_fun_mul hd hg] at he'
  rw [← he']
  field_simp
  ring

private lemma d1_add_three {f g : R 3 → ℝ} {x : R 3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    d1 i (fun y => f y + g y) x = d1 i f x + d1 i g x := d1_add hf hg i

set_option maxHeartbeats 14000000 in
def machine3D : GenMachine (sqOp (n := 3) c32) 6 where
  domain := {z : Tower 3 6 (R 8) | D_3D z ≠ 0}
  coeff := fun z => (D_3D z ^ 4)⁻¹ • N_3D z
  isOpen := isOpen_ne_fun contDiff_D_3D.continuous continuous_const
  regular := fun z hz =>
    ((((contDiff_D_3D.pow 4).contDiffAt.inv (pow_ne_zero 4 hz)).smul
      contDiff_N_3D.contDiffAt)).contDiffWithinAt
  solves := by
    intro X h x hX hdom hh hval
    have hD4_ne : D_3D (jet 6 X x) ≠ 0 := hdom
    have hdom_open : IsOpen {z : Tower 3 6 (R 8) | D_3D z ≠ 0} :=
      isOpen_ne_fun contDiff_D_3D.continuous continuous_const
    have hdom_ev : ∀ᶠ y in 𝓝 x, D_3D (jet 6 X y) ≠ 0 :=
      (jet_smooth hX.atPt 6).continuousAt (hdom_open.mem_nhds hdom)
    have hfactors (y : R 3) (hy : D_3D (jet 6 X y) ≠ 0) :
        detG1_at2 (jet 2 X y) ≠ 0 ∧ e3D 0 (jet 2 X y) ≠ 0 ∧
        detE3D (jet 2 X y) ≠ 0 ∧ N_c3D (jet 4 X y) ≠ 0 := by
      unfold D_3D D_3D4 at hy
      simp only [truncate_jet] at hy
      exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)),
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)),
        right_ne_zero_of_mul (left_ne_zero_of_mul hy),
        right_ne_zero_of_mul hy⟩
    let φ : R 3 → ℝ := fun y => numPhiOp (jet 4 X y) (jet 4 h y) / N_c3D (jet 4 X y)
    let omegaField : Fin 3 → R 3 → ℝ := fun k y => N_om3D k (jet 3 X y) / Q_om3D (jet 3 X y)
    let U : Fin 3 → R 3 → ℝ := fun k y => numUOp k (jet 5 X y) (jet 5 h y) /
      (Q_om3D (jet 3 X y) * N_c3D (jet 4 X y) ^ 2)
    let W : Fin 3 → R 3 → ℝ := fun j y => numWOp j (jet 5 X y) (jet 5 h y) / Q_W5 (jet 5 X y)
    let r_vec : Fin 6 → R 3 → ℝ := fun s y => numROp s (jet 6 X y) (jet 6 h y) /
      (detG1_at2 (jet 2 X y) * Q_W5 (jet 5 X y) ^ 2)
    let u5 : Fin 5 → R 3 → ℝ := fun c y => numU5Op c (jet 6 X y) (jet 6 h y) /
      (e3D 0 (jet 2 X y) * detG1_at2 (jet 2 X y) * Q_W5 (jet 5 X y) ^ 2)
    let α : Fin 2 → R 3 → ℝ := fun ν y => numAlphaOp ν (jet 6 X y) (jet 6 h y) / D_3D (jet 6 X y) ^ 4
    let V : Fin 2 → Fin 3 → R 3 → ℝ := fun ν m y =>
      numVOp ν m (jet 6 X y) (jet 6 h y) / D_3D (jet 6 X y) ^ 4
    let Y : R 3 → R 8 := fun y => ((D_3D (jet 6 X y) ^ 4)⁻¹ • N_3D (jet 6 X y)) (jet 6 h y)
    have hD_fact (y : R 3) : D_3D (jet 6 X y) =
        detG1_at2 (jet 2 X y) * e3D 0 (jet 2 X y) * detE3D (jet 2 X y) * N_c3D (jet 4 X y) := by
      unfold D_3D D_3D4; simp [truncate_jet]
    have hQW_fact (y : R 3) : Q_W5 (jet 5 X y) =
        detG1_at2 (jet 2 X y) * detE3D (jet 2 X y) ^ 2 * N_c3D (jet 4 X y) ^ 2 := by
      unfold Q_W5; simp [truncate_jet]
    have hQom_fact (y : R 3) : Q_om3D (jet 3 X y) = detG1_at2 (jet 2 X y) * detE3D (jet 2 X y) := by
      unfold Q_om3D; simp [truncate_jet]
    have hdphi_eq (l : Fin 3) : ∀ᶠ y in 𝓝 x,
        d1 l φ y = numDphiOp l (jet 5 X y) (jet 5 h y) / N_c3D (jet 4 X y) ^ 2 := by
      filter_upwards [eventually_eventually_nhds.mpr hX, eventually_eventually_nhds.mpr hh, hdom_ev]
        with y hyX hyh hyd
      change Reg X y at hyX
      change Reg h y at hyh
      have hnc : N_c3D (jet 4 X y) ≠ 0 := (hfactors y hyd).2.2.2
      have hnum_d : DifferentiableAt ℝ (fun z => numPhiOp (jet 4 X z) (jet 4 h z)) y :=
        ((contDiff_numPhiOp.contDiffAt.comp y (jet_smooth hyX.atPt 4)).clm_apply
          (jet_smooth hyh.atPt 4)).differentiableAt (by simp)
      have hden_d : DifferentiableAt ℝ (fun z => N_c3D (jet 4 X z)) y :=
        (contDiff_N_c3D.contDiffAt.comp y (jet_smooth hyX.atPt 4)).differentiableAt (by simp)
      unfold φ
      rw [d1_quotient hnum_d hden_d hnc l, totalDerivOp_apply l contDiff_numPhiOp hyX.atPt hyh.atPt,
        totalDeriv_apply l contDiff_N_c3D hyX.atPt]
      simp only [numDphiOp, truncate_jet, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
      ring
    have hU_eq : ∀ᶠ y in 𝓝 x,
        U 0 y = d1 1 φ y + omegaField 1 y * φ y ∧
        U 1 y = -(d1 0 φ y + omegaField 0 y * φ y) ∧
        U 2 y = 0 := by
      filter_upwards [hdphi_eq 0, hdphi_eq 1, hdom_ev] with y hd0 hd1 hyd
      obtain ⟨hg1, _, hde, hnc⟩ := hfactors y hyd
      have hqom : Q_om3D (jet 3 X y) ≠ 0 := by rw [hQom_fact]; exact mul_ne_zero hg1 hde
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [U, omegaField, φ]
        rw [hd1]
        simp only [numUOp, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, truncate_jet, smul_eq_mul]
        field_simp [hqom, hnc]
      · dsimp only [U, omegaField, φ]
        rw [hd0]
        simp only [numUOp, neg_apply, add_apply,
          smul_apply, ContinuousLinearMap.comp_apply, truncate_jet, smul_eq_mul]
        field_simp [hqom, hnc]
      · simp [U, numUOp]
    have hW_eq (j : Fin 3) : ∀ᶠ y in 𝓝 x,
        W j y = (detE3D (jet 2 X y))⁻¹ * ∑ k : Fin 3, adjE3D (jet 2 X y) j k * U k y := by
      filter_upwards [hdom_ev] with y hyd
      obtain ⟨hg1, _, hde, hnc⟩ := hfactors y hyd
      have hqom : Q_om3D (jet 3 X y) ≠ 0 := by rw [hQom_fact]; exact mul_ne_zero hg1 hde
      dsimp only [W, U]
      rw [hQW_fact, hQom_fact]
      simp only [numWOp, sum_apply, smul_apply,
        truncate_jet, smul_eq_mul]
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp [hg1, hde, hnc]

    have hdW_eq (i j : Fin 3) :
        d1 i (W j) x = numDWOp i j (jet 6 X x) (jet 6 h x) / Q_W5 (jet 5 X x) ^ 2 := by
      obtain ⟨hg1, _, hde, hnc⟩ := hfactors x hD4_ne
      have hqw : Q_W5 (jet 5 X x) ≠ 0 := by rw [hQW_fact]; exact mul_ne_zero (mul_ne_zero hg1 (pow_ne_zero 2 hde)) (pow_ne_zero 2 hnc)
      have hnum_d : DifferentiableAt ℝ (fun z => numWOp j (jet 5 X z) (jet 5 h z)) x :=
        ((contDiff_numWOp j).contDiffAt.comp x (jet_smooth hX.atPt 5) |>.clm_apply
          (jet_smooth hh.atPt 5)).differentiableAt (by simp)
      have hden_d : DifferentiableAt ℝ (fun z => Q_W5 (jet 5 X z)) x :=
        (contDiff_Q_W5.contDiffAt.comp x (jet_smooth hX.atPt 5)).differentiableAt (by simp)
      unfold W
      rw [d1_quotient hnum_d hden_d hqw i, totalDerivOp_apply i (contDiff_numWOp j) hX.atPt hh.atPt,
        totalDeriv_apply i contDiff_Q_W5 hX.atPt]
      simp only [numDWOp, truncate_jet, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
      ring
    have hE_mul_W (i : Fin 3) : ∀ᶠ y in 𝓝 x, ∑ j : Fin 3, E3D (jet 2 X y) i j * W j y = U i y := by
      filter_upwards [hW_eq 0, hW_eq 1, hW_eq 2, hdom_ev] with y hW0 hW1 hW2 hyd
      obtain ⟨_, _, hde, _⟩ := hfactors y hyd
      have hW_all (j : Fin 3) : W j y = (detE3D (jet 2 X y))⁻¹ * ∑ k : Fin 3, adjE3D (jet 2 X y) j k * U k y := by
        fin_cases j; exact hW0; exact hW1; exact hW2
      simp_rw [hW_all]
      have hmat : ∑ j : Fin 3, E3D (jet 2 X y) i j * ((detE3D (jet 2 X y))⁻¹ *
          ∑ k : Fin 3, adjE3D (jet 2 X y) j k * U k y) =
          (detE3D (jet 2 X y))⁻¹ * ((E3D (jet 2 X y) * adjE3D (jet 2 X y)).mulVec (fun k => U k y) i) := by

        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_

        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hmat, show E3D (jet 2 X y) * adjE3D (jet 2 X y) = detE3D (jet 2 X y) • (1 : Matrix (Fin 3) (Fin 3) ℝ) from
        Matrix.mul_adjugate (E3D (jet 2 X y)), Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hde]
    have hdiv_U : ∑ k : Fin 3, (d1 k (U k) x + omegaField k x * U k x) =
        (N_c3D (jet 4 X x) / Q_om3D (jet 3 X x) ^ 2) * φ x := by
      obtain ⟨hg1, _, hde, hnc⟩ := hfactors x hD4_ne
      have hqom : Q_om3D (jet 3 X x) ≠ 0 := by rw [hQom_fact]; exact mul_ne_zero hg1 hde
      have hφ_reg : ContDiffAt ℝ ∞ φ x :=
        ((contDiff_numPhiOp.contDiffAt.comp x (jet_smooth hX.atPt 4)).clm_apply
          (jet_smooth hh.atPt 4)).div (contDiff_N_c3D.contDiffAt.comp x (jet_smooth hX.atPt 4)) hnc
      have hω_reg (k : Fin 3) : ContDiffAt ℝ ∞ (omegaField k) x :=
        ((contDiff_N_om3D k).contDiffAt.comp x (jet_smooth hX.atPt 3)).div
          (contDiff_Q_om3D.contDiffAt.comp x (jet_smooth hX.atPt 3)) hqom
      have hU0_ev : U 0 =ᶠ[𝓝 x] fun y => d1 1 φ y + omegaField 1 y * φ y := hU_eq.mono fun _ h => h.1
      have hU1_ev : U 1 =ᶠ[𝓝 x] fun y => -(d1 0 φ y + omegaField 0 y * φ y) := hU_eq.mono fun _ h => h.2.1
      have hU2_ev : U 2 =ᶠ[𝓝 x] fun _ => 0 := hU_eq.mono fun _ h => h.2.2
      have hdU0 : d1 0 (U 0) x = d2 0 1 φ x + d1 0 (omegaField 1) x * φ x + omegaField 1 x * d1 0 φ x := by
        rw [d1_congr hU0_ev 0]
        have hd1 : DifferentiableAt ℝ (d1 1 φ) x := ((hφ_reg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
        have hdw := (hω_reg 1).differentiableAt (by simp)
        have hdp := hφ_reg.differentiableAt (by simp)
        rw [d1_add_three hd1 (hdw.fun_mul hdp) 0, d1_fun_mul hdw hdp 0, d2, add_assoc]
      have hdU1 : d1 1 (U 1) x = -(d2 1 0 φ x + d1 1 (omegaField 0) x * φ x + omegaField 0 x * d1 1 φ x) := by
        rw [d1_congr hU1_ev 1]
        have hd1 : DifferentiableAt ℝ (d1 0 φ) x := ((hφ_reg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
        have hdw := (hω_reg 0).differentiableAt (by simp)
        have hdp := hφ_reg.differentiableAt (by simp)
        have hneg : d1 1 (fun y => -(d1 0 φ y + omegaField 0 y * φ y)) x = -d1 1 (fun y => d1 0 φ y + omegaField 0 y * φ y) x := by
          unfold d1; rw [fderiv_fun_neg]; rfl
        rw [hneg, d1_add_three hd1 (hdw.fun_mul hdp) 1, d1_fun_mul hdw hdp 1, d2, add_assoc]
      have hdU2 : d1 2 (U 2) x = 0 := by rw [d1_congr hU2_ev 2]; simp [d1]
      have hcomm_φ : d2 0 1 φ x = d2 1 0 φ x := d2_comm hφ_reg 0 1
      have hdω (l k : Fin 3) :
          d1 l (omegaField k) x =
            (totalDeriv l (N_om3D k) (jet 4 X x) * Q_om3D (jet 3 X x) -
              N_om3D k (jet 3 X x) * totalDeriv l Q_om3D (jet 4 X x)) / Q_om3D (jet 3 X x) ^ 2 := by
        have hn_d : DifferentiableAt ℝ (fun z => N_om3D k (jet 3 X z)) x :=
          ((contDiff_N_om3D k).contDiffAt.comp x (jet_smooth hX.atPt 3)).differentiableAt (by simp)
        have hq_d : DifferentiableAt ℝ (fun z => Q_om3D (jet 3 X z)) x :=
          (contDiff_Q_om3D.contDiffAt.comp x (jet_smooth hX.atPt 3)).differentiableAt (by simp)
        unfold omegaField
        rw [d1_quotient hn_d hq_d hqom l, totalDeriv_apply l (contDiff_N_om3D k) hX.atPt,
          totalDeriv_apply l contDiff_Q_om3D hX.atPt]
      have hU0x := hU_eq.self_of_nhds.1
      have hU1x := hU_eq.self_of_nhds.2.1
      have hU2x := hU_eq.self_of_nhds.2.2
      rw [Fin.sum_univ_three, hdU0, hdU1, hdU2, hU0x, hU1x, hU2x, hcomm_φ]
      have hdiff_ω : d1 0 (omegaField 1) x - d1 1 (omegaField 0) x = N_c3D (jet 4 X x) / Q_om3D (jet 3 X x) ^ 2 := by
        rw [hdω 0 1, hdω 1 0, ← sub_div]
        simp [N_c3D, truncate_jet]
      calc
        d2 1 0 φ x + d1 0 (omegaField 1) x * φ x + omegaField 1 x * d1 0 φ x + omegaField 0 x * (d1 1 φ x + omegaField 1 x * φ x) +
          (-(d2 1 0 φ x + d1 1 (omegaField 0) x * φ x + omegaField 0 x * d1 1 φ x) + omegaField 1 x * -(d1 0 φ x + omegaField 0 x * φ x)) +
          (0 + omegaField 2 x * 0)
            = (d1 0 (omegaField 1) x - d1 1 (omegaField 0) x) * φ x := by ring
        _ = N_c3D (jet 4 X x) / Q_om3D (jet 3 X x) ^ 2 * φ x := by rw [hdiff_ω]
    have hE_D1W : (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, E3D (jet 2 X x) i j *
        (d1 i (W j) x + d1 j (W i) x -
          ∑ m : Fin 3, ∑ k : Fin 3, gam2_3D 1 i j m (jet 2 X x) *
            ((detG1_at2 (jet 2 X x))⁻¹ * adjG1_at2 (jet 2 X x) m k) * W k x) =
        ∑ s : Fin 6, e3D s (jet 2 X x) * symTo6 (h x) s := by
      obtain ⟨hg1, _, hde, hnc⟩ := hfactors x hD4_ne
      have hqom : Q_om3D (jet 3 X x) ≠ 0 := by rw [hQom_fact]; exact mul_ne_zero hg1 hde
      have hqw : Q_W5 (jet 5 X x) ≠ 0 := by rw [hQW_fact]; exact mul_ne_zero (mul_ne_zero hg1 (pow_ne_zero 2 hde)) (pow_ne_zero 2 hnc)
      have hW_diff (j : Fin 3) : DifferentiableAt ℝ (W j) x :=
        (((contDiff_numWOp j).contDiffAt.comp x (jet_smooth hX.atPt 5)).clm_apply
          (jet_smooth hh.atPt 5)).div (contDiff_Q_W5.contDiffAt.comp x (jet_smooth hX.atPt 5)) hqw
        |>.differentiableAt (by simp)
      have hE_diff (i j : Fin 3) : DifferentiableAt ℝ (fun y => E3D (jet 2 X y) i j) x :=
        ((contDiff_E3D_entry i j).contDiffAt.comp x (jet_smooth hX.atPt 2)).differentiableAt (by simp)
      have hdEW (i : Fin 3) :
          d1 i (U i) x = ∑ j : Fin 3, (dE3D i i j (jet 3 X x) * W j x + E3D (jet 2 X x) i j * d1 i (W j) x) := by
        rw [← d1_congr (hE_mul_W i) i, d1_sum (fun j => (hE_diff i j).fun_mul (hW_diff j)) i]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [d1_fun_mul (hE_diff i j) (hW_diff j) i, totalDeriv_apply i (contDiff_E3D_entry i j) hX.atPt]
        rfl
      have hsym_sum : ∑ i : Fin 3, ∑ j : Fin 3, E3D (jet 2 X x) i j * d1 j (W i) x =
          ∑ i : Fin 3, ∑ j : Fin 3, E3D (jet 2 X x) i j * d1 i (W j) x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [E3D_symm]
      have hω_dot : ∑ k : Fin 3, omegaField k x * U k x =
          -(∑ j : Fin 3, (∑ i : Fin 3, dE3D i i j (jet 3 X x)) * W j x +
            (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ j : Fin 3,
              E3D (jet 2 X x) i l * gam2_3D 1 i l m (jet 2 X x) *
                ((detG1_at2 (jet 2 X x))⁻¹ * adjG1_at2 (jet 2 X x) m j) * W j x) := by
        have hW_at (j : Fin 3) := (hW_eq j).self_of_nhds
        have hU_ω : ∑ k : Fin 3, omegaField k x * U k x =
            - ∑ j : Fin 3, ((∑ i : Fin 3, dE3D i i j (jet 3 X x)) +
              (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
                E3D (jet 2 X x) i l * gam2_3D 1 i l m (jet 2 X x) *
                  ((detG1_at2 (jet 2 X x))⁻¹ * adjG1_at2 (jet 2 X x) m j)) * W j x := by
          simp_rw [hW_at]
          dsimp only [omegaField]
          simp only [N_om3D, truncate_jet, hQom_fact]
          simp only [Fin.sum_univ_three]
          field_simp [hg1, hde]
          ring
        rw [hU_ω]
        congr 1
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
      have hlhs : (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, E3D (jet 2 X x) i j *
          (d1 i (W j) x + d1 j (W i) x -
            ∑ m : Fin 3, ∑ k : Fin 3, gam2_3D 1 i j m (jet 2 X x) *
              ((detG1_at2 (jet 2 X x))⁻¹ * adjG1_at2 (jet 2 X x) m k) * W k x) =
          ∑ k : Fin 3, (d1 k (U k) x + omegaField k x * U k x) := by
        rw [Finset.sum_add_distrib]
        simp_rw [hdEW, Finset.sum_add_distrib, hω_dot]
        have h1 : ∑ i : Fin 3, ∑ j : Fin 3, E3D (jet 2 X x) i j *
            (d1 i (W j) x + d1 j (W i) x -
              ∑ m : Fin 3, ∑ k : Fin 3, gam2_3D 1 i j m (jet 2 X x) *
                ((detG1_at2 (jet 2 X x))⁻¹ * adjG1_at2 (jet 2 X x) m k) * W k x) =
            (∑ i : Fin 3, ∑ j : Fin 3, E3D (jet 2 X x) i j * d1 i (W j) x) +
            (∑ i : Fin 3, ∑ j : Fin 3, E3D (jet 2 X x) i j * d1 j (W i) x) -
            (∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3,
              E3D (jet 2 X x) i j * gam2_3D 1 i j m (jet 2 X x) *
                ((detG1_at2 (jet 2 X x))⁻¹ * adjG1_at2 (jet 2 X x) m k) * W k x) := by
          simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
        rw [h1, hsym_sum]
        have hd_comm : ∑ i : Fin 3, ∑ j : Fin 3, dE3D i i j (jet 3 X x) * W j x =
            ∑ j : Fin 3, (∑ i : Fin 3, dE3D i i j (jet 3 X x)) * W j x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        rw [hd_comm]
        ring
      rw [hlhs, hdiv_U]
      dsimp only [φ, numPhiOp]
      simp only [smul_apply, sum_apply, evalH0_apply,
        truncate_jet, smul_eq_mul, symTo6]
      field_simp [hqom, hnc]
    have hr_def (s : Fin 6) :
        r_vec s x = h x (pair6 s).1 (pair6 s).2 -
          (d1 (pair6 s).1 (W (pair6 s).2) x + d1 (pair6 s).2 (W (pair6 s).1) x -
            ∑ m : Fin 3, ∑ k : Fin 3, gam2_3D 1 (pair6 s).1 (pair6 s).2 m (jet 2 X x) *
              ((detG1_at2 (jet 2 X x))⁻¹ * adjG1_at2 (jet 2 X x) m k) * W k x) := by
      obtain ⟨hg1, _, hde, hnc⟩ := hfactors x hD4_ne
      have hqw : Q_W5 (jet 5 X x) ≠ 0 := by rw [hQW_fact]; exact mul_ne_zero (mul_ne_zero hg1 (pow_ne_zero 2 hde)) (pow_ne_zero 2 hnc)
      dsimp only [r_vec]
      simp only [numROp, add_apply, sub_apply,
        smul_apply, sum_apply,
        ContinuousLinearMap.comp_apply, evalH0_apply, truncate_jet, smul_eq_mul]
      rw [hdW_eq (pair6 s).1 (pair6 s).2, hdW_eq (pair6 s).2 (pair6 s).1]
      dsimp only [W]
      simp_rw [Finset.mul_sum]
      rw [add_div, sub_div]
      have h1 : detG1_at2 (jet 2 X x) * Q_W5 (jet 5 X x) ^ 2 * h x (pair6 s).1 (pair6 s).2 /
          (detG1_at2 (jet 2 X x) * Q_W5 (jet 5 X x) ^ 2) = h x (pair6 s).1 (pair6 s).2 := by
        field_simp [hg1, hqw]
      have h2 : detG1_at2 (jet 2 X x) * (numDWOp (pair6 s).1 (pair6 s).2 (jet 6 X x) (jet 6 h x) +
          numDWOp (pair6 s).2 (pair6 s).1 (jet 6 X x) (jet 6 h x)) /
          (detG1_at2 (jet 2 X x) * Q_W5 (jet 5 X x) ^ 2) =
          numDWOp (pair6 s).1 (pair6 s).2 (jet 6 X x) (jet 6 h x) / Q_W5 (jet 5 X x) ^ 2 +
          numDWOp (pair6 s).2 (pair6 s).1 (jet 6 X x) (jet 6 h x) / Q_W5 (jet 5 X x) ^ 2 := by
        field_simp [hg1, hqw]
      have h3 : (∑ m : Fin 3, ∑ k : Fin 3,
          Q_W5 (jet 5 X x) * (gam2_3D 1 (pair6 s).1 (pair6 s).2 m (jet 2 X x) *
            adjG1_at2 (jet 2 X x) m k * numWOp k (jet 5 X x) (jet 5 h x))) /
          (detG1_at2 (jet 2 X x) * Q_W5 (jet 5 X x) ^ 2) =
          ∑ m : Fin 3, ∑ k : Fin 3, gam2_3D 1 (pair6 s).1 (pair6 s).2 m (jet 2 X x) *
            ((detG1_at2 (jet 2 X x))⁻¹ * adjG1_at2 (jet 2 X x) m k) *
              (numWOp k (jet 5 X x) (jet 5 h x) / Q_W5 (jet 5 X x)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp [hg1, hqw]
      rw [h1, h2, h3]
      ring
    have he_r_zero : ∑ s : Fin 6, e3D s (jet 2 X x) * r_vec s x = 0 := by
      let Rmat : Mat 3 := fun i j =>
        h x i j - (d1 i (W j) x + d1 j (W i) x -
          ∑ m : Fin 3, ∑ k : Fin 3, gam2_3D 1 i j m (jet 2 X x) *
            ((detG1_at2 (jet 2 X x))⁻¹ * adjG1_at2 (jet 2 X x) m k) * W k x)
      have hR_symm : IsSymMat Rmat := by
        intro i j
        have hhs : h x i j = h x j i := hval.self_of_nhds i j
        have hgam (m : Fin 3) : gam2_3D 1 i j m (jet 2 X x) = gam2_3D 1 j i m (jet 2 X x) := by
          unfold gam2_3D dg3D
          have hg_s : (fun w => g3D 1 w i j) = fun w => g3D 1 w j i := funext fun w => g3D_symm 1 w i j
          rw [hg_s]
          ring
        simp only [Rmat, hhs, hgam]
        ring
      have hsym_r (s : Fin 6) : symTo6 Rmat s = r_vec s x := (hr_def s).symm
      have hinner := E3D_inner_eq (jet 2 X x) hR_symm
      simp_rw [hsym_r] at hinner
      have hinner_val : ∑ i : Fin 3, ∑ j : Fin 3, E3D (jet 2 X x) i j * Rmat i j = 0 := by
        have h1 : ∑ i : Fin 3, ∑ j : Fin 3, E3D (jet 2 X x) i j * Rmat i j =
            (∑ i : Fin 3, ∑ j : Fin 3, E3D (jet 2 X x) i j * h x i j) -
            (∑ i : Fin 3, ∑ j : Fin 3, E3D (jet 2 X x) i j *
              (d1 i (W j) x + d1 j (W i) x -
                ∑ m : Fin 3, ∑ k : Fin 3, gam2_3D 1 i j m (jet 2 X x) *
                  ((detG1_at2 (jet 2 X x))⁻¹ * adjG1_at2 (jet 2 X x) m k) * W k x)) := by
          simp_rw [Rmat, mul_sub, Finset.sum_sub_distrib]
        rw [h1, E3D_inner_eq (jet 2 X x) hval.self_of_nhds]
        linarith [hE_D1W]
      linarith
    have hL0_u5 (s : Fin 6) : ∑ c : Fin 5, L0_3D (jet 2 X x) s c * u5 c x = r_vec s x := by
      obtain ⟨hg1, he0, hde, hnc⟩ := hfactors x hD4_ne
      have hqw : Q_W5 (jet 5 X x) ≠ 0 := by rw [hQW_fact]; exact mul_ne_zero (mul_ne_zero hg1 (pow_ne_zero 2 hde)) (pow_ne_zero 2 hnc)
      have hsucc (t : Fin 5) : ∑ c : Fin 5, L0_3D (jet 2 X x) t.succ c * u5 c x = r_vec t.succ x := by
        have hmul : ((M5_3D (jet 2 X x)).mulVec ((M5_3D (jet 2 X x)).adjugate.mulVec
            (fun r : Fin 5 => r_vec r.succ x))) t = e3D 0 (jet 2 X x) * r_vec t.succ x := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, det_M5_3D, Matrix.smul_mulVec,
            Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
        have hu5_eq (c : Fin 5) :
            u5 c x = (e3D 0 (jet 2 X x))⁻¹ * ((M5_3D (jet 2 X x)).adjugate.mulVec
              (fun r : Fin 5 => r_vec r.succ x)) c := by
          dsimp only [u5, r_vec, numU5Op]
          simp only [Matrix.mulVec, dotProduct, sum_apply,
            smul_apply, truncate_jet, smul_eq_mul]
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ => ?_
          field_simp [he0, hg1, hqw]
        simp_rw [hu5_eq]
        have h1 : ∑ c : Fin 5, L0_3D (jet 2 X x) t.succ c *
            ((e3D 0 (jet 2 X x))⁻¹ * ((M5_3D (jet 2 X x)).adjugate.mulVec
              (fun r : Fin 5 => r_vec r.succ x)) c) =
            (e3D 0 (jet 2 X x))⁻¹ * ((M5_3D (jet 2 X x)).mulVec
              ((M5_3D (jet 2 X x)).adjugate.mulVec (fun r : Fin 5 => r_vec r.succ x))) t := by
          simp only [Matrix.mulVec, dotProduct, M5_3D, Matrix.submatrix_apply, id_eq]
          rw [Finset.mul_sum]

          refine Finset.sum_congr rfl fun c _ => by ring
        rw [h1, hmul, inv_mul_cancel_left₀ he0]
      refine Fin.cases ?_ hsucc s
      have horth : ∑ s' : Fin 6, e3D s' (jet 2 X x) * (∑ c : Fin 5, L0_3D (jet 2 X x) s' c * u5 c x) = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun c _ => ?_
        have h1 : ∑ s' : Fin 6, e3D s' (jet 2 X x) * (L0_3D (jet 2 X x) s' c * u5 c x) =
            (∑ s' : Fin 6, e3D s' (jet 2 X x) * L0_3D (jet 2 X x) s' c) * u5 c x := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s' _ => by ring
        rw [h1, e3D_orth, zero_mul]
      rw [Fin.sum_univ_succ] at horth he_r_zero
      simp_rw [hsucc] at horth
      have h0 : e3D 0 (jet 2 X x) * (∑ c : Fin 5, L0_3D (jet 2 X x) 0 c * u5 c x) =
          e3D 0 (jet 2 X x) * r_vec 0 x := by linarith
      exact mul_left_cancel₀ he0 h0
    have hα_u5 : α 0 x = (1 / 2 : ℝ) * u5 0 x ∧ α 1 x = (1 / 2 : ℝ) * u5 1 x := by
      obtain ⟨hg1, he0, hde, hnc⟩ := hfactors x hD4_ne
      have hqw : Q_W5 (jet 5 X x) ≠ 0 := by rw [hQW_fact]; exact mul_ne_zero (mul_ne_zero hg1 (pow_ne_zero 2 hde)) (pow_ne_zero 2 hnc)
      constructor
      · dsimp only [α, u5, numAlphaOp]
        rw [hD_fact, hQW_fact]
        simp only [smul_apply, truncate_jet, smul_eq_mul]
        field_simp [hg1, he0, hde, hnc]
      · dsimp only [α, u5, numAlphaOp]
        rw [hD_fact, hQW_fact]
        simp only [smul_apply, truncate_jet, smul_eq_mul]
        field_simp [hg1, he0, hde, hnc]
    have hV0_u5 (m : Fin 3) : V 0 m x = detG1_at2 (jet 2 X x) * u5 ⟨m.val + 2, by have := m.isLt; omega⟩ x := by
      obtain ⟨hg1, he0, hde, hnc⟩ := hfactors x hD4_ne
      dsimp only [V, u5, numVOp, numV0Op]
      rw [hD_fact, hQW_fact]
      simp only [smul_apply, truncate_jet, smul_eq_mul]
      field_simp [hg1, he0, hde, hnc]
    have hV1_W (l : Fin 3) : ∀ᶠ y in 𝓝 x,
        V 1 l y = (detG1_at2 (jet 2 X y))⁻¹ *
          ∑ k : Fin 3, adjG1_at2 (jet 2 X y) l k * (W k y - ∑ m : Fin 3, g3D_at2 0 (jet 2 X y) k m * V 0 m y) := by
      filter_upwards [hdom_ev] with y hyd
      obtain ⟨hg1, he0, hde, hnc⟩ := hfactors y hyd
      dsimp only [V, W, numVOp, numV1Op, numV0Op]
      simp only [sum_apply, smul_apply,
        sub_apply, ContinuousLinearMap.comp_apply, truncate_jet, smul_eq_mul]
      rw [hD_fact, hQW_fact]
      simp only [Fin.sum_univ_three]
      field_simp [hg1, he0, hde, hnc]
    have hg0V0_g1V1 (k : Fin 3) : ∀ᶠ y in 𝓝 x,
        ∑ m : Fin 3, g3D (0 : Fin 2) (jet 1 X y) k m * V 0 m y +
        ∑ m : Fin 3, g3D (1 : Fin 2) (jet 1 X y) k m * V 1 m y = W k y := by
      filter_upwards [hV1_W 0, hV1_W 1, hV1_W 2, hdom_ev] with y h10 h11 h12 hyd
      obtain ⟨hg1, _, _, _⟩ := hfactors y hyd
      have h1a (l : Fin 3) : V 1 l y = (detG1_at2 (jet 2 X y))⁻¹ *
          ∑ p : Fin 3, adjG1_at2 (jet 2 X y) l p * (W p y - ∑ m : Fin 3, g3D_at2 0 (jet 2 X y) p m * V 0 m y) := by
        fin_cases l; exact h10; exact h11; exact h12
      simp_rw [h1a]
      let diff : Fin 3 → ℝ := fun p => W p y - ∑ m : Fin 3, g3D_at2 0 (jet 2 X y) p m * V 0 m y
      have hmat : ∑ m : Fin 3, g3D 1 (jet 1 X y) k m *
          ((detG1_at2 (jet 2 X y))⁻¹ * ∑ p : Fin 3, adjG1_at2 (jet 2 X y) m p * diff p) =
          (detG1_at2 (jet 2 X y))⁻¹ * ((g3D_at2 1 (jet 2 X y) * adjG1_at2 (jet 2 X y)).mulVec diff) k := by

        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
          g3D_at2, truncate_jet]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_

        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hmat, show g3D_at2 1 (jet 2 X y) * adjG1_at2 (jet 2 X y) =
        detG1_at2 (jet 2 X y) • (1 : Matrix (Fin 3) (Fin 3) ℝ) from Matrix.mul_adjugate _,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hg1]
      simp [diff, g3D_at2, truncate_jet]
    have hV_diff (ν : Fin 2) (m : Fin 3) : DifferentiableAt ℝ (V ν m) x :=
      (((contDiff_numVOp ν m).contDiffAt.comp x (jet_smooth hX.atPt 6)).clm_apply
        (jet_smooth hh.atPt 6)).div
        ((contDiff_D_3D.pow 4).contDiffAt.comp x (jet_smooth hX.atPt 6)) (pow_ne_zero 4 hD4_ne)
      |>.differentiableAt (by simp)
    have hYw_eq (ν : Fin 2) :
        Y x (wtIdx3 ν) = X x (wtIdx3 ν) * α ν x + ∑ m : Fin 3, d1 m X x (wtIdx3 ν) * V ν m x := by
      dsimp only [Y, α, V, N_3D, N_3D_coord, wtIdx3]
      simp only [smul_apply, ContinuousLinearMap.pi_apply, Pi.smul_apply,
        smul_eq_mul, Fin.addCases_left, add_apply,
        sum_apply, truncate_jet, jet0_1_apply, jet1_1_apply]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun m _ => by ring
    have hYf_eq (ν : Fin 2) (k : Fin 3) :
        (fun y => Y y (potIdx3 ν k)) =ᶠ[𝓝 x] fun y => ∑ m : Fin 3, d1 m X y (potIdx3 ν k) * V ν m y := by
      refine Filter.Eventually.of_forall fun y => ?_
      dsimp only [Y, V, N_3D, N_3D_coord, potIdx3]
      simp only [smul_apply, ContinuousLinearMap.pi_apply, Pi.smul_apply,
        smul_eq_mul, Fin.addCases_right, sum_apply, truncate_jet, jet1_1_apply]
      have hdiv : (⟨(ν.val * 3 + k.val) / 3, by have := ν.isLt; have := k.isLt; omega⟩ : Fin 2) = ν := by
        ext; simp [Nat.mul_comm ν.val 3, Nat.mul_add_div (by norm_num : 0 < 3), Nat.div_eq_of_lt k.isLt]
      rw [hdiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hvar_split (i j : Fin 3) :
        sqVar c32 X Y x i j =
          2 * α 0 x * g3D 0 (jet 1 X x) i j + 2 * α 1 x * g3D 1 (jet 1 X x) i j +
          ∑ m : Fin 3, (g3D 0 (jet 1 X x) i m * d1 j (V 0 m) x + g3D 0 (jet 1 X x) j m * d1 i (V 0 m) x +
            dg3D 0 m i j (jet 2 X x) * V 0 m x) +
          ∑ m : Fin 3, (g3D 1 (jet 1 X x) i m * d1 j (V 1 m) x + g3D 1 (jet 1 X x) j m * d1 i (V 1 m) x +
            dg3D 1 m i j (jet 2 X x) * V 1 m x) := by
      have hY_diff : DifferentiableAt ℝ Y x := by
        have hc : ContDiffAt ℝ ∞ (fun z => (D_3D z ^ 4)⁻¹ • N_3D z) (jet 6 X x) :=
          ((contDiff_D_3D.pow 4).contDiffAt.inv (pow_ne_zero 4 hD4_ne)).smul contDiff_N_3D.contDiffAt
        exact ((hc.comp x (jet_smooth hX.atPt 6)).clm_apply (jet_smooth hh.atPt 6)).differentiableAt (by simp)
      have hzY (ν : Fin 2) (k l : Fin 3) :
          d1 l Y x (potIdx3 ν k) = d1 l (fun y => Y y (potIdx3 ν k)) x :=
        (d1_eval_coord hY_diff l (potIdx3 ν k)).symm
      have h0 := lie_variation_formula hX 0 (hV_diff 0) (hYw_eq 0) (hYf_eq 0) i j
      have h1 := lie_variation_formula hX 1 (hV_diff 1) (hYw_eq 1) (hYf_eq 1) i j
      have hsq_eq : sqVar c32 X Y x i j =
          (2 * X x (wtIdx3 0) * Y x (wtIdx3 0) *
            (∑ k : Fin 3, d1 i X x (potIdx3 0 k) * d1 j X x (potIdx3 0 k)) +
          (X x (wtIdx3 0)) ^ 2 *
            ∑ k : Fin 3, (d1 i X x (potIdx3 0 k) * d1 j (fun y => Y y (potIdx3 0 k)) x +
              d1 j X x (potIdx3 0 k) * d1 i (fun y => Y y (potIdx3 0 k)) x)) +
          (2 * X x (wtIdx3 1) * Y x (wtIdx3 1) *
            (∑ k : Fin 3, d1 i X x (potIdx3 1 k) * d1 j X x (potIdx3 1 k)) +
          (X x (wtIdx3 1)) ^ 2 *
            ∑ k : Fin 3, (d1 i X x (potIdx3 1 k) * d1 j (fun y => Y y (potIdx3 1 k)) x +
              d1 j X x (potIdx3 1 k) * d1 i (fun y => Y y (potIdx3 1 k)) x)) := by
        simp_rw [← hzY]
        unfold sqVar wVal wVar zDeriv c32 conformalAssignment wtIdx3 potIdx3
        simp only [Fin.sum_univ_six, Fin.sum_univ_three]
        norm_num
        ring
      rw [hsq_eq, h0, h1]
      ring
    have hdW_expand (l k : Fin 3) :
        d1 l (W k) x =
          ∑ m : Fin 3, (dg3D 0 l k m (jet 2 X x) * V 0 m x + g3D 0 (jet 1 X x) k m * d1 l (V 0 m) x) +
          ∑ m : Fin 3, (dg3D 1 l k m (jet 2 X x) * V 1 m x + g3D 1 (jet 1 X x) k m * d1 l (V 1 m) x) := by
      rw [← d1_congr (hg0V0_g1V1 k) l]
      have hg_d (ν : Fin 2) (m : Fin 3) : DifferentiableAt ℝ (fun y => g3D ν (jet 1 X y) k m) x :=
        ((contDiff_g3D_entry ν k m).contDiffAt.comp x (jet_smooth hX.atPt 1)).differentiableAt (by simp)
      rw [d1_add_three (DifferentiableAt.fun_sum fun m _ => (hg_d 0 m).fun_mul (hV_diff 0 m))
        (DifferentiableAt.fun_sum fun m _ => (hg_d 1 m).fun_mul (hV_diff 1 m)) l,
        d1_sum (fun m => (hg_d 0 m).fun_mul (hV_diff 0 m)) l,
        d1_sum (fun m => (hg_d 1 m).fun_mul (hV_diff 1 m)) l]
      congr 1 <;> refine Finset.sum_congr rfl fun m _ => ?_
      · rw [d1_fun_mul (hg_d 0 m) (hV_diff 0 m) l, totalDeriv_apply l (contDiff_g3D_entry 0 k m) hX.atPt]; rfl
      · rw [d1_fun_mul (hg_d 1 m) (hV_diff 1 m) l, totalDeriv_apply l (contDiff_g3D_entry 1 k m) hX.atPt]; rfl
    have hvar_final (i j : Fin 3) :
        sqVar c32 X Y x i j =
          2 * α 0 x * g3D 0 (jet 1 X x) i j + 2 * α 1 x * g3D 1 (jet 1 X x) i j +
          (d1 i (W j) x + d1 j (W i) x) -
          ∑ m : Fin 3, gam2_3D 0 i j m (jet 2 X x) * V 0 m x -
          ∑ m : Fin 3, gam2_3D 1 i j m (jet 2 X x) * V 1 m x := by
      rw [hvar_split i j, hdW_expand i j, hdW_expand j i]
      have hcomm_g (ν : Fin 2) (m : Fin 3) :
          dg3D ν i j m (jet 2 X x) + dg3D ν j i m (jet 2 X x) - dg3D ν m i j (jet 2 X x) =
            gam2_3D ν i j m (jet 2 X x) := rfl
      simp only [← hcomm_g, Fin.sum_univ_three]
      ring
    funext i j
    have hpair_eq : ∀ s : Fin 6, sqVar c32 X Y x (pair6 s).1 (pair6 s).2 = h x (pair6 s).1 (pair6 s).2 := by
      intro s
      obtain ⟨hg1, _, _, _⟩ := hfactors x hD4_ne
      set p := (pair6 s).1
      set q := (pair6 s).2
      rw [hvar_final p q]
      have hV1_at (l : Fin 3) := (hV1_W l).self_of_nhds
      have hL0s := hL0_u5 s
      have hrs := hr_def s
      have hL0_expand : ∑ c : Fin 5, L0_3D (jet 2 X x) s c * u5 c x =
          2 * α 0 x * g3D 0 (jet 1 X x) p q + 2 * α 1 x * g3D 1 (jet 1 X x) p q +
          (∑ l : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
            gam2_3D 1 p q l (jet 2 X x) * ((detG1_at2 (jet 2 X x))⁻¹ * adjG1_at2 (jet 2 X x) l k) *
              g3D 0 (jet 1 X x) k m * V 0 m x) -
          ∑ m : Fin 3, gam2_3D 0 p q m (jet 2 X x) * V 0 m x := by
        rw [Fin.sum_univ_five]
        simp only [L0_3D, Matrix.of_apply, g3D_at2, truncate_jet]
        have hu0 : u5 0 x = 2 * α 0 x := by linarith [hα_u5.1]
        have hu1 : u5 1 x = 2 * α 1 x := by linarith [hα_u5.2]
        have hu2 : u5 2 x = (detG1_at2 (jet 2 X x))⁻¹ * V 0 0 x := by
          rw [hV0_u5 0, inv_mul_cancel_left₀ hg1]; rfl
        have hu3 : u5 3 x = (detG1_at2 (jet 2 X x))⁻¹ * V 0 1 x := by
          rw [hV0_u5 1, inv_mul_cancel_left₀ hg1]; rfl
        have hu4 : u5 4 x = (detG1_at2 (jet 2 X x))⁻¹ * V 0 2 x := by
          rw [hV0_u5 2, inv_mul_cancel_left₀ hg1]; rfl
        rw [hu0, hu1, hu2, hu3, hu4]
        simp only [Fin.sum_univ_three]
        field_simp [hg1]
        ring
      have hV1_sum : ∑ m : Fin 3, gam2_3D 1 p q m (jet 2 X x) * V 1 m x =
          (∑ m : Fin 3, ∑ k : Fin 3, gam2_3D 1 p q m (jet 2 X x) *
            ((detG1_at2 (jet 2 X x))⁻¹ * adjG1_at2 (jet 2 X x) m k) * W k x) -
          (∑ l : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
            gam2_3D 1 p q l (jet 2 X x) * ((detG1_at2 (jet 2 X x))⁻¹ * adjG1_at2 (jet 2 X x) l k) *
              g3D 0 (jet 1 X x) k m * V 0 m x) := by
        simp_rw [hV1_at]
        simp only [g3D_at2, truncate_jet, Fin.sum_univ_three]
        ring
      rw [hV1_sum]
      linarith [hL0s, hrs, hL0_expand]
    have hhs := hval.self_of_nhds
    have hvs := sqVar_symm c32 X Y x
    fin_cases i <;> fin_cases j
    · exact hpair_eq 0
    · exact hpair_eq 1
    · exact hpair_eq 2
    · exact (hvs 1 0).trans ((hpair_eq 1).trans (hhs 0 1))
    · exact hpair_eq 3
    · exact hpair_eq 4
    · exact (hvs 2 0).trans ((hpair_eq 2).trans (hhs 0 2))
    · exact (hvs 2 1).trans ((hpair_eq 4).trans (hhs 1 2))
    · exact hpair_eq 5

end ThreeDimRightInverse

end ConformalDecomposition
end
