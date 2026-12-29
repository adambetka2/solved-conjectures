module

public import ConformalDecomposition.OrderZeroFree
public import WeightedPullbacks.CubicJet
public import Gromov.Selection

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set Metric Matrix Module LinearMap
open Gromov Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.MongeAmpere
open Wave3.Pullbacks Wave3.Pullbacks.Frame

namespace ConformalDecomposition

section FlatPoly

variable {n a d : ℕ}

def flatPoly (a : ℕ) (U : Columns n d) (B : Shape n d) (R_inv : Vec n →ₗ[ℝ] Vec d)
    (x : R n) : R (a + d) :=
  Fin.addCases
    (fun _ => (1 : ℝ))
    (fun r =>
      ∑ i : Fin n, U r i * x i +
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, B (slotOf i j) r * x i * x j +
      (1 / 6 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        R_inv (compensate B i j k) r * x i * x j * x k)

lemma flatPoly_weight (U : Columns n d) (B : Shape n d) (R_inv : Vec n →ₗ[ℝ] Vec d)
    (x : R n) (i : Fin a) :
    flatPoly a U B R_inv x (Fin.castAdd d i) = 1 := by
  simp [flatPoly]

lemma flatPoly_potential (U : Columns n d) (B : Shape n d) (R_inv : Vec n →ₗ[ℝ] Vec d)
    (x : R n) (r : Fin d) :
    flatPoly a U B R_inv x (Fin.natAdd a r) =
      ∑ i : Fin n, U r i * x i +
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, B (slotOf i j) r * x i * x j +
      (1 / 6 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        R_inv (compensate B i j k) r * x i * x j * x k := by
  simp [flatPoly]

lemma flatPoly_zero_potential (U : Columns n d) (B : Shape n d) (R_inv : Vec n →ₗ[ℝ] Vec d)
    (r : Fin d) : flatPoly a U B R_inv 0 (Fin.natAdd a r) = 0 := by
  simp [flatPoly_potential]

lemma contDiff_flatPoly (U : Columns n d) (B : Shape n d) (R_inv : Vec n →ₗ[ℝ] Vec d) :
    ContDiff ℝ ∞ (flatPoly a U B R_inv) := by
  refine contDiff_pi.mpr fun idx => ?_
  refine Fin.addCases (fun i => ?_) (fun r => ?_) idx
  · have h1 : (fun x : R n => flatPoly a U B R_inv x (Fin.castAdd d i)) = fun _ => 1 :=
      funext fun x => flatPoly_weight U B R_inv x i
    rw [h1]; exact contDiff_const
  · have h1 : (fun x : R n => flatPoly a U B R_inv x (Fin.natAdd a r)) = fun x =>
        ∑ i : Fin n, U r i * x i +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, B (slotOf i j) r * x i * x j +
        (1 / 6 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          R_inv (compensate B i j k) r * x i * x j * x k :=
      funext fun x => flatPoly_potential U B R_inv x r
    rw [h1]
    have hx (i : Fin n) : ContDiff ℝ ∞ (fun x : R n => x i) := contDiff_apply ℝ ℝ i
    refine ((ContDiff.sum fun i _ => contDiff_const.mul (hx i)).add
      (contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
        (contDiff_const.mul (hx i)).mul (hx j)))).add
      (contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun k _ =>
        ((contDiff_const.mul (hx i)).mul (hx j)).mul (hx k)))

lemma compensate_symm12 {B : Shape n d} (i j k : Fin n) :
    compensate B i j k = compensate B j i k := by
  funext l; simp [compensate, slot_comm i j]

lemma compensate_symm13 {B : Shape n d} {Q : Submodule ℝ (Vec d)} (hB : Gauss Q B) (i j k : Fin n) :
    compensate B i j k = compensate B k j i :=
  exchange hB i j k

lemma compensate_symm23 {B : Shape n d} {Q : Submodule ℝ (Vec d)} (hB : Gauss Q B) (i j k : Fin n) :
    compensate B i j k = compensate B i k j := by
  rw [compensate_symm12 i j k, compensate_symm13 hB j i k, compensate_symm12 k i j]

lemma d1_coord_fn (i p : Fin n) (x : R n) :
    d1 p (fun y : R n => y i) x = if i = p then 1 else 0 := by
  unfold d1
  have h1 : fderiv ℝ (fun y : R n => y i) x = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).fderiv
  rw [h1]
  simp only [ContinuousLinearMap.proj_apply, basisVector, Pi.single_apply]
  by_cases h : i = p <;> simp [h, eq_comm]

lemma zDeriv_flatPoly {U : Columns n d} {B : Shape n d} {R_inv : Vec n →ₗ[ℝ] Vec d}
    (hB : Gauss (project U).ker B) (r : Fin d) (p : Fin n) (x : R n) :
    zDeriv (flatPoly a U B R_inv) r p x =
      U r p + ∑ i : Fin n, B (slotOf p i) r * x i +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, R_inv (compensate B p i j) r * x i * x j := by
  have hsm := contDiff_flatPoly (a := a) U B R_inv
  unfold zDeriv
  rw [← d1_eval_coord (hsm.differentiable (by simp) x) p (Fin.natAdd a r)]
  have hfn : (fun y : R n => flatPoly a U B R_inv y (Fin.natAdd a r)) =
      (fun y => ∑ i : Fin n, U r i * y i) +
      (fun y => (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, B (slotOf i j) r * y i * y j) +
      (fun y => (1 / 6 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        R_inv (compensate B i j k) r * y i * y j * y k) :=
    funext fun y => flatPoly_potential U B R_inv y r
  rw [hfn]
  have hx (i : Fin n) : DifferentiableAt ℝ (fun y : R n => y i) x :=
    (contDiff_apply ℝ ℝ i).differentiable (by simp) x
  have hd1 : DifferentiableAt ℝ (fun y : R n => ∑ i : Fin n, U r i * y i) x :=
    DifferentiableAt.fun_sum fun i _ => (differentiableAt_const _).mul (hx i)
  have hd2 : DifferentiableAt ℝ (fun y : R n => (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      B (slotOf i j) r * y i * y j) x :=
    (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun i _ =>
      DifferentiableAt.fun_sum fun j _ => ((differentiableAt_const _).mul (hx i)).mul (hx j))
  have hd3 : DifferentiableAt ℝ (fun y : R n => (1 / 6 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      R_inv (compensate B i j k) r * y i * y j * y k) x :=
    (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun i _ =>
      DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun k _ =>
        (((differentiableAt_const _).mul (hx i)).mul (hx j)).mul (hx k))
  rw [d1_add (hd1.add hd2) hd3 p, d1_add hd1 hd2 p]
  have hL1 : d1 p (fun y : R n => ∑ i : Fin n, U r i * y i) x = U r p := by
    rw [d1_sum (fun i => (differentiableAt_const _).mul (hx i)) p]
    have hterm (i : Fin n) : d1 p (fun y : R n => U r i * y i) x = if i = p then U r i else 0 := by
      rw [d1_fun_mul (differentiableAt_const _) (hx i) p, d1_const, zero_mul, zero_add, d1_coord_fn]
      split_ifs <;> ring
    simp_rw [hterm]
    simp
  have hL2 : d1 p (fun y : R n => (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      B (slotOf i j) r * y i * y j) x = ∑ i : Fin n, B (slotOf p i) r * x i := by
    rw [d1_fun_mul (differentiableAt_const _)
      (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        ((differentiableAt_const _).mul (hx i)).mul (hx j)) p,
      d1_const, zero_mul, zero_add,
      d1_sum (fun i => DifferentiableAt.fun_sum fun j _ => ((differentiableAt_const _).mul (hx i)).mul (hx j)) p]
    have hinner (i : Fin n) :
        d1 p (fun y : R n => ∑ j : Fin n, B (slotOf i j) r * y i * y j) x =
        (if i = p then ∑ j : Fin n, B (slotOf p j) r * x j else 0) + B (slotOf i p) r * x i := by
      rw [d1_sum (fun j => ((differentiableAt_const _).mul (hx i)).mul (hx j)) p]
      have hterm (j : Fin n) :
          d1 p (fun y : R n => B (slotOf i j) r * y i * y j) x =
          (if i = p then B (slotOf p j) r * x j else 0) +
          (if j = p then B (slotOf i p) r * x i else 0) := by
        rw [d1_fun_mul ((differentiableAt_const _).mul (hx i)) (hx j) p,
          d1_fun_mul (differentiableAt_const _) (hx i) p, d1_const, zero_mul, zero_add,
          d1_coord_fn, d1_coord_fn]
        by_cases hi : i = p <;> by_cases hj : j = p <;> subst_vars <;> simp <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · by_cases hi : i = p <;> simp [hi]
      · simp
    simp_rw [hinner, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcomm : ∑ i : Fin n, B (slotOf i p) r * x i = ∑ i : Fin n, B (slotOf p i) r * x i :=
      Finset.sum_congr rfl fun i _ => by rw [slot_comm i p]
    rw [hcomm]
    ring
  have hL3 : d1 p (fun y : R n => (1 / 6 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      R_inv (compensate B i j k) r * y i * y j * y k) x =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, R_inv (compensate B p i j) r * x i * x j := by
    rw [d1_fun_mul (differentiableAt_const _)
      (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        DifferentiableAt.fun_sum fun k _ => (((differentiableAt_const _).mul (hx i)).mul (hx j)).mul (hx k)) p,
      d1_const, zero_mul, zero_add,
      d1_sum (fun i => DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun k _ =>
        (((differentiableAt_const _).mul (hx i)).mul (hx j)).mul (hx k)) p]
    have hterm (i j k : Fin n) :
        d1 p (fun y : R n => R_inv (compensate B i j k) r * y i * y j * y k) x =
        (if i = p then R_inv (compensate B p j k) r * x j * x k else 0) +
        (if j = p then R_inv (compensate B i p k) r * x i * x k else 0) +
        (if k = p then R_inv (compensate B i j p) r * x i * x j else 0) := by
      rw [d1_fun_mul (((differentiableAt_const _).mul (hx i)).mul (hx j)) (hx k) p,
        d1_fun_mul ((differentiableAt_const _).mul (hx i)) (hx j) p,
        d1_fun_mul (differentiableAt_const _) (hx i) p,
        d1_const, zero_mul, zero_add, d1_coord_fn, d1_coord_fn, d1_coord_fn]
      by_cases hi : i = p <;> by_cases hj : j = p <;> by_cases hk : k = p <;>
        subst_vars <;> simp <;> ring
    have hsum1 (i : Fin n) :
        d1 p (fun y : R n => ∑ j : Fin n, ∑ k : Fin n,
          R_inv (compensate B i j k) r * y i * y j * y k) x =
        (if i = p then ∑ j : Fin n, ∑ k : Fin n, R_inv (compensate B p j k) r * x j * x k else 0) +
        ∑ k : Fin n, R_inv (compensate B i p k) r * x i * x k +
        ∑ j : Fin n, R_inv (compensate B i j p) r * x i * x j := by
      rw [d1_sum (fun j => DifferentiableAt.fun_sum fun k _ =>
        (((differentiableAt_const _).mul (hx i)).mul (hx j)).mul (hx k)) p]
      have hsum2 (j : Fin n) :
          d1 p (fun y : R n => ∑ k : Fin n, R_inv (compensate B i j k) r * y i * y j * y k) x =
          (if i = p then ∑ k : Fin n, R_inv (compensate B p j k) r * x j * x k else 0) +
          (if j = p then ∑ k : Fin n, R_inv (compensate B i p k) r * x i * x k else 0) +
          R_inv (compensate B i j p) r * x i * x j := by
        rw [d1_sum (fun k => (((differentiableAt_const _).mul (hx i)).mul (hx j)).mul (hx k)) p]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · by_cases hi : i = p <;> simp [hi]
          · by_cases hj : j = p <;> simp [hj]
        · simp
      simp_rw [hsum2, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · by_cases hi : i = p <;> simp [hi]
        · simp
    simp_rw [hsum1, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : ∑ i : Fin n, ∑ k : Fin n, R_inv (compensate B i p k) r * x i * x k =
        ∑ i : Fin n, ∑ j : Fin n, R_inv (compensate B p i j) r * x i * x j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [compensate_symm12 i p j]
    have h3 : ∑ i : Fin n, ∑ j : Fin n, R_inv (compensate B i j p) r * x i * x j =
        ∑ i : Fin n, ∑ j : Fin n, R_inv (compensate B p i j) r * x i * x j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [compensate_symm13 hB i j p, compensate_symm23 hB p j i]
    rw [h2, h3]
    ring
  rw [hL1, hL2, hL3]

lemma jet2_flatPoly_potential {U : Columns n d} {B : Shape n d} {R_inv : Vec n →ₗ[ℝ] Vec d}
    (hB : Gauss (project U).ker B) (r : Fin d) (p q : Fin n) :
    jet2 (jet 2 (flatPoly a U B R_inv) 0) p q (Fin.natAdd a r) = B (slotOf p q) r := by
  have hsm := contDiff_flatPoly (a := a) U B R_inv
  rw [jet2_apply hsm.contDiffAt, ← d1_eval_coord ((reg_d1 (Reg.of_global hsm) q).atPt.differentiableAt (by simp)) p (Fin.natAdd a r)]
  have hfn : (fun y : R n => d1 q (flatPoly a U B R_inv) y (Fin.natAdd a r)) =
      fun y => U r q + ∑ i : Fin n, B (slotOf q i) r * y i +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, R_inv (compensate B q i j) r * y i * y j :=
    funext fun y => zDeriv_flatPoly hB r q y
  rw [hfn]
  have hx (i : Fin n) : DifferentiableAt ℝ (fun y : R n => y i) 0 :=
    (contDiff_apply ℝ ℝ i).differentiable (by simp) 0
  have hd1 : DifferentiableAt ℝ (fun y : R n => U r q + ∑ i : Fin n, B (slotOf q i) r * y i) 0 :=
    (differentiableAt_const _).add (DifferentiableAt.fun_sum fun i _ => (differentiableAt_const _).mul (hx i))
  have hd2 : DifferentiableAt ℝ (fun y : R n => (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      R_inv (compensate B q i j) r * y i * y j) 0 :=
    (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun i _ =>
      DifferentiableAt.fun_sum fun j _ => ((differentiableAt_const _).mul (hx i)).mul (hx j))
  rw [d1_add hd1 hd2 p, d1_add (differentiableAt_const _)
    (DifferentiableAt.fun_sum fun i _ => (differentiableAt_const _).mul (hx i)) p, d1_const, zero_add]
  have hL : d1 p (fun y : R n => ∑ i : Fin n, B (slotOf q i) r * y i) 0 = B (slotOf p q) r := by
    rw [d1_sum (fun i => (differentiableAt_const _).mul (hx i)) p]
    have hterm (i : Fin n) : d1 p (fun y : R n => B (slotOf q i) r * y i) 0 =
        if i = p then B (slotOf q i) r else 0 := by
      rw [d1_fun_mul (differentiableAt_const _) (hx i) p, d1_const, zero_mul, zero_add, d1_coord_fn]
      split_ifs <;> ring
    simp_rw [hterm]
    simp [slot_comm q p]
  have hQ : d1 p (fun y : R n => (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      R_inv (compensate B q i j) r * y i * y j) 0 = 0 := by
    rw [d1_fun_mul (differentiableAt_const _)
      (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        ((differentiableAt_const _).mul (hx i)).mul (hx j)) p,
      d1_const, zero_mul, zero_add,
      d1_sum (fun i => DifferentiableAt.fun_sum fun j _ =>
        ((differentiableAt_const _).mul (hx i)).mul (hx j)) p]
    have hzero (i : Fin n) : d1 p (fun y : R n => ∑ j : Fin n, R_inv (compensate B q i j) r * y i * y j) 0 = 0 := by
      rw [d1_sum (fun j => ((differentiableAt_const _).mul (hx i)).mul (hx j)) p]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [d1_fun_mul ((differentiableAt_const _).mul (hx i)) (hx j) p,
        d1_fun_mul (differentiableAt_const _) (hx i) p]
      simp
    simp_rw [hzero]
    simp
  rw [hL, hQ, add_zero]

lemma coord_vanish1 (i : Fin n) : ∀ l < 1, iteratedFDeriv ℝ l (fun y : R n => y i) 0 = 0 := by
  intro l hl
  have hl0 : l = 0 := by omega
  subst hl0
  ext v
  simp [iteratedFDeriv_zero_apply]

lemma flatPoly_vanish_two (c : Assignment a d) {U : Columns n d} {B : Shape n d}
    {R_inv : Vec n →ₗ[ℝ] Vec d}
    (hB : Gauss (project U).ker B) (hR : ∀ v : Vec n, project U (R_inv v) = v) :
    ∀ l < 3, iteratedFDeriv ℝ l (fun y : R n => (fun i j => normalMatrix U i j) - sqPhi c (flatPoly a U B R_inv) y) 0 = 0 := by
  have hsm := contDiff_flatPoly (a := a) U B R_inv
  have herr_sm : ContDiff ℝ ∞ (fun y : R n => (fun i j => normalMatrix U i j) - sqPhi c (flatPoly a U B R_inv) y) :=
    contDiff_const.sub (contDiff_iff_contDiffAt.mpr fun y => ((sqOp c).reg_phi (Reg.of_global hsm)).atPt)
  refine iteratedFDeriv_pi_vanish herr_sm.contDiffAt fun p => ?_
  refine iteratedFDeriv_pi_vanish ((contDiff_apply ℝ _ p).comp herr_sm).contDiffAt fun q => ?_
  have hdiff_eq : (fun y : R n => normalMatrix U p q - sqPhi c (flatPoly a U B R_inv) y p q) =
      fun y : R n =>
        -(∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          ((1 / 2 : ℝ) * (∑ r : Fin d, B (slotOf p i) r * R_inv (compensate B q j k) r +
             ∑ r : Fin d, R_inv (compensate B p j k) r * B (slotOf q i) r)) * (y i * (y j * y k))) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
          ((1 / 4 : ℝ) * ∑ r : Fin d, R_inv (compensate B p i j) r * R_inv (compensate B q k m) r) *
            (y i * (y j * (y k * y m)))) := by
    funext y
    have hw (r : Fin d) : wVal c (flatPoly a U B R_inv) r y = 1 := by
      unfold wVal; cases c r <;> simp [flatPoly_weight]
    have hnorm : normalMatrix U p q = ∑ r : Fin d, U r p * U r q := by
      simp [normalMatrix, baseMetric, Finset.sum_apply, square_slot]
    have hlin (t : Fin n) (s : Fin n) : ∑ r : Fin d, U r t * B (slotOf s t) r = 0 := by
      have h0 := congrFun (hB.normal (slotOf s t)) t
      simpa [project] using h0
    have hlin' (t s i : Fin n) : ∑ r : Fin d, U r t * B (slotOf s i) r = 0 := by
      have h0 := congrFun (hB.normal (slotOf s i)) t
      simpa [project] using h0
    have hquad (i j : Fin n) :
        (1 / 2 : ℝ) * (∑ r : Fin d, U r p * R_inv (compensate B q i j) r) +
        (1 / 2 : ℝ) * (∑ r : Fin d, R_inv (compensate B p i j) r * U r q) +
        (∑ r : Fin d, B (slotOf p i) r * B (slotOf q j) r) = 0 := by
      have hp1 : ∑ r : Fin d, U r p * R_inv (compensate B q i j) r =
          compensate B q i j p := by
        simpa [project] using congrFun (hR (compensate B q i j)) p
      have hq1 : ∑ r : Fin d, R_inv (compensate B p i j) r * U r q =
          compensate B p i j q := by
        have h1 := congrFun (hR (compensate B p i j)) q
        simpa [project, mul_comm] using h1
      rw [hp1, hq1]
      simp only [compensate, dotProduct]
      have hcomm1 : B (slotOf q i) ⬝ᵥ B (slotOf j p) = B (slotOf p i) ⬝ᵥ B (slotOf q j) := by
        rw [dotProduct_comm, slot_comm j p, hB.commute p j q i, slot_comm p q, slot_comm j i,
          hB.commute q p i j, slot_comm q i, slot_comm p j, dotProduct_comm]
      have hcomm2 : B (slotOf p i) ⬝ᵥ B (slotOf j q) = B (slotOf p i) ⬝ᵥ B (slotOf q j) := by
        rw [slot_comm j q]
      change (1 / 2 : ℝ) * -(B (slotOf q i) ⬝ᵥ B (slotOf j p)) +
        (1 / 2 : ℝ) * -(B (slotOf p i) ⬝ᵥ B (slotOf j q)) +
        (B (slotOf p i) ⬝ᵥ B (slotOf q j)) = 0
      rw [hcomm1, hcomm2]
      ring
    unfold sqPhi
    simp_rw [hw, one_mul, zDeriv_flatPoly hB]
    have hexp : ∑ r : Fin d,
        (U r p + ∑ i : Fin n, B (slotOf p i) r * y i +
          (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, R_inv (compensate B p i j) r * y i * y j) *
        (U r q + ∑ i : Fin n, B (slotOf q i) r * y i +
          (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, R_inv (compensate B q i j) r * y i * y j) =
        (∑ r : Fin d, U r p * U r q) +
        (∑ i : Fin n, (∑ r : Fin d, U r p * B (slotOf q i) r) * y i) +
        (∑ i : Fin n, (∑ r : Fin d, U r q * B (slotOf p i) r) * y i) +
        (∑ i : Fin n, ∑ j : Fin n,
          ((1 / 2 : ℝ) * (∑ r : Fin d, U r p * R_inv (compensate B q i j) r) +
           (1 / 2 : ℝ) * (∑ r : Fin d, R_inv (compensate B p i j) r * U r q) +
           (∑ r : Fin d, B (slotOf p i) r * B (slotOf q j) r)) * (y i * y j)) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          ((1 / 2 : ℝ) * (∑ r : Fin d, B (slotOf p i) r * R_inv (compensate B q j k) r +
             ∑ r : Fin d, R_inv (compensate B p j k) r * B (slotOf q i) r)) * (y i * (y j * y k))) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
          ((1 / 4 : ℝ) * ∑ r : Fin d, R_inv (compensate B p i j) r * R_inv (compensate B q k m) r) *
            (y i * (y j * (y k * y m)))) := by
      simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
      have s1 : ∑ r : Fin d, U r p * ∑ i : Fin n, B (slotOf q i) r * y i =
          ∑ i : Fin n, (∑ r : Fin d, U r p * B (slotOf q i) r) * y i := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring
      have s2 : ∑ r : Fin d, (∑ i : Fin n, B (slotOf p i) r * y i) * U r q =
          ∑ i : Fin n, (∑ r : Fin d, U r q * B (slotOf p i) r) * y i := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring
      have s3 : ∑ r : Fin d, U r p * ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, R_inv (compensate B q i j) r * y i * y j) =
          ∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (∑ r : Fin d, U r p * R_inv (compensate B q i j) r) * (y i * y j) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring
      have s4 : ∑ r : Fin d, ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, R_inv (compensate B p i j) r * y i * y j) * U r q =
          ∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (∑ r : Fin d, R_inv (compensate B p i j) r * U r q) * (y i * y j) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring
      have s5 : ∑ r : Fin d, (∑ i : Fin n, B (slotOf p i) r * y i) * (∑ j : Fin n, B (slotOf q j) r * y j) =
          ∑ i : Fin n, ∑ j : Fin n, (∑ r : Fin d, B (slotOf p i) r * B (slotOf q j) r) * (y i * y j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring
      have s6 : ∑ r : Fin d, (∑ i : Fin n, B (slotOf p i) r * y i) *
          ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n, R_inv (compensate B q j k) r * y j * y k) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (1 / 2 : ℝ) * (∑ r : Fin d, B (slotOf p i) r * R_inv (compensate B q j k) r) * (y i * (y j * y k)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring
      have s7 : ∑ r : Fin d, ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n, R_inv (compensate B p j k) r * y j * y k) *
          (∑ i : Fin n, B (slotOf q i) r * y i) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (1 / 2 : ℝ) * (∑ r : Fin d, R_inv (compensate B p j k) r * B (slotOf q i) r) * (y i * (y j * y k)) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        calc
          ∑ r : Fin d, ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n,
              1 / 2 * (R_inv (compensate B p j k) r * y j * y k) * (B (slotOf q i) r * y i)
              = ∑ r : Fin d, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
                  1 / 2 * (R_inv (compensate B p j k) r * B (slotOf q i) r) * (y i * (y j * y k)) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.sum_comm]
                conv_lhs =>
                  arg 2; ext k
                  rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
                (1 / 2 : ℝ) * (∑ r : Fin d, R_inv (compensate B p j k) r * B (slotOf q i) r) * (y i * (y j * y k)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun r _ => by ring
      have s8 : ∑ r : Fin d,
          ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, R_inv (compensate B p i j) r * y i * y j) *
          ((1 / 2 : ℝ) * ∑ k : Fin n, ∑ m : Fin n, R_inv (compensate B q k m) r * y k * y m) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
            (1 / 4 : ℝ) * (∑ r : Fin d, R_inv (compensate B p i j) r * R_inv (compensate B q k m) r) *
              (y i * (y j * (y k * y m))) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [s1, s2, s3, s4, s5, s6, s7, s8]
      have hcomb2 :
          (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (∑ r : Fin d, U r p * R_inv (compensate B q i j) r) * (y i * y j)) +
          (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (∑ r : Fin d, R_inv (compensate B p i j) r * U r q) * (y i * y j)) +
          (∑ i : Fin n, ∑ j : Fin n, (∑ r : Fin d, B (slotOf p i) r * B (slotOf q j) r) * (y i * y j)) =
          ∑ i : Fin n, ∑ j : Fin n,
            ((1 / 2 : ℝ) * (∑ r : Fin d, U r p * R_inv (compensate B q i j) r) +
             (1 / 2 : ℝ) * (∑ r : Fin d, R_inv (compensate B p i j) r * U r q) +
             (∑ r : Fin d, B (slotOf p i) r * B (slotOf q j) r)) * (y i * y j) := by
        simp_rw [← Finset.sum_add_distrib, ← add_mul]
      have hcomb3 :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (1 / 2 : ℝ) * (∑ r : Fin d, B (slotOf p i) r * R_inv (compensate B q j k) r) * (y i * (y j * y k))) +
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (1 / 2 : ℝ) * (∑ r : Fin d, R_inv (compensate B p j k) r * B (slotOf q i) r) * (y i * (y j * y k))) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (1 / 2 : ℝ) * (∑ r : Fin d, B (slotOf p i) r * R_inv (compensate B q j k) r +
              ∑ r : Fin d, R_inv (compensate B p j k) r * B (slotOf q i) r) * (y i * (y j * y k)) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      linarith [hcomb2, hcomb3]
    rw [hexp, hnorm]
    simp_rw [hlin', hquad, zero_mul, Finset.sum_const_zero]
    ring
  change ∀ l < 3, iteratedFDeriv ℝ l (fun y : R n => normalMatrix U p q - sqPhi c (flatPoly a U B R_inv) y p q) 0 = 0
  rw [hdiff_eq]
  have hx (i : Fin n) : ContDiffAt ℝ ∞ (fun y : R n => y i) 0 := (contDiff_apply ℝ ℝ i).contDiffAt
  have hvan3 (i j k : Fin n) (c₀ : ℝ) :
      ∀ l < 3, iteratedFDeriv ℝ l (fun y : R n => c₀ * (y i * (y j * y k))) 0 = 0 := by
    have hjk := iteratedFDeriv_mul_vanish (hx j) (hx k) (coord_vanish1 j) (coord_vanish1 k)
    have hijk := iteratedFDeriv_mul_vanish (hx i) ((hx j).mul (hx k)) (coord_vanish1 i) hjk
    exact iteratedFDeriv_mul_vanish (p := 0) (q := 3) contDiffAt_const ((hx i).mul ((hx j).mul (hx k)))
      (fun _ h => absurd h (Nat.not_lt_zero _)) hijk
  have hvan4 (i j k m : Fin n) (c₀ : ℝ) :
      ∀ l < 3, iteratedFDeriv ℝ l (fun y : R n => c₀ * (y i * (y j * (y k * y m)))) 0 = 0 := by
    intro l hl
    have hkm := iteratedFDeriv_mul_vanish (hx k) (hx m) (coord_vanish1 k) (coord_vanish1 m)
    have hjkm := iteratedFDeriv_mul_vanish (hx j) ((hx k).mul (hx m)) (coord_vanish1 j) hkm
    have hijkm := iteratedFDeriv_mul_vanish (hx i) ((hx j).mul ((hx k).mul (hx m))) (coord_vanish1 i) hjkm
    exact iteratedFDeriv_mul_vanish (p := 0) (q := 4) contDiffAt_const
      ((hx i).mul ((hx j).mul ((hx k).mul (hx m))))
      (fun _ h => absurd h (Nat.not_lt_zero _)) hijkm l (by omega)
  have hS3 : ContDiffAt ℝ ∞ (fun y : R n =>
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ((1 / 2 : ℝ) * (∑ r : Fin d, B (slotOf p i) r * R_inv (compensate B q j k) r +
           ∑ r : Fin d, R_inv (compensate B p j k) r * B (slotOf q i) r)) * (y i * (y j * y k))) 0 :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
      contDiffAt_const.mul ((hx i).mul ((hx j).mul (hx k)))
  have hS4 : ContDiffAt ℝ ∞ (fun y : R n =>
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
        ((1 / 4 : ℝ) * ∑ r : Fin d, R_inv (compensate B p i j) r * R_inv (compensate B q k m) r) *
          (y i * (y j * (y k * y m)))) 0 :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
      ContDiffAt.sum fun m _ => contDiffAt_const.mul ((hx i).mul ((hx j).mul ((hx k).mul (hx m))))
  have hV3 : ∀ l < 3, iteratedFDeriv ℝ l (fun y : R n =>
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ((1 / 2 : ℝ) * (∑ r : Fin d, B (slotOf p i) r * R_inv (compensate B q j k) r +
           ∑ r : Fin d, R_inv (compensate B p j k) r * B (slotOf q i) r)) * (y i * (y j * y k))) 0 = 0 :=
    iteratedFDeriv_sum_vanish Finset.univ
      (fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
        contDiffAt_const.mul ((hx i).mul ((hx j).mul (hx k))))
      fun i _ => iteratedFDeriv_sum_vanish Finset.univ
        (fun j _ => ContDiffAt.sum fun k _ =>
          contDiffAt_const.mul ((hx i).mul ((hx j).mul (hx k))))
        fun j _ => iteratedFDeriv_sum_vanish Finset.univ
          (fun k _ => contDiffAt_const.mul ((hx i).mul ((hx j).mul (hx k))))
          fun k _ => hvan3 i j k _
  have hV4 : ∀ l < 3, iteratedFDeriv ℝ l (fun y : R n =>
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
        ((1 / 4 : ℝ) * ∑ r : Fin d, R_inv (compensate B p i j) r * R_inv (compensate B q k m) r) *
          (y i * (y j * (y k * y m)))) 0 = 0 :=
    iteratedFDeriv_sum_vanish Finset.univ
      (fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => ContDiffAt.sum fun m _ =>
        contDiffAt_const.mul ((hx i).mul ((hx j).mul ((hx k).mul (hx m)))))
      fun i _ => iteratedFDeriv_sum_vanish Finset.univ
        (fun j _ => ContDiffAt.sum fun k _ => ContDiffAt.sum fun m _ =>
          contDiffAt_const.mul ((hx i).mul ((hx j).mul ((hx k).mul (hx m)))))
        fun j _ => iteratedFDeriv_sum_vanish Finset.univ
          (fun k _ => ContDiffAt.sum fun m _ =>
            contDiffAt_const.mul ((hx i).mul ((hx j).mul ((hx k).mul (hx m)))))
          fun k _ => iteratedFDeriv_sum_vanish Finset.univ
            (fun m _ => contDiffAt_const.mul ((hx i).mul ((hx j).mul ((hx k).mul (hx m)))))
            fun m _ => hvan4 i j k m _
  intro l hl
  have hsub : (fun y : R n =>
      -(∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ((1 / 2 : ℝ) * (∑ r : Fin d, B (slotOf p i) r * R_inv (compensate B q j k) r +
           ∑ r : Fin d, R_inv (compensate B p j k) r * B (slotOf q i) r)) * (y i * (y j * y k))) -
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
        ((1 / 4 : ℝ) * ∑ r : Fin d, R_inv (compensate B p i j) r * R_inv (compensate B q k m) r) *
          (y i * (y j * (y k * y m))))) =
      -(fun y : R n => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ((1 / 2 : ℝ) * (∑ r : Fin d, B (slotOf p i) r * R_inv (compensate B q j k) r +
           ∑ r : Fin d, R_inv (compensate B p j k) r * B (slotOf q i) r)) * (y i * (y j * y k))) -
      (fun y : R n => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
        ((1 / 4 : ℝ) * ∑ r : Fin d, R_inv (compensate B p i j) r * R_inv (compensate B q k m) r) *
          (y i * (y j * (y k * y m)))) := rfl
  rw [hsub, iteratedFDeriv_sub_apply (hS3.neg.of_le (by simp)) (hS4.of_le (by simp)),
    iteratedFDeriv_neg_apply, hV3 l hl, hV4 l hl, neg_zero, sub_zero]

end FlatPoly

section OrderZeroFrames

variable {n a d : ℕ}

def weightMap (c : Assignment a d) (U : Columns n d) : Vec a →ₗ[ℝ] Form n where
  toFun w t := ∑ r : Fin d, coeff w (c r) * square (U r) t
  map_add' w₁ w₂ := by
    funext t
    have hc (r : Fin d) : coeff (w₁ + w₂) (c r) = coeff w₁ (c r) + coeff w₂ (c r) := by
      cases c r <;> simp [coeff]
    simp only [Pi.add_apply, hc, add_mul, Finset.sum_add_distrib]
  map_smul' s w := by
    funext t
    have hc (r : Fin d) : coeff (s • w) (c r) = s * coeff w (c r) := by
      cases c r <;> simp [coeff]
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, hc, Finset.mul_sum, mul_assoc]

lemma weightMap_single (c : Assignment a d) (U : Columns n d) (i : Fin a) (r : Fin d)
    (hr : c r = some i) (h : ∀ s, s ≠ r → c s = some i → U s = 0) :
    square (U r) ∈ (weightMap c U).range := by
  refine ⟨fun j => if i = j then 1 else 0, ?_⟩
  funext t
  change ∑ s : Fin d, coeff (fun j => if i = j then (1 : ℝ) else 0) (c s) * square (U s) t = square (U r) t
  rw [Finset.sum_eq_single r]
  · simp [coeff, hr]
  · intro s _ hsr
    cases hs : c s with
    | none => simp [coeff]
    | some j =>
      by_cases hj : i = j
      · subst j
        rw [h s hsr hs]
        simp [square]
      · simp [coeff, hj]
  · simp

lemma weightMap_fresh (c : Assignment a d) (U : Columns n d) (i : Fin a) (r : Fin d)
    (hr : c r = some i) (h : ∀ s, c s = some i → U s = 0) (u : Vec n) :
    (weightMap c U).range ≤ (weightMap c (Function.update U r u)).range := by
  rintro _ ⟨w, rfl⟩
  refine ⟨Function.update w i 0, ?_⟩
  funext t
  change ∑ s : Fin d, coeff (Function.update w i 0) (c s) * square (Function.update U r u s) t =
    ∑ s : Fin d, coeff w (c s) * square (U s) t
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s = r
  · subst s
    simp [hr, h r hr, coeff, square]
  rw [Function.update_of_ne hs]
  cases hcs : c s with
  | none => rfl
  | some j =>
    by_cases hj : j = i
    · subst j
      simp [h s hcs, square]
    · simp [coeff, hj]

lemma weightMap_rank (c : Assignment a d) (hc : Used c) (m : ℕ) (hm : m ≤ a) :
    ∃ U : Columns n d,
      (∀ r i, c r = some i → m ≤ i.val → U r = 0) ∧
      min m (symDim n 2) ≤ finrank ℝ (weightMap c U).range := by
  induction m with
  | zero => exact ⟨0, fun _ _ _ _ => rfl, by simp⟩
  | succ m ih =>
    obtain ⟨U, hu, hU⟩ := ih (by omega)
    by_cases ha : symDim n 2 ≤ finrank ℝ (weightMap c U).range
    · exact ⟨U, fun r i hi h => hu r i hi (by omega), le_trans (min_le_right _ _) ha⟩
    obtain ⟨u, hout⟩ := square_outside (weightMap c U).range (by omega)
    let i : Fin a := ⟨m, hm⟩
    obtain ⟨r, hr⟩ := hc i
    have h (s : Fin d) (hs : c s = some i) := hu s i hs le_rfl
    let V := Function.update U r u
    have hv : square u ∈ (weightMap c V).range := by
      have hh := weightMap_single c V i r hr (fun s hs he => by simpa [V, hs] using h s he)
      simpa [V] using hh
    have hlt : (weightMap c U).range < (weightMap c V).range :=
      lt_of_le_not_ge (weightMap_fresh c U i r hr h u) (fun hback => hout (hback hv))
    have hrank := Submodule.finrank_lt_finrank_of_lt hlt
    refine ⟨V, ?_, by omega⟩
    intro s j hj hle
    have hs : s ≠ r := by
      rintro rfl
      have hh := Option.some.inj (hr.symm.trans hj)
      subst j
      exact Nat.not_succ_le_self _ hle
    exact (Function.update_of_ne hs _ _).trans (hu s j hj (by omega))

lemma weightMap_pair (c : Assignment a d) (U V : Columns n d) :
    ∀ᶠ t in 𝓝 (0 : ℝ), finrank ℝ (weightMap c U).range ≤
      finrank ℝ (weightMap c (U + t • V)).range := by
  have hh := rank_open (0 : ℝ) (fun t : ℝ => weightMap c (U + t • V)) (by
    intro w
    apply continuousAt_pi.mpr
    intro s
    simp only [weightMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, square]
    fun_prop)
  have h0 : U + (0 : ℝ) • V = U := by ext; simp
  filter_upwards [hh] with t ht
  exact le_trans (le_of_eq (congrArg (fun Z : Columns n d => finrank ℝ (weightMap c Z).range) h0.symm)) ht

lemma exists_col_embedding_det_ne_zero {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (hsurj : Function.Surjective M.mulVec) :
    ∃ sel : ι ↪ κ, (M.submatrix id sel).det ≠ 0 := by
  have hinj : Function.Injective Mᵀ.mulVec := by
    intro v₁ v₂ heq
    have h0 : Mᵀ.mulVec (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    obtain ⟨u, hu⟩ := hsurj (v₁ - v₂)
    have hdot : (v₁ - v₂) ⬝ᵥ (v₁ - v₂) = 0 := by
      calc
        (v₁ - v₂) ⬝ᵥ (v₁ - v₂) = (v₁ - v₂) ⬝ᵥ (M.mulVec u) := by rw [hu]
        _ = (Mᵀ.mulVec (v₁ - v₂)) ⬝ᵥ u := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = 0 ⬝ᵥ u := by rw [h0]
        _ = 0 := zero_dotProduct u
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)
  obtain ⟨r, hr⟩ := select_rows Mᵀ hinj
  have hdet : (M.submatrix id r).det ≠ 0 := by
    have ht : (Mᵀ.submatrix r id)ᵀ = M.submatrix id r := by ext i j; rfl
    rwa [← Matrix.det_transpose, ht] at hr
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    apply hdet
    exact Matrix.det_zero_of_column_eq hne (fun row => by simp [Matrix.submatrix_apply, hij])
  exact ⟨⟨r, hr_inj⟩, hdet⟩

lemma linMat0_surjective_of_frame (c : Assignment a d) {U : Columns n d} {B : Shape n d}
    {R_inv : Vec n →ₗ[ℝ] Vec d}
    (hu : Function.Surjective (project U))
    (hB : Gauss (project U).ker B)
    (htop : (weightMap c U).range ⊔ (project U).ker.map (traceForm B) = ⊤) :
    ∃ sel : (Fin n ⊕ SymSlotP n 2) ↪ Fin (a + d),
      denom0 c sel (jet 2 (flatPoly a U B R_inv) 0) ≠ 0 := by
  let X := flatPoly a U B R_inv
  have hXsm : ContDiff ℝ ∞ X := contDiff_flatPoly U B R_inv
  have hsurj : Function.Surjective (linMat0 c (jet 2 X 0)).mulVec := by
    intro rhs
    obtain ⟨v₀, hv₀⟩ := hu (fun j => rhs (Sum.inl j))
    let rem : Form n := fun t => rhs (Sum.inr t) + 2 * traceForm B v₀ t
    have hmem : rem ∈ (weightMap c U).range ⊔ (project U).ker.map (traceForm B) :=
      htop.symm ▸ Submodule.mem_top
    obtain ⟨_, ⟨w, hw⟩, _, ⟨v₁, hv₁, hv₁_eq⟩, hadd⟩ := Submodule.mem_sup.mp hmem
    let vec : Fin (a + d) → ℝ := Fin.addCases (fun i => (1 / 2 : ℝ) * w i) (fun r => v₀ r - (1 / 2 : ℝ) * v₁ r)
    refine ⟨vec, ?_⟩
    funext row
    have hw0 (r : Fin d) : w0Jet c (jet 2 X 0) r = 1 := by
      unfold w0Jet; cases c r <;> simp [jet0_apply, X, flatPoly_weight]
    have hdw0 (r : Fin d) (l : Fin n) : dw0Jet c (jet 2 X 0) r l = 0 := by
      unfold dw0Jet
      cases c r with
      | none => rfl
      | some a₀ =>
        rw [jet1_apply, ← d1_eval_coord (hXsm.differentiable (by simp) 0) l (Fin.castAdd d a₀)]
        have hfn : (fun y : R n => X y (Fin.castAdd d a₀)) = fun _ => 1 :=
          funext fun y => flatPoly_weight U B R_inv y a₀
        rw [hfn, d1_const]
    have hz1 (r : Fin d) (l : Fin n) : jet1 (jet 2 X 0) l (Fin.natAdd a r) = U r l := by
      rw [jet1_apply]
      change zDeriv X r l 0 = U r l
      simp [X, zDeriv_flatPoly hB]
    have hz2 (r : Fin d) (i j : Fin n) : jet2 (jet 2 X 0) i j (Fin.natAdd a r) = B (slotOf i j) r :=
      jet2_flatPoly_potential hB r i j
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    cases row with
    | inl j =>
      have hleft : ∑ a₀ : Fin a, linMat0 c (jet 2 X 0) (Sum.inl j) (Fin.castAdd d a₀) *
          vec (Fin.castAdd d a₀) = 0 :=
        Finset.sum_eq_zero fun a₀ _ => by simp [linMat0]
      rw [hleft, zero_add]
      have hright : ∑ r : Fin d, linMat0 c (jet 2 X 0) (Sum.inl j) (Fin.natAdd a r) *
          vec (Fin.natAdd a r) = project U v₀ j - (1 / 2 : ℝ) * project U v₁ j := by
        simp only [linMat0, Matrix.of_apply, Fin.addCases_right, hw0, one_pow, one_mul, hz1, vec]
        simp only [project, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hv1_zero : project U v₁ j = 0 := congrFun hv₁ j
      rw [hright, hv1_zero, mul_zero, sub_zero, hv₀]
    | inr t =>
      have hleft : ∑ a₀ : Fin a, linMat0 c (jet 2 X 0) (Sum.inr t) (Fin.castAdd d a₀) *
          vec (Fin.castAdd d a₀) = weightMap c U w t := by
        have h1 (a₀ : Fin a) : linMat0 c (jet 2 X 0) (Sum.inr t) (Fin.castAdd d a₀) *
            vec (Fin.castAdd d a₀) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin d => c r = some a₀),
              coeff w (c r) * square (U r) t := by
          simp only [linMat0, Matrix.of_apply, Fin.addCases_left, jet0_apply, flatPoly_weight, X, hz1, vec]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hcr : c r = some a₀ := (Finset.mem_filter.mp hr).2
          simp only [hcr, coeff, Option.elim_some, square]
          ring
        simp_rw [h1]
        have hsplit : weightMap c U w t =
            ∑ r ∈ Finset.univ.filter (fun r : Fin d => (c r).isSome),
              coeff w (c r) * square (U r) t := by
          change ∑ r : Fin d, coeff w (c r) * square (U r) t = _
          rw [← Finset.sum_subset (Finset.filter_subset _ _)]
          intro r _ hnot
          rw [Finset.mem_filter] at hnot
          cases hcr : c r with
          | none => simp [coeff, hcr]
          | some a₀ => exact False.elim (hnot ⟨Finset.mem_univ r, by simp [hcr]⟩)
        rw [hsplit]
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext r
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          cases c r <;> simp
        · intro a₁ _ a₂ _ hne
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          rw [Finset.mem_filter] at hr1 hr2
          exact hne (Option.some.inj (hr1.2.symm.trans hr2.2))
      have hright : ∑ r : Fin d, linMat0 c (jet 2 X 0) (Sum.inr t) (Fin.natAdd a r) *
          vec (Fin.natAdd a r) = -2 * traceForm B v₀ t + traceForm B v₁ t := by
        simp only [linMat0, Matrix.of_apply, Fin.addCases_right, hw0, hdw0, hz1, hz2, slot, vec]
        simp only [traceForm, LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hleft, hright]
      have hsum : weightMap c U w t + traceForm B v₁ t = rem t := by
        have := congrFun hadd t
        simpa only [hw, hv₁_eq, Pi.add_apply] using this
      dsimp only [rem] at hsum
      linarith
  obtain ⟨sel, hsel⟩ := exists_col_embedding_det_ne_zero (linMat0 c (jet 2 X 0)) hsurj
  exact ⟨sel, by simpa [denom0, sqSubMat, Matrix.submatrix] using hsel⟩

lemma flat_base_of_orderZero (c : Assignment a d) {U : Columns n d} {B : Shape n d}
    {R_inv : Vec n →ₗ[ℝ] Vec d}
    (hu : Function.Surjective (project U))
    (hB : Gauss (project U).ker B)
    (hR : ∀ v : Vec n, project U (R_inv v) = v)
    (sel : (Fin n ⊕ SymSlotP n 2) ↪ Fin (a + d))
    (hdet0 : denom0 c sel (jet 2 (flatPoly a U B R_inv) 0) ≠ 0)
    {ε_u r_cap : ℝ} (hε_u : 0 < ε_u) (hr_cap : 0 < r_cap) (hr_cap1 : r_cap ≤ 1) :
    ∃ (X' : R n → R (a + d)) (r : ℝ) (u : R n → R (a + d)),
      ContDiff ℝ ∞ X' ∧ jet 2 X' 0 = jet 2 (flatPoly a U B R_inv) 0 ∧
      0 < r ∧ r ≤ r_cap ∧ ContDiff ℝ ∞ u ∧ Gromov.Nash.Small 3 u ε_u ∧
      (∀ x ∈ Metric.closedBall (0 : R n) 1,
        sqPhi c (rescaleMap a d r X' + u) x = fun i j => normalMatrix U i j) ∧
      (∀ x ∈ Metric.closedBall (0 : R n) 1,
        jet 2 (rescaleMap a d r X' + u) x ∈ (orderZeroMachine c sel).domain) ∧
      (∀ x ∈ Metric.closedBall (0 : R n) 1, ∀ i : Fin a,
        0 < (rescaleMap a d r X' + u) x (Fin.castAdd d i)) := by
  let X₀ := flatPoly a U B R_inv
  have hX₀_sm : ContDiff ℝ ∞ X₀ := contDiff_flatPoly U B R_inv
  have hg₀_pd : (normalMatrix U).PosDef := positive_normal hu
  have hg₀_symm : IsSymMat (fun i j => normalMatrix U i j) := by
    intro i j
    have hs := hg₀_pd.isHermitian.isSymm.eq
    exact (congrFun (congrFun hs j) i).symm
  let k_a := (Finset.univ.filter (fun col : Fin n ⊕ SymSlotP n 2 => (sel col).val < a)).card
  let d₀ := symDim n 2 - k_a
  let M := rescaledOrder 2 1 d₀
  obtain ⟨X', hX'_sm, hjetX', hvanM⟩ := newton_boost_order_zero sel hX₀_sm hg₀_symm hdet0
    (flatPoly_vanish_two c hB hR) M
  have hX'_zero : ∀ k : Fin d, X' 0 (Fin.natAdd a k) = 0 := by
    intro k
    have h0 := congrArg (fun z : Tower n 2 (R (a + d)) => jet0 z (Fin.natAdd a k)) hjetX'
    simpa [jet0_apply, X₀, flatPoly_zero_potential] using h0
  have hX'_w0 : ∀ i : Fin a, X' 0 (Fin.castAdd d i) = 1 := by
    intro i
    have h0 := congrArg (fun z : Tower n 2 (R (a + d)) => jet0 z (Fin.castAdd d i)) hjetX'
    simpa [jet0_apply, X₀, flatPoly_weight] using h0
  have hdetX' : denom0 c sel (jet 2 X' 0) ≠ 0 := by rwa [hjetX']
  let c₀ : ℝ := |denom0 c sel (jet 2 X' 0)| / 2
  have hc₀_pos : 0 < c₀ := half_pos (abs_pos.mpr hdetX')
  have hcont_d : ContinuousAt (fun y : R n => |denom0 c sel (jet 2 X' y)|) 0 :=
    (continuous_abs.comp ((contDiff_denom0 c sel).continuous)).continuousAt.comp
      (jet_smooth hX'_sm.contDiffAt 2).continuousAt
  have hnbhd_d : ∀ᶠ y in 𝓝 (0 : R n), c₀ ≤ |denom0 c sel (jet 2 X' y)| :=
    hcont_d.eventually (ge_mem_nhds (by dsimp only [c₀]; linarith [abs_pos.mpr hdetX']))
  obtain ⟨ρ_d, hρ_d_pos, hρ_d⟩ := Metric.eventually_nhds_iff.mp hnbhd_d
  have hnbhd_w : ∀ᶠ y in 𝓝 (0 : R n), ∀ i : Fin a, (1 / 2 : ℝ) ≤ X' y (Fin.castAdd d i) := by
    have hper (i : Fin a) : ∀ᶠ y in 𝓝 (0 : R n), (1 / 2 : ℝ) ≤ X' y (Fin.castAdd d i) := by
      have hc : ContinuousAt (fun y => X' y (Fin.castAdd d i)) 0 :=
        ((continuous_apply (Fin.castAdd d i)).comp hX'_sm.continuous).continuousAt
      exact hc.eventually (ge_mem_nhds (by rw [hX'_w0 i]; norm_num))
    exact Filter.eventually_all.mpr hper
  obtain ⟨ρ_w, hρ_w_pos, hρ_w⟩ := Metric.eventually_nhds_iff.mp hnbhd_w
  let r₀ : ℝ := min r_cap (min (ρ_d / 4) (ρ_w / 4))
  have hr₀_pos : 0 < r₀ := lt_min hr_cap (lt_min (by positivity) (by positivity))
  have hr₀_le_cap : r₀ ≤ r_cap := min_le_left _ _
  have hr₀_le1 : r₀ ≤ 1 := hr₀_le_cap.trans hr_cap1
  have hlower : ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ x ∈ Metric.closedBall (0 : R n) 2,
      c₀ * r ^ d₀ ≤ |denom0 c sel (jet 2 (rescaleMap a d r X') x)| := by
    intro r hr0 hr1 x hx
    have hsc := (denom0_rescaleMap sel hr0.ne' hX'_sm x hdetX').2
    rw [hsc, abs_mul, abs_pow, abs_of_pos hr0]
    have hrx_dist : dist (r • x) 0 < ρ_d := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hrd : r ≤ ρ_d / 4 := hr1.trans ((min_le_right _ _).trans (min_le_left _ _))
      nlinarith
    have hlo : c₀ ≤ |denom0 c sel (jet 2 X' (r • x))| := hρ_d hrx_dist
    calc
      c₀ * r ^ d₀ = r ^ d₀ * c₀ := by ring
      _ ≤ r ^ d₀ * |denom0 c sel (jet 2 X' (r • x))| :=
            mul_le_mul_of_nonneg_left hlo (pow_nonneg hr0.le _)
  let ε_use : ℝ := min ε_u (1 / 4 : ℝ)
  have hε_use : 0 < ε_use := lt_min hε_u (by norm_num)
  have hcoeff : ∀ z ∈ (orderZeroMachine c sel).domain,
      (orderZeroMachine c sel).coeff z = (denom0 c sel z ^ 1)⁻¹ • num0 c sel z := fun z _ => by
    simp [orderZeroMachine]
  obtain ⟨r, u, hr_pos, hr_le_r0, hu_sm, hu_small, hu_flat, hu_dom⟩ :=
    exact_flat_of_high_order_jet (orderZeroMachine c sel) (contDiff_denom0 c sel) (contDiff_num0 c sel)
      1 rfl hcoeff d₀ hX'_sm hX'_zero hg₀_symm hvanM hc₀_pos hr₀_pos hr₀_le1 hlower hε_use
  refine ⟨X', r, u, hX'_sm, hjetX', hr_pos, hr_le_r0.trans hr₀_le_cap, hu_sm,
    fun x => (hu_small x).mono le_rfl (min_le_left _ _), hu_flat, hu_dom, ?_⟩
  intro x hx i
  have hrx_dist : dist (r • x) 0 < ρ_w := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hrw : r ≤ ρ_w / 4 := hr_le_r0.trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  have hw1 : (1 / 2 : ℝ) ≤ X' (r • x) (Fin.castAdd d i) := hρ_w hrx_dist i
  have hu1 : ‖u x (Fin.castAdd d i)‖ ≤ 1 / 4 := by
    have h0 := hu_small x 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h0
    exact ((norm_le_pi_norm (u x) (Fin.castAdd d i)).trans h0).trans (min_le_right _ _)
  rw [Real.norm_eq_abs] at hu1
  have hab := neg_abs_le (u x (Fin.castAdd d i))
  simp only [Pi.add_apply, rescaleMap_weight]
  linarith

end OrderZeroFrames

section UniversalLocalTheorems

variable {n a d : ℕ}

lemma enough_order_zero (hn : 1 ≤ n) (c : Assignment a d) (hc : Used c)
    (h : symDim n 2 + n ≤ a + d) : n ≤ d := by
  choose r hr using hc
  have hinj : Function.Injective r := fun i j he => Option.some.inj
    ((hr i).symm.trans ((congrArg c he).trans (hr j)))
  have ha : a ≤ d := by simpa using Fintype.card_le_of_injective r hinj
  have hsn : n ≤ symDim n 2 := by
    simp only [symDim, Nat.choose_two_right]
    rw [show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel]
    have : 2 * n ≤ (n + 1) * n := by nlinarith
    omega
  omega

lemma perturb_weightMap (c : Assignment a d) (U : Columns n d) (h : n ≤ d) :
    ∃ V : Columns n d, Function.Surjective (project V) ∧
      finrank ℝ (weightMap c U).range ≤ finrank ℝ (weightMap c V).range := by
  let j : Fin n ↪ Fin d := Fin.castLEEmb h
  let V : Columns n d := fun r i => if j i = r then 1 else 0
  have hs : Function.Surjective (project V) := by
    intro v
    refine ⟨Function.extend j v 0, ?_⟩
    funext i
    change ∑ r, (if j i = r then (1 : ℝ) else 0) * _ = _
    simp [ite_mul, j.injective.extend_apply]
  obtain ⟨R, hR⟩ := (project V).exists_rightInverse_of_surjective (range_eq_top.mpr hs)
  let B : Module.End ℝ (Vec n) := -((project U).comp R)
  have hclosed := ((Module.End.finite_spectrum B).sdiff (t := ({0} : Set ℝ))).isClosed
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∉ spectrum ℝ B := by
    have hn : (0 : ℝ) ∈ (spectrum ℝ B \ {0})ᶜ := by simp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds hn),
      self_mem_nhdsWithin] with t ht hn0
    exact fun ht' => ht ⟨ht', hn0⟩
  obtain ⟨t, ht, ht'⟩ := (he.and ((weightMap_pair c U V).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨U + t • V, ?_, ht'⟩
  have hi := ((Module.End.isUnit_iff _).mp (spectrum.notMem_iff.mp ht)).2
  have heq : algebraMap ℝ (Module.End ℝ (Vec n)) t - B = (project (U + t • V)).comp R := by
    rw [Algebra.algebraMap_eq_smul_one, show B = -((project U).comp R) from rfl, sub_neg_eq_add]
    change t • (LinearMap.id : Vec n →ₗ[ℝ] Vec n) + _ = _
    rw [← hR]
    ext v i
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, Pi.add_apply,
      Pi.smul_apply, project, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [add_comm]
  rw [heq] at hi
  exact Function.Surjective.of_comp hi

theorem universal_local_weighted_pullbacks : UniversalLocalWeightedPullbacks := by
  intro n a d c hn hc hdim g x₀ hg hg_symm hg_pd
  obtain ⟨V, _, hVrank⟩ := weightMap_rank (n := n) c hc a le_rfl
  have hnd : n ≤ d := enough_order_zero hn c hc hdim
  obtain ⟨U, hu, hUrank⟩ := perturb_weightMap c V hnd
  let P := (weightMap c U).range
  let Q := (project U).ker
  have hker := (project U).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hu, finrank_top, finrank_pi, finrank_pi, Fintype.card_fin, Fintype.card_fin] at hker
  obtain ⟨B, hB, _, hBrank⟩ := shape_rank P Q (finrank ℝ Q) le_rfl
  have htop : P ⊔ Q.map (traceForm B) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) (le_trans ?_ hBrank)
    rw [dim_form]
    have hP : min a (symDim n 2) ≤ finrank ℝ P := hVrank.trans hUrank
    omega
  obtain ⟨R_inv, hR_inv⟩ := (project U).exists_rightInverse_of_surjective (range_eq_top.mpr hu)
  have hR (v : Vec n) : project U (R_inv v) = v := LinearMap.congr_fun hR_inv v
  obtain ⟨sel, hsel⟩ := linMat0_surjective_of_frame (R_inv := R_inv) c hu hB htop
  obtain ⟨X', r, u_flat, hX'_sm, _, hr_pos, _, hu_flat_sm, _, hflat, hdom, hw_pos⟩ :=
    flat_base_of_orderZero c hu hB hR sel hsel zero_lt_one zero_lt_one le_rfl
  let X_flat := rescaleMap a d r X' + u_flat
  have hXf_sm : ContDiff ℝ ∞ X_flat := (contDiff_rescaleMap hX'_sm).add hu_flat_sm
  obtain ⟨O, A, lam, u, hO_open, hx₀_O, hlam_pos, hu_sm, _, _, hw_pos_O, hreal⟩ :=
    local_realization_of_flat_base (orderZeroMachine c sel) hXf_sm (positive_normal hu)
      hflat hdom hw_pos zero_lt_one hg hg_symm hg_pd
  let invAff : R n → R n := fun z => lam⁻¹ • (A⁻¹.val).mulVec (z - x₀)
  have hinv_sm : ContDiff ℝ ∞ invAff :=
    contDiff_const.smul ((Matrix.mulVecLin A⁻¹.val).toContinuousLinearMap.contDiff.comp
      (contDiff_id.sub contDiff_const))
  let w : R n → R a := fun z i => (X_flat + u) (invAff z) (Fin.castAdd d i)
  let zf : R n → R d := fun z k => lam * (X_flat + u) (invAff z) (Fin.natAdd a k)
  refine ⟨O, hO_open, hx₀_O, w, zf, ?_, ?_, hw_pos_O, hreal⟩
  · exact contDiff_pi.mpr fun i => ((contDiff_apply ℝ ℝ (Fin.castAdd d i)).comp (hXf_sm.add hu_sm)).comp hinv_sm
  · exact contDiff_pi.mpr fun k => contDiff_const.mul
      (((contDiff_apply ℝ ℝ (Fin.natAdd a k)).comp (hXf_sm.add hu_sm)).comp hinv_sm)

def blockIdx (n p : ℕ) (ν : Fin p) (k : Fin n) : Fin (p * n) :=
  ⟨ν.val * n + k.val, by
    have h1 : ν.val + 1 ≤ p := ν.isLt
    have h2 : k.val < n := k.isLt
    calc
      ν.val * n + k.val < ν.val * n + n := Nat.add_lt_add_left h2 _
      _ = (ν.val + 1) * n := by ring
      _ ≤ p * n := Nat.mul_le_mul_right n h1⟩

lemma conformalAssignment_blockIdx (n p : ℕ) (ν : Fin p) (k : Fin n) :
    conformalAssignment n p (blockIdx n p ν k) = some ν := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 k)
  unfold conformalAssignment blockIdx
  congr 1
  ext
  simp [Nat.mul_add_div hn, Nat.div_eq_of_lt k.isLt]

def blockEquiv (n p : ℕ) (hn : 0 < n) : Fin p × Fin n ≃ Fin (p * n) where
  toFun x := blockIdx n p x.1 x.2
  invFun r := (⟨r.val / n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact r.isLt)⟩, ⟨r.val % n, Nat.mod_lt _ hn⟩)
  left_inv x := by
    ext
    · simp [blockIdx, Nat.mul_add_div hn, Nat.div_eq_of_lt x.2.isLt]
    · simp [blockIdx, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt]
  right_inv r := by
    ext
    simp [blockIdx, Nat.div_add_mod']

def blockMat (U : Columns n (p * n)) (ν : Fin p) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k i => U (blockIdx n p ν k) i

lemma used_conformalAssignment {n p : ℕ} (hn : 0 < n) : Used (conformalAssignment n p) := by
  intro ν
  exact ⟨blockIdx n p ν ⟨0, hn⟩, conformalAssignment_blockIdx n p ν ⟨0, hn⟩⟩

lemma perturb_conformal_blocks {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (V : Columns n (p * n)) :
    ∃ U : Columns n (p * n),
      (∀ ν : Fin p, (blockMat U ν).det ≠ 0) ∧
      Function.Surjective (project U) ∧
      finrank ℝ (weightMap (conformalAssignment n p) V).range ≤
        finrank ℝ (weightMap (conformalAssignment n p) U).range := by
  let I_all : Columns n (p * n) := fun r i => if r.val % n = i.val then 1 else 0
  have hI_block (ν : Fin p) : blockMat I_all ν = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext k i
    simp only [blockMat, Matrix.of_apply, I_all, blockIdx, Matrix.one_apply,
      Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    by_cases h : k = i
    · subst h; simp
    · have hne : k.val ≠ i.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  have hspec (ν : Fin p) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (blockMat (V + t • I_all) ν).det ≠ 0 := by
    let B : Module.End ℝ (Vec n) := -(Matrix.mulVecLin (blockMat V ν))
    have hclosed := ((Module.End.finite_spectrum B).sdiff (t := ({0} : Set ℝ))).isClosed
    have hn0 : (0 : ℝ) ∈ (spectrum ℝ B \ {0})ᶜ := by simp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds hn0),
      self_mem_nhdsWithin] with t ht ht0
    have hnot : t ∉ spectrum ℝ B := fun h' => ht ⟨h', ht0⟩
    have hunit : IsUnit (algebraMap ℝ (Module.End ℝ (Vec n)) t - B) := spectrum.notMem_iff.mp hnot
    have hmat_eq : blockMat (V + t • I_all) ν = blockMat V ν + t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext k i
      have h1 := congrFun (congrFun (hI_block ν) k) i
      simp only [blockMat, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.add_apply, Matrix.smul_apply] at h1 ⊢
      rw [h1]
    have hlin_eq : algebraMap ℝ (Module.End ℝ (Vec n)) t - B =
        Matrix.mulVecLin (blockMat (V + t • I_all) ν) := by
      rw [Algebra.algebraMap_eq_smul_one, show B = -(Matrix.mulVecLin (blockMat V ν)) from rfl,
        sub_neg_eq_add, hmat_eq]
      ext v k
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, add_comm]
    rw [hlin_eq] at hunit
    have hsurj : Function.Surjective (blockMat (V + t • I_all) ν).mulVec :=
      ((Module.End.isUnit_iff _).mp hunit).2
    have hinj : Function.Injective (blockMat (V + t • I_all) ν).mulVec :=
      ((Module.End.isUnit_iff _).mp hunit).1
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hv_ne (hinj (hv0.trans (Matrix.mulVec_zero _).symm))
  have hall_spec : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ ν : Fin p, (blockMat (V + t • I_all) ν).det ≠ 0 :=
    Filter.eventually_all.mpr hspec
  obtain ⟨t, ht_det, ht_rank⟩ :=
    (hall_spec.and ((weightMap_pair (conformalAssignment n p) V I_all).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨V + t • I_all, ht_det, ?_, ht_rank⟩
  let ν₀ : Fin p := ⟨0, hp⟩
  have hdet0 : (blockMat (V + t • I_all) ν₀)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact ht_det ν₀
  have hunit0 : IsUnit (blockMat (V + t • I_all) ν₀)ᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet0)
  intro w
  let y : Vec n := ((blockMat (V + t • I_all) ν₀)ᵀ)⁻¹.mulVec w
  let v : Vec (p * n) := fun r =>
    if h : r.val < n then y ⟨r.val, h⟩ else 0
  refine ⟨v, ?_⟩
  funext i
  change ∑ r : Fin (p * n), (V + t • I_all) r i * v r = w i
  have hsum : ∑ r : Fin (p * n), (V + t • I_all) r i * v r =
      ∑ k : Fin n, (blockMat (V + t • I_all) ν₀)ᵀ i k * y k := by
    rw [← Equiv.sum_comp (blockEquiv n p hn)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single ν₀]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (blockIdx n p ν₀ k).val = k.val := by simp [blockIdx, ν₀]
      have hlt : (blockIdx n p ν₀ k).val < n := hk ▸ k.isLt
      simp only [blockEquiv, Equiv.coe_fn_mk, v, dif_pos hlt, blockMat, Matrix.transpose_apply,
        Matrix.of_apply]
      congr 2
      exact Fin.ext hk
    · intro ν _ hν
      refine Finset.sum_eq_zero fun k _ => ?_
      have hge : ¬ (blockIdx n p ν k).val < n := by
        have hν1 : 1 ≤ ν.val := Nat.pos_of_ne_zero fun h0 => hν (Fin.ext h0)
        simp only [blockIdx]
        nlinarith
      simp [blockEquiv, v, dif_neg hge]
    · intro h; exact absurd (Finset.mem_univ ν₀) h
  rw [hsum]
  change ((blockMat (V + t • I_all) ν₀)ᵀ.mulVec (((blockMat (V + t • I_all) ν₀)ᵀ)⁻¹.mulVec w)) i = w i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet0), Matrix.one_mulVec]

lemma norm_zDeriv_le_control1 {q : ℕ} {v : R n → R q} {x : R n} {ε : ℝ}
    (hv : Control 1 v x ε) (r : Fin q) (i : Fin n) :
    |d1 i v x r| ≤ ε := by
  have h1 : ‖fderiv ℝ v x‖ ≤ ε := by
    simpa [norm_iteratedFDeriv_one] using hv 1 le_rfl
  have hb : ‖basisVector i‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    by_cases h : j = i <;> simp [basisVector, h]
  have h2 : ‖d1 i v x‖ ≤ ε := by
    unfold d1
    calc
      ‖fderiv ℝ v x (basisVector i)‖ ≤ ‖fderiv ℝ v x‖ * ‖basisVector i‖ := (fderiv ℝ v x).le_opNorm _
      _ ≤ ε * 1 := mul_le_mul h1 hb (norm_nonneg _) hv.nonneg
      _ = ε := mul_one ε
  have h3 : ‖d1 i v x r‖ ≤ ‖d1 i v x‖ := norm_le_pi_norm (d1 i v x) r
  simpa [Real.norm_eq_abs] using h3.trans h2

theorem universal_local_conformally_flat : UniversalLocalConformallyFlat := by
  intro n p hn2 hdim g x₀ hg hg_symm hg_pd
  have hn : 0 < n := by omega
  have hp : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    simp at hdim
    omega
  let c := conformalAssignment n p
  have hc : Used c := used_conformalAssignment hn
  have hdim' : symDim n 2 + n ≤ p + p * n := by
    have : p * (n + 1) = p + p * n := by ring
    omega
  obtain ⟨V, _, hVrank⟩ := weightMap_rank (n := n) c hc p le_rfl
  obtain ⟨U, hUdet, hu, hUrank⟩ := perturb_conformal_blocks hn hp V
  let P := (weightMap c U).range
  let Q := (project U).ker
  have hker := (project U).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hu, finrank_top, finrank_pi, finrank_pi, Fintype.card_fin, Fintype.card_fin] at hker
  obtain ⟨B, hB, _, hBrank⟩ := shape_rank P Q (finrank ℝ Q) le_rfl
  have htop : P ⊔ Q.map (traceForm B) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) (le_trans ?_ hBrank)
    rw [dim_form]
    have hP : min p (symDim n 2) ≤ finrank ℝ P := hVrank.trans hUrank
    omega
  obtain ⟨R_inv, hR_inv⟩ := (project U).exists_rightInverse_of_surjective (range_eq_top.mpr hu)
  have hR (v : Vec n) : project U (R_inv v) = v := LinearMap.congr_fun hR_inv v
  obtain ⟨sel, hsel⟩ := linMat0_surjective_of_frame (R_inv := R_inv) c hu hB htop
  have hdet_nbhd (ν : Fin p) : ∃ δν : ℝ, 0 < δν ∧
      ∀ M : Matrix (Fin n) (Fin n) ℝ,
        (∀ k i, |M k i - blockMat U ν k i| ≤ δν) → M.det ≠ 0 := by
    have hopen : IsOpen {M : Matrix (Fin n) (Fin n) ℝ | M.det ≠ 0} :=
      isOpen_ne_fun continuous_id.matrix_det continuous_const
    obtain ⟨δν, hδν, hball⟩ := Metric.isOpen_iff.mp hopen (blockMat U ν) (hUdet ν)
    refine ⟨δν / 2, half_pos hδν, fun M hM => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hle : ‖M - blockMat U ν‖ ≤ δν / 2 := by
      refine (pi_norm_le_iff_of_nonneg (half_pos hδν).le).mpr fun k =>
        (pi_norm_le_iff_of_nonneg (half_pos hδν).le).mpr fun i => ?_
      simpa [Real.norm_eq_abs] using hM k i
    linarith
  choose δν hδν_pos hδν using hdet_nbhd
  let δ_det : ℝ := Finset.univ.inf' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ δν
  have hδ_det_pos : 0 < δ_det := (Finset.lt_inf'_iff _).mpr fun ν _ => hδν_pos ν
  have hδ_det_le (ν : Fin p) : δ_det ≤ δν ν := Finset.inf'_le δν (Finset.mem_univ ν)
  let X₀ := flatPoly p U B R_inv
  have hX₀_sm : ContDiff ℝ ∞ X₀ := contDiff_flatPoly U B R_inv
  let k_a := (Finset.univ.filter (fun col : Fin n ⊕ SymSlotP n 2 => (sel col).val < p)).card
  let d₀ := symDim n 2 - k_a
  let M_ord := rescaledOrder 2 1 d₀
  have hg₀_pd : (normalMatrix U).PosDef := positive_normal hu
  have hg₀_symm : IsSymMat (fun i j => normalMatrix U i j) := by
    intro i j
    exact (congrFun (congrFun hg₀_pd.isHermitian.isSymm.eq j) i).symm
  obtain ⟨X', hX'_sm, hjetX', hvanM⟩ := newton_boost_order_zero sel hX₀_sm hg₀_symm hsel
    (flatPoly_vanish_two c hB hR) M_ord
  have hX'_z1 (k : Fin (p * n)) (i : Fin n) : zDeriv X' k i 0 = U k i := by
    have h1 := congrArg (fun z : Tower n 2 (R (p + p * n)) => jet1 z i (Fin.natAdd p k)) hjetX'
    rw [jet1_apply, jet1_apply] at h1
    change zDeriv X' k i 0 = zDeriv X₀ k i 0 at h1
    rw [h1]
    simp [X₀, zDeriv_flatPoly hB]
  have hnbhd_z : ∀ᶠ y in 𝓝 (0 : R n), ∀ (k : Fin (p * n)) (i : Fin n),
      |zDeriv X' k i y - U k i| ≤ δ_det / 2 := by
    refine Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr fun i => ?_
    have hc_z : ContinuousAt (fun y => |zDeriv X' k i y - U k i|) 0 :=
      (continuous_abs.comp (((reg_zDeriv (Reg.of_global hX'_sm) k i).atPt.continuousAt).sub
        continuousAt_const)).continuousAt
    have h0 : |zDeriv X' k i 0 - U k i| = 0 := by rw [hX'_z1, sub_self, abs_zero]
    exact hc_z.eventually (le_mem_nhds (by rw [h0]; positivity))
  obtain ⟨ρ_z, hρ_z_pos, hρ_z⟩ := Metric.eventually_nhds_iff.mp hnbhd_z
  have hX'_zero : ∀ k : Fin (p * n), X' 0 (Fin.natAdd p k) = 0 := by
    intro k
    have h0 := congrArg (fun z : Tower n 2 (R (p + p * n)) => jet0 z (Fin.natAdd p k)) hjetX'
    simpa [jet0_apply, X₀, flatPoly_zero_potential] using h0
  have hX'_w0 : ∀ i : Fin p, X' 0 (Fin.castAdd (p * n) i) = 1 := by
    intro i
    have h0 := congrArg (fun z : Tower n 2 (R (p + p * n)) => jet0 z (Fin.castAdd (p * n) i)) hjetX'
    simpa [jet0_apply, X₀, flatPoly_weight] using h0
  have hdetX' : denom0 c sel (jet 2 X' 0) ≠ 0 := by rwa [hjetX']
  let c₀ : ℝ := |denom0 c sel (jet 2 X' 0)| / 2
  have hc₀_pos : 0 < c₀ := half_pos (abs_pos.mpr hdetX')
  have hcont_d : ContinuousAt (fun y : R n => |denom0 c sel (jet 2 X' y)|) 0 :=
    (continuous_abs.comp ((contDiff_denom0 c sel).continuous)).continuousAt.comp
      (jet_smooth hX'_sm.contDiffAt 2).continuousAt
  obtain ⟨ρ_d, hρ_d_pos, hρ_d⟩ := Metric.eventually_nhds_iff.mp
    (hcont_d.eventually (ge_mem_nhds (by dsimp only [c₀]; linarith [abs_pos.mpr hdetX'])))
  have hnbhd_w : ∀ᶠ y in 𝓝 (0 : R n), ∀ i : Fin p, (1 / 2 : ℝ) ≤ X' y (Fin.castAdd (p * n) i) :=
    Filter.eventually_all.mpr fun i =>
      (((continuous_apply (Fin.castAdd (p * n) i)).comp hX'_sm.continuous).continuousAt).eventually
        (ge_mem_nhds (by rw [hX'_w0 i]; norm_num))
  obtain ⟨ρ_w, hρ_w_pos, hρ_w⟩ := Metric.eventually_nhds_iff.mp hnbhd_w
  let r₀ : ℝ := min 1 (min (ρ_z / 4) (min (ρ_d / 4) (ρ_w / 4)))
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
  have hlower : ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ x ∈ Metric.closedBall (0 : R n) 2,
      c₀ * r ^ d₀ ≤ |denom0 c sel (jet 2 (rescaleMap p (p * n) r X') x)| := by
    intro r hr0 hr1 x hx
    have hsc := (denom0_rescaleMap sel hr0.ne' hX'_sm x hdetX').2
    rw [hsc, abs_mul, abs_pow, abs_of_pos hr0]
    have hrx_dist : dist (r • x) 0 < ρ_d := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hrd : r ≤ ρ_d / 4 := hr1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      nlinarith
    have hlo : c₀ ≤ |denom0 c sel (jet 2 X' (r • x))| := hρ_d hrx_dist
    calc
      c₀ * r ^ d₀ = r ^ d₀ * c₀ := by ring
      _ ≤ r ^ d₀ * |denom0 c sel (jet 2 X' (r • x))| := mul_le_mul_of_nonneg_left hlo (pow_nonneg hr0.le _)
  let ε_use : ℝ := min (1 / 4 : ℝ) (δ_det / 4)
  have hε_use : 0 < ε_use := lt_min (by norm_num) (by positivity)
  have hcoeff : ∀ z ∈ (orderZeroMachine c sel).domain,
      (orderZeroMachine c sel).coeff z = (denom0 c sel z ^ 1)⁻¹ • num0 c sel z := fun z _ => by
    simp [orderZeroMachine]
  obtain ⟨r, u_flat, hr_pos, hr_le_r0, hu_flat_sm, hu_flat_small, hflat, hdom⟩ :=
    exact_flat_of_high_order_jet (orderZeroMachine c sel) (contDiff_denom0 c sel) (contDiff_num0 c sel)
      1 rfl hcoeff d₀ hX'_sm hX'_zero hg₀_symm hvanM hc₀_pos hr₀_pos hr₀_le1 hlower hε_use
  let X_flat := rescaleMap p (p * n) r X' + u_flat
  have hXf_sm : ContDiff ℝ ∞ X_flat := (contDiff_rescaleMap hX'_sm).add hu_flat_sm
  have hw_pos : ∀ x ∈ Metric.closedBall (0 : R n) 1, ∀ i : Fin p, 0 < X_flat x (Fin.castAdd (p * n) i) := by
    intro x hx i
    have hrx_dist : dist (r • x) 0 < ρ_w := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hrw : r ≤ ρ_w / 4 := hr_le_r0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      nlinarith
    have hw1 : (1 / 2 : ℝ) ≤ X' (r • x) (Fin.castAdd (p * n) i) := hρ_w hrx_dist i
    have hu1 : ‖u_flat x (Fin.castAdd (p * n) i)‖ ≤ 1 / 4 := by
      have h0 := hu_flat_small x 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero] at h0
      exact ((norm_le_pi_norm (u_flat x) (Fin.castAdd (p * n) i)).trans h0).trans (min_le_left _ _)
    rw [Real.norm_eq_abs] at hu1
    have hab := neg_abs_le (u_flat x (Fin.castAdd (p * n) i))
    simp only [X_flat, Pi.add_apply, rescaleMap_weight]
    linarith
  obtain ⟨O, A, lam, u, hO_open, hx₀_O, hlam_pos, hu_sm, hu_small, hO_ball, hw_pos_O, hreal⟩ :=
    local_realization_of_flat_base (orderZeroMachine c sel) hXf_sm hg₀_pd
      hflat hdom hw_pos (show 0 < δ_det / 4 by positivity) hg hg_symm hg_pd
  let invAff : R n → R n := fun z => lam⁻¹ • (A⁻¹.val).mulVec (z - x₀)
  have hinv_sm : ContDiff ℝ ∞ invAff :=
    contDiff_const.smul ((Matrix.mulVecLin A⁻¹.val).toContinuousLinearMap.contDiff.comp
      (contDiff_id.sub contDiff_const))
  let ψ : Fin p → R n → ℝ := fun ν z => (X_flat + u) (invAff z) (Fin.castAdd (p * n) ν)
  let f : Fin p → R n → R n := fun ν z k => lam * (X_flat + u) (invAff z) (Fin.natAdd p (blockIdx n p ν k))
  let gs : Fin p → R n → Matrix (Fin n) (Fin n) ℝ := fun ν z => (ψ ν z) ^ 2 • pullbackMat (f ν) z
  refine ⟨O, hO_open, hx₀_O, gs, ?_, ?_⟩
  · intro ν
    refine ⟨ψ ν, f ν, ?_, ?_, fun x hx => hw_pos_O x hx ν, ?_, fun _ _ => rfl⟩
    · exact ((contDiff_apply ℝ ℝ (Fin.castAdd (p * n) ν)).comp (hXf_sm.add hu_sm)).comp hinv_sm
    · exact contDiff_pi.mpr fun k => contDiff_const.mul
        (((contDiff_apply ℝ ℝ (Fin.natAdd p (blockIdx n p ν k))).comp (hXf_sm.add hu_sm)).comp hinv_sm)
    · intro x hx
      let y := invAff x
      have hy_half : y ∈ Metric.closedBall (0 : R n) (1 / 2 : ℝ) := hO_ball x hx
      have hy1 : y ∈ Metric.closedBall (0 : R n) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hy_half ⊢; linarith
      let M_loc : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k i =>
        zDeriv (X_flat + u) (blockIdx n p ν k) i y
      have hjac_eq : jacobianMat (f ν) x = M_loc * A⁻¹.val := by
        ext k i
        unfold jacobianMat M_loc
        simp only [Matrix.of_apply, Matrix.mul_apply, f]
        have hdiff : Differentiable ℝ (fun z => (X_flat + u) z (Fin.natAdd p (blockIdx n p ν k))) :=
          ((contDiff_apply ℝ ℝ (Fin.natAdd p (blockIdx n p ν k))).comp (hXf_sm.add hu_sm)).differentiable (by simp)
        rw [partialDeriv_affine_pullback hdiff x₀ A⁻¹.val lam x i, if_neg hlam_pos.ne']
        refine Finset.sum_congr rfl fun l _ => ?_
        have hd := (hXf_sm.add hu_sm).differentiable (by simp) y
        have hpd : partialDeriv (fun z => (X_flat + u) z (Fin.natAdd p (blockIdx n p ν k))) l y =
            zDeriv (X_flat + u) (blockIdx n p ν k) l y := by
          simpa [partialDeriv, zDeriv, d1] using d1_eval_coord hd l (Fin.natAdd p (blockIdx n p ν k))
        rw [hpd, mul_comm]
      rw [hjac_eq, Matrix.det_mul]
      have hAinv_det : (A⁻¹.val).det ≠ 0 := by
        have h1 : A.val.det * (A⁻¹.val).det = 1 := by
          rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
        exact right_ne_zero_of_mul_eq_one h1
      have hM_det : M_loc.det ≠ 0 := by
        apply hδν ν M_loc
        intro k i
        have hXr_sm := contDiff_rescaleMap (a := p) (d := p * n) (r := r) hX'_sm
        have hzd : zDeriv (X_flat + u) (blockIdx n p ν k) i y =
            zDeriv X' (blockIdx n p ν k) i (r • y) +
            d1 i u_flat y (Fin.natAdd p (blockIdx n p ν k)) +
            d1 i u y (Fin.natAdd p (blockIdx n p ν k)) := by
          have hd1 := hXr_sm.differentiable (by simp) y
          have hd2 := hu_flat_sm.differentiable (by simp) y
          have hd3 := hu_sm.differentiable (by simp) y
          change zDeriv (rescaleMap p (p * n) r X' + u_flat + u) (blockIdx n p ν k) i y = _
          rw [zDeriv_add (hd1.add hd2) hd3, zDeriv_add hd1 hd2,
            zDeriv_rescaleMap hr_pos.ne' hX'_sm.contDiffAt]
          rfl
        have hrx_dist : dist (r • y) 0 < ρ_z := by
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
          rw [Metric.mem_closedBall, dist_zero_right] at hy1
          have hrz : r ≤ ρ_z / 4 := hr_le_r0.trans ((min_le_right _ _).trans (min_le_left _ _))
          nlinarith
        have h1 : |zDeriv X' (blockIdx n p ν k) i (r • y) - U (blockIdx n p ν k) i| ≤ δ_det / 2 :=
          hρ_z hrx_dist (blockIdx n p ν k) i
        have h2 : |d1 i u_flat y (Fin.natAdd p (blockIdx n p ν k))| ≤ δ_det / 4 :=
          (norm_zDeriv_le_control1 ((hu_flat_small y).mono (by omega) le_rfl) _ i).trans (min_le_right _ _)
        have h3 : |d1 i u y (Fin.natAdd p (blockIdx n p ν k))| ≤ δ_det / 4 :=
          norm_zDeriv_le_control1 ((hu_small y).mono (by omega) le_rfl) _ i
        change |zDeriv (X_flat + u) (blockIdx n p ν k) i y - U (blockIdx n p ν k) i| ≤ δν ν
        rw [hzd]
        have htri : |zDeriv X' (blockIdx n p ν k) i (r • y) +
            d1 i u_flat y (Fin.natAdd p (blockIdx n p ν k)) +
            d1 i u y (Fin.natAdd p (blockIdx n p ν k)) - U (blockIdx n p ν k) i| ≤
            |zDeriv X' (blockIdx n p ν k) i (r • y) - U (blockIdx n p ν k) i| +
            |d1 i u_flat y (Fin.natAdd p (blockIdx n p ν k))| +
            |d1 i u y (Fin.natAdd p (blockIdx n p ν k))| := by
          have heq : zDeriv X' (blockIdx n p ν k) i (r • y) +
              d1 i u_flat y (Fin.natAdd p (blockIdx n p ν k)) +
              d1 i u y (Fin.natAdd p (blockIdx n p ν k)) - U (blockIdx n p ν k) i =
              (zDeriv X' (blockIdx n p ν k) i (r • y) - U (blockIdx n p ν k) i) +
              d1 i u_flat y (Fin.natAdd p (blockIdx n p ν k)) +
              d1 i u y (Fin.natAdd p (blockIdx n p ν k)) := by ring
          rw [heq]
          exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
        have hle := hδ_det_le ν
        linarith
      exact mul_ne_zero hM_det hAinv_det
  · intro x hx
    rw [hreal x hx]
    ext i j
    unfold weightedPullbackMat gs pullbackMat
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Equiv.sum_comp (blockEquiv n p hn), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [blockEquiv, Equiv.coe_fn_mk, conformalAssignment_blockIdx, ψ, f]

theorem universal_local_grouped_pullbacks : UniversalLocalGroupedPullbacks := by
  intro n p q hn hq hdim g x₀ hg hg_symm hg_pd
  let d : ℕ := ∑ ν : Fin p, q ν
  let e : (Σ ν : Fin p, Fin (q ν)) ≃ Fin d :=
    Fintype.equivFinOfCardEq (by simp [d])
  let c : Assignment p d := fun r => some (e.symm r).1
  have hc : Used c := fun ν =>
    ⟨e ⟨ν, ⟨0, hq ν⟩⟩, by simp [c]⟩
  have hdim' : symDim n 2 + n ≤ p + d := by
    have hsum : ∑ ν : Fin p, (q ν + 1) = d + p := by
      simp [d, Finset.sum_add_distrib]
    omega
  obtain ⟨O, hO_open, hx₀_O, w, z, hw_sm, hz_sm, hw_pos, hreal⟩ :=
    universal_local_weighted_pullbacks n p d c hn hc hdim' g x₀ hg hg_symm hg_pd
  let ψ : Fin p → R n → ℝ := fun ν x => w x ν
  let f : ∀ ν : Fin p, R n → R (q ν) := fun ν x k => z x (e ⟨ν, k⟩)
  refine ⟨O, hO_open, hx₀_O, ψ, f, ?_, ?_, fun ν x hx => hw_pos x hx ν, ?_⟩
  · intro ν; exact (contDiff_apply ℝ ℝ ν).comp hw_sm
  · intro ν; exact contDiff_pi.mpr fun k => (contDiff_apply ℝ ℝ (e ⟨ν, k⟩)).comp hz_sm
  · intro x hx
    rw [hreal x hx]
    ext i j
    unfold weightedPullbackMat pullbackMat
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Equiv.sum_comp e, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [c, Equiv.symm_apply_apply, ψ, f]

theorem universal_local_nash_decomposition : UniversalLocalNashDecomposition := by
  intro n q hn hdim g x₀ hg hg_symm hg_pd
  let c : Assignment q q := fun r => some r
  have hc : Used c := fun i => ⟨i, rfl⟩
  have hdim' : symDim n 2 + n ≤ q + q := by omega
  obtain ⟨O, hO_open, hx₀_O, w, z, hw_sm, hz_sm, hw_pos, hreal⟩ :=
    universal_local_weighted_pullbacks n q q c hn hc hdim' g x₀ hg hg_symm hg_pd
  let ψ : Fin q → R n → ℝ := fun ν x => w x ν
  let φ : Fin q → R n → ℝ := fun ν x => z x ν
  refine ⟨O, hO_open, hx₀_O, ψ, φ, ?_, ?_, fun ν x hx => hw_pos x hx ν, ?_⟩
  · intro ν; exact (contDiff_apply ℝ ℝ ν).comp hw_sm
  · intro ν; exact (contDiff_apply ℝ ℝ ν).comp hz_sm
  · intro x hx
    rw [hreal x hx]
    ext i j
    simp [weightedPullbackMat, c, ψ, φ]

end UniversalLocalTheorems

end ConformalDecomposition
end
