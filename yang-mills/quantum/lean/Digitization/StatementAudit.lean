module

public import Digitization

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Finset Real Topology Filter Matrix
open YMMassGap.SUNRigidity
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
open YMMassGap.QuantumRigidity.SUNPlaquetteComm
open Digitization.MultiLinkForm
open Digitization.GaugeGround
open Digitization.AgmonWeight
open Digitization.HardWall
open Digitization.LocalPrediction
open Digitization.BufferedEvolution
open Digitization.AlmostCommuting
open Digitization.GaugeCoordinates
open Digitization.BoundaryPacking
open Digitization.ChargedMatter
open Digitization.CoreEquivalence
open Digitization.ConcreteShellSystem
open Digitization.OperatorLiebRobinson

namespace Digitization.StatementAudit

def unitSquarePlaquette : Plaquette 4 where
  links := fun j => ⟨j, false⟩
  distinct := fun _ _ h => h

def unitSquareGaugeLattice : GaugeLattice 2 4 4 1 where
  model := ⟨fun _ => unitSquarePlaquette⟩
  src := fun e => e
  dst := fun e => ⟨(e.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
  closed01 := fun p => by fin_cases p; rfl
  closed12 := fun p => by fin_cases p; rfl
  closed23 := fun p => by fin_cases p; rfl
  closed30 := fun p => by fin_cases p; rfl

def unitSquareHiggsLattice : HiggsLattice 2 4 4 1 where
  gauge := unitSquareGaugeLattice
  noLoop := fun e => by fin_cases e <;> decide
  plaqDeg := 1
  plaqDeg_bound := fun e => by
    unfold PlaquetteModel.linkDegree
    fin_cases e <;> decide
  siteDeg := 2
  siteDeg_bound := fun x => by fin_cases x <;> decide

theorem unitSquare_nonvacuity :
    haveI : Fact (2 ≤ 2) := ⟨le_rfl⟩
    physBottom unitSquareGaugeLattice 1 1 = coreBottom unitSquareGaugeLattice.model 1 1 ∧
    unitSquareHiggsLattice.physCoreBottom 1 1 1 = unitSquareHiggsLattice.coreBottom 1 1 1 := by
  have : Fact (2 ≤ 2) := ⟨le_rfl⟩
  exact ⟨physBottom_eq_coreBottom unitSquareGaugeLattice zero_le_one zero_le_one,
    higgs_physCoreBottom_eq_coreBottom unitSquareHiggsLattice zero_lt_one zero_lt_one zero_lt_one⟩

private def e2Proj0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then v.ofLp 0 else 0)
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

private def e2Proj1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 2 => if i = 1 then v.ofLp 1 else 0)
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

private def e2Swap : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then v.ofLp 1 else v.ofLp 0)
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

private theorem e2_inner_eq (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = starRingEnd ℂ (x.ofLp 0) * y.ofLp 0 + starRingEnd ℂ (x.ofLp 1) * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private theorem e2_norm_sq (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private theorem e2Proj0_sa : IsSelfAdjoint e2Proj0 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp [e2_inner_eq, e2Proj0]

private theorem e2Proj1_sa : IsSelfAdjoint e2Proj1 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp [e2_inner_eq, e2Proj1]

private theorem e2Swap_sa : IsSelfAdjoint e2Swap := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp [e2_inner_eq, e2Swap, add_comm]

private theorem e2Swap_norm_le : ‖e2Swap‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have hsq : ‖e2Swap v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [e2_norm_sq, e2_norm_sq]
    simp [e2Swap, add_comm]
  have heq : ‖e2Swap v‖ = ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v), hsq]
  linarith [norm_nonneg v]

private theorem e2_pos_form (u : EuclideanSpace ℂ (Fin 2)) :
    (⟪u, e2Proj1 u⟫_ℂ).re ≤ (⟪u, e2Proj1 u + e2Swap u + u⟫_ℂ).re ∧
    0 ≤ (⟪u, e2Proj1 u + e2Swap u + u⟫_ℂ).re := by
  have h1 : (⟪u, e2Proj1 u⟫_ℂ).re = ‖u.ofLp 1‖ ^ 2 := by
    rw [e2_inner_eq]
    simp [e2Proj1, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm, -Complex.ofReal_pow]
  have h2 : (⟪u, e2Proj1 u + e2Swap u + u⟫_ℂ).re =
      ‖u.ofLp 0 + u.ofLp 1‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 := by
    rw [e2_inner_eq]
    simp only [PiLp.add_apply, e2Proj1, e2Swap, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Fin.isValue, zero_ne_one,
      one_ne_zero, zero_add]
    have hre : (starRingEnd ℂ (u.ofLp 0) * (u.ofLp 1 + u.ofLp 0) +
        starRingEnd ℂ (u.ofLp 1) * (u.ofLp 1 + u.ofLp 0 + u.ofLp 1)).re =
        ((u.ofLp 0 + u.ofLp 1).re ^ 2 + (u.ofLp 0 + u.ofLp 1).im ^ 2) +
        ((u.ofLp 1).re ^ 2 + (u.ofLp 1).im ^ 2) := by
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hn01 : ‖u.ofLp 0 + u.ofLp 1‖ ^ 2 = (u.ofLp 0 + u.ofLp 1).re ^ 2 + (u.ofLp 0 + u.ofLp 1).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hn1 : ‖u.ofLp 1‖ ^ 2 = (u.ofLp 1).re ^ 2 + (u.ofLp 1).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linarith
  rw [h1, h2]
  exact ⟨by linarith [sq_nonneg ‖u.ofLp 0 + u.ofLp 1‖], by positivity⟩

theorem shellSystem_nonvacuity :
    ∃ sys : ShellSystem (EuclideanSpace ℂ (Fin 2)) 1 1,
      sys.T 0 ≠ 0 ∧ sys.V 0 ≠ 0 ∧ sys.J = 1 := by
  let j0 : Fin 1 → ℕ := fun _ => 0
  let j1 : Fin 1 → ℕ := fun _ => 1
  have hj01 : j0 ≠ j1 := fun h => by
    have := congrFun h 0
    simp [j0, j1] at this
  have hP0_idem : e2Proj0 * e2Proj0 = e2Proj0 := by
    ext v i; fin_cases i <;> simp [e2Proj0]
  have hP1_idem : e2Proj1 * e2Proj1 = e2Proj1 := by
    ext v i; fin_cases i <;> simp [e2Proj1]
  have hP01 : e2Proj0 * e2Proj1 = 0 := by
    ext v i; fin_cases i <;> simp [e2Proj0, e2Proj1]
  have hP10 : e2Proj1 * e2Proj0 = 0 := by
    ext v i; fin_cases i <;> simp [e2Proj0, e2Proj1]
  have hS00 : ∀ v, e2Proj0 (e2Swap (e2Proj0 v)) = 0 := fun v => by
    ext i; fin_cases i <;> simp [e2Proj0, e2Swap]
  have hS11 : ∀ v, e2Proj1 (e2Swap (e2Proj1 v)) = 0 := fun v => by
    ext i; fin_cases i <;> simp [e2Proj1, e2Swap]
  refine ⟨{
    g := 1
    hg0 := zero_lt_one
    hg1 := le_rfl
    kMax := 1
    J := 1
    supp := fun _ => Finset.univ
    hsupp := fun _ => by decide
    hdeg := fun x => by fin_cases x; decide
    shells := {j0, j1}
    Q := fun j => if j = j0 then e2Proj0 else if j = j1 then e2Proj1 else 0
    Q_sa := fun j => by
      split_ifs
      · exact e2Proj0_sa
      · exact e2Proj1_sa
      · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y; simp
    Q_idem := fun j => by
      split_ifs
      · exact hP0_idem
      · exact hP1_idem
      · simp
    Q_orth := fun j j' hne => by
      by_cases h1 : j = j0
      · by_cases h2 : j' = j0
        · exact absurd (h1.trans h2.symm) hne
        · by_cases h3 : j' = j1
          · simp [h1, h3, hj01.symm, hP01]
          · simp [h1, h2, h3]
      · by_cases h2 : j = j1
        · by_cases h3 : j' = j0
          · simp [h2, h3, hj01.symm, hP10]
          · by_cases h4 : j' = j1
            · exact absurd (h2.trans h4.symm) hne
            · simp [h2, h3, h4]
        · simp [h1, h2]
    Q_sum := fun v => by
      rw [Finset.sum_pair hj01]
      simp only [↓reduceIte, hj01.symm]
      ext i; fin_cases i <;> simp [e2Proj0, e2Proj1]
    T := fun _ => e2Proj1
    T_sa := fun _ => e2Proj1_sa
    T_diag := fun _ j => by
      split_ifs
      · rw [hP01, hP10]
      · rfl
      · simp
    T_lower := fun e j v => by
      split_ifs with h1 h2
      · subst h1
        have h0 : e2Proj1 (e2Proj0 v) = 0 := congrArg (fun L => L v) hP10
        rw [h0, inner_zero_right]; simp [j0]
      · subst h2
        have h1 : ‖e2Proj1 v‖ ^ 2 = ‖v.ofLp 1‖ ^ 2 := by rw [e2_norm_sq]; simp [e2Proj1]
        have h2 : (⟪e2Proj1 v, e2Proj1 (e2Proj1 v)⟫_ℂ).re = ‖v.ofLp 1‖ ^ 2 := by
          rw [e2_inner_eq]
          simp [e2Proj1, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm, -Complex.ofReal_pow]
        rw [h1, h2]; simp [j1]
      · simp
    T_upper := fun e j v => by
      split_ifs with h1 h2
      · subst h1
        have h0 : e2Proj1 (e2Proj0 v) = 0 := congrArg (fun L => L v) hP10
        rw [h0, inner_zero_right]; simp
      · subst h2
        have h1 : ‖e2Proj1 v‖ ^ 2 = ‖v.ofLp 1‖ ^ 2 := by rw [e2_norm_sq]; simp [e2Proj1]
        have h2 : (⟪e2Proj1 v, e2Proj1 (e2Proj1 v)⟫_ℂ).re = ‖v.ofLp 1‖ ^ 2 := by
          rw [e2_inner_eq]
          simp [e2Proj1, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm, -Complex.ofReal_pow]
        rw [h1, h2]; simp [j1]; nlinarith [sq_nonneg ‖v.ofLp 1‖]
      · simp
    V := fun _ => e2Swap
    V_sa := fun _ => e2Swap_sa
    V_norm := fun _ => e2Swap_norm_le
    V_band := fun _ j j' v hne => by
      refine ⟨fun e _ => ?_, fun e he => absurd (Finset.mem_univ e) he⟩
      by_cases h1 : j = j0
      · subst h1
        by_cases h2 : j' = j0
        · subst h2; simp [hS00] at hne
        · by_cases h3 : j' = j1
          · subst h3; simp [j0, j1]
          · simp [h2, h3] at hne
      · by_cases h2 : j = j1
        · subst h2
          by_cases h3 : j' = j0
          · subst h3; simp [j0, j1]
          · by_cases h4 : j' = j1
            · subst h4; simp [hj01.symm, hS11] at hne
            · simp [hj01.symm, h3, h4] at hne
        · simp [h1, h2] at hne
    E0 := -1
    C0 := 0
    hC0 := le_rfl
    A := e2Proj1 + e2Swap + 1
    A_def := fun v => by simp
    freezing := fun S u => by
      have hpos := e2_pos_form u
      by_cases h0 : (0 : Fin 1) ∈ S
      · have hS : S = Finset.univ := by
          ext e; fin_cases e; simpa using h0
        rw [hS, Fin.sum_univ_one]
        simpa using hpos.1
      · have hS : S = ∅ := by
          ext e; fin_cases e; simpa using h0
        rw [hS, Finset.sum_empty]
        simpa using hpos.2 }, ?_, ?_, rfl⟩
  · intro h
    have hv := congrArg (fun L => (L (WithLp.toLp 2 ![0, 1])).ofLp 1) h
    simp [e2Proj1] at hv
  · intro h
    have hv := congrArg (fun L => (L (WithLp.toLp 2 ![1, 0])).ofLp 1) h
    simp [e2Swap] at hv

theorem higgsShellSystem_nonvacuity :
    ∃ sys : HiggsShellSystem (EuclideanSpace ℂ (Fin 2)) 1 1,
      sys.T 0 ≠ 0 ∧ sys.V 0 ≠ 0 ∧ sys.Jp 0 = 1 ∧ sys.Jstep = 1 := by
  let j0 : Fin 1 → ℕ := fun _ => 0
  let j1 : Fin 1 → ℕ := fun _ => 1
  have hj01 : j0 ≠ j1 := fun h => by
    have := congrFun h 0
    simp [j0, j1] at this
  have hP0_idem : e2Proj0 * e2Proj0 = e2Proj0 := by
    ext v i; fin_cases i <;> simp [e2Proj0]
  have hP1_idem : e2Proj1 * e2Proj1 = e2Proj1 := by
    ext v i; fin_cases i <;> simp [e2Proj1]
  have hP01 : e2Proj0 * e2Proj1 = 0 := by
    ext v i; fin_cases i <;> simp [e2Proj0, e2Proj1]
  have hP10 : e2Proj1 * e2Proj0 = 0 := by
    ext v i; fin_cases i <;> simp [e2Proj0, e2Proj1]
  have hS00 : ∀ v, e2Proj0 (e2Swap (e2Proj0 v)) = 0 := fun v => by
    ext i; fin_cases i <;> simp [e2Proj0, e2Swap]
  have hS11 : ∀ v, e2Proj1 (e2Swap (e2Proj1 v)) = 0 := fun v => by
    ext i; fin_cases i <;> simp [e2Proj1, e2Swap]
  refine ⟨{
    k := fun _ => 1
    Jp := fun _ => 1
    kMax := 1
    Jstep := 1
    kUpper := 1
    C_coup := 1
    C0 := 0
    hk0 := fun _ => zero_lt_one
    hk_ub := fun _ => le_rfl
    hkUpper := zero_lt_one
    hJp0 := fun _ => zero_le_one
    hC_coup := zero_lt_one
    hC0 := le_rfl
    supp := fun _ => Finset.univ
    hsupp := fun _ => by decide
    hdeg := fun x => by fin_cases x; decide
    hcoup := fun _ _ _ => by norm_num
    shells := {j0, j1}
    Q := fun j => if j = j0 then e2Proj0 else if j = j1 then e2Proj1 else 0
    Q_sa := fun j => by
      split_ifs
      · exact e2Proj0_sa
      · exact e2Proj1_sa
      · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y; simp
    Q_idem := fun j => by
      split_ifs
      · exact hP0_idem
      · exact hP1_idem
      · simp
    Q_orth := fun j j' hne => by
      by_cases h1 : j = j0
      · by_cases h2 : j' = j0
        · exact absurd (h1.trans h2.symm) hne
        · by_cases h3 : j' = j1
          · simp [h1, h3, hj01.symm, hP01]
          · simp [h1, h2, h3]
      · by_cases h2 : j = j1
        · by_cases h3 : j' = j0
          · simp [h2, h3, hj01.symm, hP10]
          · by_cases h4 : j' = j1
            · exact absurd (h2.trans h4.symm) hne
            · simp [h2, h3, h4]
        · simp [h1, h2]
    Q_sum := fun v => by
      rw [Finset.sum_pair hj01]
      simp only [↓reduceIte, hj01.symm]
      ext i; fin_cases i <;> simp [e2Proj0, e2Proj1]
    T := fun _ => e2Proj1
    T_sa := fun _ => e2Proj1_sa
    T_diag := fun _ j => by
      split_ifs
      · rw [hP01, hP10]
      · rfl
      · simp
    T_lower := fun i j v => by
      split_ifs with h1 h2
      · subst h1
        have h0 : e2Proj1 (e2Proj0 v) = 0 := congrArg (fun L => L v) hP10
        rw [h0, inner_zero_right]; simp [j0]
      · subst h2
        have h1 : ‖e2Proj1 v‖ ^ 2 = ‖v.ofLp 1‖ ^ 2 := by rw [e2_norm_sq]; simp [e2Proj1]
        have h2 : (⟪e2Proj1 v, e2Proj1 (e2Proj1 v)⟫_ℂ).re = ‖v.ofLp 1‖ ^ 2 := by
          rw [e2_inner_eq]
          simp [e2Proj1, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm, -Complex.ofReal_pow]
        rw [h1, h2]; simp [j1]
      · simp
    V := fun _ => e2Swap
    V_sa := fun _ => e2Swap_sa
    V_norm := fun _ => e2Swap_norm_le
    V_band := fun _ j j' v hne => by
      refine ⟨fun i _ => ?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
      by_cases h1 : j = j0
      · subst h1
        by_cases h2 : j' = j0
        · subst h2; simp [hS00] at hne
        · by_cases h3 : j' = j1
          · subst h3; simp [j0, j1]
          · simp [h2, h3] at hne
      · by_cases h2 : j = j1
        · subst h2
          by_cases h3 : j' = j0
          · subst h3; simp [j0, j1]
          · by_cases h4 : j' = j1
            · subst h4; simp [hj01.symm, hS11] at hne
            · simp [hj01.symm, h3, h4] at hne
        · simp [h1, h2] at hne
    E0 := -1
    A := e2Proj1 + e2Swap + 1
    A_def := fun v => by simp
    freezing := fun S u => by
      have hpos := e2_pos_form u
      by_cases h0 : (0 : Fin 1) ∈ S
      · have hS : S = Finset.univ := by
          ext e; fin_cases e; simpa using h0
        rw [hS, Fin.sum_univ_one]
        simpa using hpos.1
      · have hS : S = ∅ := by
          ext e; fin_cases e; simpa using h0
        rw [hS, Finset.sum_empty]
        simpa using hpos.2 }, ?_, ?_, rfl, rfl⟩
  · intro h
    have hv := congrArg (fun L => (L (WithLp.toLp 2 ![0, 1])).ofLp 1) h
    simp [e2Proj1] at hv
  · intro h
    have hv := congrArg (fun L => (L (WithLp.toLp 2 ![1, 0])).ofLp 1) h
    simp [e2Swap] at hv

private def matReTraceCLM (N : ℕ) (Y : Mat N) : Mat N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (Y * A).trace.re
      map_add' := fun A B => by simp [mul_add, Matrix.trace_add]
      map_smul' := fun r A => by
        simp only [RingHom.id_apply, smul_eq_mul, Matrix.mul_smul, Matrix.trace_smul,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }

theorem smoothIBPData_nonvacuity :
    ∃ D : SmoothIBPData 2 1,
      D.u (fun _ => 1) ≠ D.u (fun _ => ⟨-(1 : Mat 2), by
        refine ⟨?_, ?_⟩
        · simp [Matrix.mem_unitaryGroup_iff]
        · simp [Matrix.det_neg, Fintype.card_fin]⟩) ∧
      (∀ x, D.V x = deficit (x 0)) := by
  have : Fact (2 ≤ 2) := ⟨le_rfl⟩
  have hderiv_tr (Y : Mat 2) (a : Axis 2) (u : SUN 2) :
      HasDerivAt (fun t : ℝ => (Y * (axisPath 2 a t * u).val).trace.re)
        ((Y * ((sunLieBasis 2 a).val * u.val)).trace.re) 0 := by
    have h1 := (matReTraceCLM 2 Y).hasFDerivAt.comp_hasDerivAt 0
      ((lieFlow_deriv_zero (sunLieBasis 2 a)).mul_const u.val)
    have h2 := h1.tendsto_slope_zero
    rw [hasDerivAt_iff_tendsto_slope_zero]
    exact h2
  have hcont_tr (Y : Mat 2) : Continuous (fun x : Fin 1 → SUN 2 => (Y * (x 0).val).trace.re) :=
    (matReTraceCLM 2 Y).continuous.comp (continuous_subtypeVal.comp (continuous_apply 0))
  refine ⟨{
    g := 1
    hg := zero_lt_one
    u := fun x => ((1 : Mat 2) * (x 0).val).trace.re
    du := fun _ a x => ((sunLieBasis 2 a).val * (x 0).val).trace.re
    d2u := fun _ a x => (((sunLieBasis 2 a).val * (sunLieBasis 2 a).val) * (x 0).val).trace.re
    V := fun x => 1 - ((1 : Mat 2) * (x 0).val).trace.re / 2
    dV := fun _ a x => -(((sunLieBasis 2 a).val * (x 0).val).trace.re) / 2
    d2V := fun _ a x => -((((sunLieBasis 2 a).val * (sunLieBasis 2 a).val) * (x 0).val).trace.re) / 2
    hu_cont := hcont_tr 1
    hdu_cont := fun _ a => hcont_tr (sunLieBasis 2 a).val
    hd2u_cont := fun _ a => hcont_tr ((sunLieBasis 2 a).val * (sunLieBasis 2 a).val)
    hV_cont := continuous_const.sub ((hcont_tr 1).div_const 2)
    hdV_cont := fun _ a => ((hcont_tr (sunLieBasis 2 a).val).neg).div_const 2
    hd2V_cont := fun _ a => ((hcont_tr ((sunLieBasis 2 a).val * (sunLieBasis 2 a).val)).neg).div_const 2
    hu_deriv := fun e a x => by
      fin_cases e
      simpa [Function.update, one_mul] using hderiv_tr 1 a (x 0)
    hdu_deriv := fun e a x => by
      fin_cases e
      simpa [Function.update, mul_assoc] using hderiv_tr (sunLieBasis 2 a).val a (x 0)
    hV_deriv := fun e a x => by
      fin_cases e
      have h1 := ((hderiv_tr 1 a (x 0)).div_const 2).const_sub 1
      simpa [Function.update, one_mul, neg_div] using h1
    hdV_deriv := fun e a x => by
      fin_cases e
      have h1 := ((hderiv_tr (sunLieBasis 2 a).val a (x 0)).neg).div_const 2
      simpa [Function.update, mul_assoc] using h1 }, ?_, ?_⟩
  · norm_num [Matrix.trace, Fin.sum_univ_two]
  · intro x
    simp [deficit, normTrace]

example (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M P k : ℕ} (L : PlaquetteModel N M P),
      (∀ e, L.linkDegree e ≤ k) → ∀ (g : ℝ), 0 < g → g ≤ 1 →
      ∀ (S : Finset (Fin M)) (f : ComplexMultiState N M),
        g ^ 2 * complexSubsetKin S f ≤
          complexMultiEnergy L (g ^ 2) (g ^ 2)⁻¹ f -
            complexMultiBottom L (g ^ 2) (g ^ 2)⁻¹ * complexMultiMass f +
          C * (S.card : ℝ) * Real.sqrt (1 + (k : ℝ)) * complexMultiMass f :=
  weak_coupling_simultaneous_freezing N

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P : ℕ} (sys : ShellSystem H M P) (Win : Submodule ℂ H) [FiniteDimensional ℂ Win]
    (E : ℝ) (hE : 0 ≤ E)
    (hWin_inv : ∀ ψ ∈ Win, sys.A ψ ∈ Win)
    (hWin_norm : ∀ ψ ∈ Win, ‖sys.A ψ‖ ≤ E * ‖ψ‖)
    (S : Finset (Fin M)) (b : ℝ) :
    let α := sys.agmonAlpha
    let W := sys.diagWeight (sys.agmonWeight S α b)
    let C1 := sys.C0 + 1
    ∀ φ ∈ Win, ‖W φ‖ ≤ Real.sqrt 2 * Real.exp (2 * α * (E + C1 * (S.card : ℝ))) * ‖φ‖ :=
  sys.agmon_uniform_bound Win E hE hWin_inv hWin_norm S b

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P : ℕ} (sys : ShellSystem H M P) (Win : Submodule ℂ H) [FiniteDimensional ℂ Win]
    (E : ℝ) (hE : 0 ≤ E)
    (hWin_inv : ∀ ψ ∈ Win, sys.A ψ ∈ Win)
    (hWin_norm : ∀ ψ ∈ Win, ‖sys.A ψ‖ ≤ E * ‖ψ‖)
    (e : Fin M) (R : ℝ) (hR : 0 ≤ R) (φ : H) (hφ : φ ∈ Win) :
    let α := sys.agmonAlpha
    let C1 := sys.C0 + 1
    let K_α := 2 + 12 / α + 576 / α ^ 2
    let Excess := sys.shells.filter fun j => R < sys.g * ((j e : ℝ) + 1)
    let P_exc : H →L[ℂ] H := ∑ j ∈ Excess, sys.Q j
    (‖sys.T e φ‖ ≤ Real.sqrt 2 * K_α * Real.exp (2 * α * (E + C1)) * ‖φ‖) ∧
    (‖(sys.T e - (R ^ 2 : ℂ) • (1 : H →L[ℂ] H)) (P_exc φ)‖ ≤
      Real.sqrt 2 * K_α *
        Real.exp (2 * α * (E + C1) -
          (α / 2) * (sys.g ^ 2)⁻¹ * agmonF (sys.g * max (R - sys.g) 0)) * ‖φ‖) ∧
    (2 ≤ R →
      ‖(sys.T e - (R ^ 2 : ℂ) • (1 : H →L[ℂ] H)) (P_exc φ)‖ ≤
        Real.sqrt 2 * K_α *
          Real.exp (2 * α * (E + C1) - (α / 8) * (sys.g ^ 2)⁻¹ * agmonF (sys.g * R)) * ‖φ‖) :=
  sys.single_link_moment_and_excess_tail Win E hE hWin_inv hWin_norm e R hR φ hφ

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P : ℕ} (sys : ShellSystem H M P) (Win : Submodule ℂ H) [FiniteDimensional ℂ Win]
    (E L : ℝ) (hE : 0 ≤ E) (hL : 0 < L)
    (hWin_inv : ∀ ψ ∈ Win, sys.A ψ ∈ Win)
    (hWin_norm : ∀ ψ ∈ Win, ‖sys.A ψ‖ ≤ E * ‖ψ‖)
    (hA_sa : IsSelfAdjoint sys.A)
    (hA_nn : ∀ v : H, 0 ≤ (⟪v, sys.A v⟫_ℂ).re)
    (ψ w : H) (hψ : ψ ∈ Win)
    (P_L : H →L[ℂ] H)
    (hPL_def : P_L = sys.diagWeight fun j => if ∀ e : Fin M, (j e : ℝ) ≤ L then 1 else 0)
    (hw : P_L w = w)
    (hproj : ∀ v : H, P_L v = v → ⟪v, (sys.A + 1) w⟫_ℂ = ⟪v, (sys.A + 1) ψ⟫_ℂ) :
    let α := sys.agmonAlpha
    let C1 := sys.C0 + 1
    let D := (2 * sys.J + 1 : ℕ) ^ 4
    ‖ψ - w‖ ≤
      Real.sqrt (2 * ((M : ℝ) * (1 + E) + 256 * (D : ℝ) * (sys.J : ℝ) ^ 2 * ((P : ℝ) / (sys.g * L) ^ 2))) *
        Real.exp (2 * α * (E + C1) - α * (sys.g ^ 2)⁻¹ * agmonF (sys.g ^ 2 * max (L / 2 - (sys.J : ℝ)) 0)) *
        ‖ψ‖ :=
  hard_wall_form_error sys Win E L hE hL hWin_inv hWin_norm hA_sa hA_nn ψ w hψ P_L hPL_def hw hproj

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A A_L P_L Wproj : H →L[ℂ] H) (U : UnitaryGroup H A) (U_L : UnitaryGroup H A_L)
    (Win : Submodule ℂ H) (E ε_e : ℝ) (hE : 0 ≤ E) (hε_e : 0 ≤ ε_e)
    (hWin_A : ∀ φ ∈ Win, A φ ∈ Win)
    (hWin_U : ∀ t, ∀ φ ∈ Win, U.U t φ ∈ Win)
    (hWin_norm : ∀ φ ∈ Win, ‖A φ‖ ≤ E * ‖φ‖)
    (hPL_sa : IsSelfAdjoint P_L) (hPL_idem : P_L * P_L = P_L) (hPL_norm : ‖P_L‖ ≤ 1)
    (hPL_W : P_L * Wproj = Wproj)
    (hAL_W : ∀ φ : H, (A_L + 1) (Wproj φ) = P_L ((A + 1) φ))
    (hW_err : ∀ φ ∈ Win, ‖φ - Wproj φ‖ ≤ ε_e * ‖φ‖)
    (ψ : H) (hψ : ψ ∈ Win) (hψ_norm : ‖ψ‖ = 1) (t : ℝ) :
    ‖U_L.U t (P_L ψ) - U.U t ψ‖ ≤ (2 + |t| * (1 + E)) * ε_e ∧
    (0 < ‖P_L ψ‖ →
      ‖U_L.U t (((‖P_L ψ‖⁻¹ : ℝ) : ℂ) • P_L ψ) - U.U t ψ‖ ≤ (3 + |t| * (1 + E)) * ε_e) :=
  hard_wall_duhamel_error A A_L P_L Wproj U U_L Win E ε_e hE hε_e hWin_A hWin_U hWin_norm
    hPL_sa hPL_idem hPL_norm hPL_W hAL_W hW_err ψ hψ hψ_norm t

example {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → Finset V) (Δ : ℕ) (hdeg : ∀ y, (adj y).card ≤ Δ)
    (X : Finset V) (d : V → ℕ)
    (hX : ∀ y ∈ X, d y = 0) (hstep : ∀ y, ∀ z ∈ adj y, d y ≤ d z + 1)
    (f : V → ℝ → ℝ) (B J : ℝ) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hf_cont : ∀ y, Continuous (f y))
    (hf_bdd : ∀ y t, 0 ≤ t → f y t ≤ B)
    (hf_int : ∀ y t, 0 ≤ t →
      f y t ≤ (if y ∈ X then B else 0) + J * ∑ z ∈ adj y, ∫ s in (0 : ℝ)..t, f z s) :
    ∀ (y : V) (t : ℝ), 0 ≤ t →
      f y t ≤ B * Real.exp (Real.exp 1 * (J * (Δ : ℝ) * t) - (d y : ℝ)) :=
  lieb_robinson_gronwall adj Δ hdeg X d hX hstep f B J hB hJ hf_cont hf_bdd hf_int

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : ℕ} (H_g H_r O : H →L[ℂ] H)
    (T C_cap : Fin M → H →L[ℂ] H)
    (U_g : UnitaryGroup H H_g) (U_r : UnitaryGroup H H_r)
    (hHg_sa : IsSelfAdjoint H_g) (hHr_sa : IsSelfAdjoint H_r) (hO_sa : IsSelfAdjoint O)
    (hT_sa : ∀ e, IsSelfAdjoint (T e)) (hC_sa : ∀ e, IsSelfAdjoint (C_cap e))
    (Λ_r S_r : Finset (Fin M)) (hsub : Λ_r ⊆ S_r)
    (hdiff : H_g - H_r = ∑ e ∈ Λ_r, (T e - C_cap e) + ∑ e ∈ Λ_rᶜ, T e)
    (τ_half : ℝ → H →L[ℂ] H) (hO_norm : ‖O‖ ≤ 1)
    (hfar_comm : ∀ (e : Fin M), e ∉ S_r → ∀ s : ℝ, Commute (T e) (U_r.U (-s) * O * U_r.U s))
    (hbdry_comm : ∀ (e : Fin M), e ∈ S_r \ Λ_r → ∀ s : ℝ, Commute (T e) (τ_half s))
    (ψ : H) (hψ : ‖ψ‖ = 1) (t : ℝ) (ht : 0 ≤ t)
    (err_int err_mom err_lr : ℝ)
    (herr_int : ∀ e ∈ Λ_r, ∀ s ∈ Icc 0 t, ‖(T e - C_cap e) (U_g.U s ψ)‖ ≤ err_int)
    (herr_mom : ∀ e ∈ S_r \ Λ_r, ∀ s ∈ Icc 0 t, ‖T e (U_g.U s ψ)‖ ≤ err_mom)
    (herr_lr : ∀ s ∈ Icc 0 t, ‖U_r.U (-s) * O * U_r.U s - τ_half s‖ ≤ err_lr) :
    |(⟪U_g.U t ψ, O (U_g.U t ψ)⟫_ℂ - ⟪ψ, (U_r.U (-t) * O * U_r.U t) ψ⟫_ℂ).re| ≤
      2 * t * ((Λ_r.card : ℝ) * err_int + ((S_r \ Λ_r).card : ℝ) * err_mom * err_lr) :=
  weak_duhamel_local_comparison H_g H_r O T C_cap U_g U_r hHg_sa hHr_sa hO_sa hT_sa hC_sa
    Λ_r S_r hsub hdiff τ_half hO_norm hfar_comm hbdry_comm ψ hψ t ht err_int err_mom err_lr
    herr_int herr_mom herr_lr

example {H1 H2 : Type*} [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]
    [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2]
    (J : H1 →L[ℂ] H2) (hJ_norm : ‖J‖ ≤ 1)
    (Band : ℕ → Submodule ℂ H1)
    (H_cap : H1 →L[ℂ] H1) (H_grid : H2 →L[ℂ] H2)
    (b b0 m : ℕ) (hbuf : b0 + m ≤ b)
    (hstep : ∀ k < b, ∀ f ∈ Band k, H_cap f ∈ Band (k + 1))
    (hinter : ∀ k < b, ∀ f ∈ Band k, H_grid (J f) = J (H_cap f))
    (Λ : ℝ) (hΛ1 : ‖H_cap‖ ≤ Λ) (hΛ2 : ‖H_grid‖ ≤ Λ)
    (t : ℝ) (hm : 2 * Real.exp 1 * (|t| * Λ) ≤ (m : ℝ))
    (f : H1) (hf : f ∈ Band b0) :
    (∀ k ≤ m, (H_grid ^ k) (J f) = J ((H_cap ^ k) f)) ∧
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_grid) (J f) -
      J (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_cap) f)‖ ≤
      4 * (1 / 2 : ℝ) ^ m * ‖f‖ :=
  buffered_full_grid_taylor_agreement J hJ_norm Band H_cap H_grid b b0 m hbuf
    hstep hinter Λ hΛ1 hΛ2 t hm f hf

example (k : ℕ) :
    ∀ (n : ℕ) (U : Fin k → Matrix.unitaryGroup (Fin n) ℂ) (δ : ℝ),
      0 ≤ δ →
      (∀ a b : Fin k, ‖(U a).val * (U b).val - (U b).val * (U a).val‖ ≤ δ) →
      ∃ V : Fin k → Matrix.unitaryGroup (Fin n) ℂ,
        (∀ a b : Fin k, (V a).val * (V b).val = (V b).val * (V a).val) ∧
        (∀ a : Fin k, ‖(V a).val - (U a).val‖ ≤ approxConst k n * Real.sqrt δ) :=
  almost_commuting_unitary_approx k

example (k N : ℕ) (hN : 1 ≤ N)
    (U : Fin k → SUN N) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hcomm : ∀ a b : Fin k, ‖(U a).val * (U b).val - (U b).val * (U a).val‖ ≤ δ) :
    ∃ V : Fin k → SUN N,
      (∀ a b : Fin k, (V a).val * (V b).val = (V b).val * (V a).val) ∧
      (∀ a : Fin k, ‖(V a).val - (U a).val‖ ≤ (1 + Real.pi / 2) * approxConst k N * Real.sqrt δ) :=
  almost_commuting_sun_approx k N hN U δ hδ0 hcomm

example {N M : ℕ} [Fact (2 ≤ N)] (D : SmoothIBPData N M) :
    let μ := Measure.pi (fun _ : Fin M => sunHaar N)
    let Ku := fun x => -∑ e : Fin M, ∑ a : Axis N, D.d2u e a x
    let KV := fun x => -∑ e : Fin M, ∑ a : Axis N, D.d2V e a x
    let w2 := fun x => D.g⁻¹ ^ 2 * D.V x
    let Hu := fun x => D.g ^ 2 * Ku x + w2 x * D.u x
    ∫ x, (Hu x) ^ 2 ∂μ =
      ∫ x, (D.g ^ 2 * Ku x) ^ 2 ∂μ +
      ∫ x, (w2 x * D.u x) ^ 2 ∂μ +
      2 * ∫ x, w2 x * (∑ e : Fin M, ∑ a : Axis N, (D.g * D.du e a x) ^ 2) ∂μ +
      ∫ x, KV x * (D.u x) ^ 2 ∂μ :=
  energy_sq_ibp_identity D

example {N : ℕ} (X Y : sunLieAlgebra N) (g B : ℝ) (hg : 0 < g) (hB : 0 ≤ B)
    (hX : ‖X.val‖ ≤ B) (hY : ‖Y.val‖ ≤ B) (hsmall : Real.sqrt g * B ≤ 1) :
    let q1 : SUN N := lieFlow X (Real.sqrt g)
    let q2 : SUN N := lieFlow Y (Real.sqrt g)
    ‖q1.val * q2.val - q2.val * q1.val‖ ≤ 32 * B ^ 2 * g :=
  quartic_region_commutator_bound X Y g B hg hB hX hY hsmall

example (N b : ℕ) [Fact (2 ≤ N)] :
    ∃ c : ℝ, 0 < c ∧
      ∀ g : ℝ, 0 < g → g ≤ 1 / 8 →
        ∃ (K : ℕ) (pts : Fin K → (Fin (b - 1) → SUN N)),
          c * g ^ (-(((b - 1) * (N ^ 2 - 1) : ℕ) : ℝ)) ≤ (K : ℝ) ∧
          Pairwise fun i j =>
            Disjoint {x : Fin (b - 1) → SUN N | ∀ k, x k ∈ matrixBall (pts i k) g}
                     {x : Fin (b - 1) → SUN N | ∀ k, x k ∈ matrixBall (pts j k) g} :=
  boundary_ball_packing N b

example (N n : ℕ) (hN : 1 ≤ N) :
    let restr : MvPolynomial.restrictTotalDegree (Fin N × Fin N) ℂ n →ₗ[ℂ] (SUN N → ℂ) :=
      { toFun := fun p U => MvPolynomial.eval (fun idx : Fin N × Fin N => U.val idx.1 idx.2) p.1
        map_add' := fun p q => by funext U; simp
        map_smul' := fun c p => by funext U; simp }
    (N ≤ n → Module.finrank ℂ (LinearMap.range restr) ≤
      Nat.choose (n + N ^ 2) (N ^ 2) - Nat.choose (n - N + N ^ 2) (N ^ 2)) ∧
    (Module.finrank ℂ (LinearMap.range restr) : ℝ) ≤
      (N : ℝ) * ((n + N ^ 2 : ℕ) : ℝ) ^ (N ^ 2 - 1) :=
  sun_poly_restriction_dim_le N n hN

example {N V M P : ℕ} [Fact (2 ≤ N)] (G : HiggsLattice N V M P)
    {g γ J : ℝ} (hg : 0 < g) (hγ : 0 < γ) (hJ : 0 < J) :
    G.physCoreBottom g γ J = G.coreBottom g γ J :=
  higgs_physCoreBottom_eq_coreBottom G hg hγ hJ

example (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C_kin : ℝ, 0 ≤ C_kin ∧
      ∀ {V M P : ℕ} (G : HiggsLattice N V M P) {g γ J C0 : ℝ},
        0 < g → g ≤ 1 → 0 < γ → 1 ≤ J → J ≤ C0 * g⁻¹ ^ 2 → 0 ≤ C0 →
        ∀ (S : Finset (Fin (V + M))) (f : MultiLinkState N (V + M)),
          ∑ i ∈ S, G.energyCoeff g γ J i * linkKin i f ≤
            G.energy g γ J f - G.bottom g γ J * multiMass f +
              (4 * max 1 γ * C_kin +
                ((G.plaqDeg : ℝ) + C0 + (G.siteDeg : ℝ)) / (8 * (N : ℝ))) *
                (S.card : ℝ) * multiMass f :=
  higgs_simultaneous_freezing_large_J N

example {N V M P : ℕ} [Fact (2 ≤ N)] (G : HiggsLattice N V M P)
    {g γ J : ℝ} (hg0 : 0 < g) (hγ : 0 < γ) (hJ0 : 0 < J)
    (x : Fin V) (f : MultiLinkState N (V + M)) :
    (γ / J) * linkKin (siteIdx x) f ≤
      G.energy g γ J f - G.bottom g γ J * multiMass f +
        2 * J * (G.siteDeg : ℝ) * multiMass f :=
  higgs_site_deletion_concrete G hg0 hγ hJ0 x f

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P : ℕ} (sys : HiggsShellSystem H M P) (Win : Submodule ℂ H) [FiniteDimensional ℂ Win]
    (E : ℝ) (hE : 0 ≤ E)
    (hWin_inv : ∀ ψ ∈ Win, sys.A ψ ∈ Win)
    (hWin_norm : ∀ ψ ∈ Win, ‖sys.A ψ‖ ≤ E * ‖ψ‖)
    (S : Finset (Fin M)) (b : ℝ) :
    let α : ℝ := min (1 / (2 * ((sys.Jstep : ℝ) + 1)))
      (1 / (8 * ((sys.Jstep : ℝ) + 1) *
        Real.sqrt ((sys.C_coup * ((sys.kMax : ℝ) + 1) * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ)) *
          (1 + sys.kUpper * ((sys.Jstep : ℝ) + 1) ^ 2) + 1)))
    let W := sys.diagWeight (sys.agmonWeight S α b)
    let C1 := sys.C0 + 1
    ∀ φ ∈ Win, ‖W φ‖ ≤ Real.sqrt 2 * Real.exp (2 * α * (E + C1 * (S.card : ℝ))) * ‖φ‖ :=
  sys.agmon_uniform_bound Win E hE hWin_inv hWin_norm S b

example {N : ℕ} [Fact (2 ≤ N)] (lam : Fin N → ℕ)
    (hanti : Antitone lam) (hlast : lam ⟨N - 1, by have h : 2 ≤ N := Fact.out; omega⟩ = 0) :
    (lam ⟨0, by have h : 2 ≤ N := Fact.out; omega⟩ : ℝ) ^ 2 / 2 ≤ weylCasimir lam :=
  weylCasimir_ge_half_sq lam hanti hlast

example {N M : ℕ} [Fact (2 ≤ N)] (f : MultiLinkState N M)
    (Q1 Q2 : Cfg N M → ℝ) (hQ1 : Continuous Q1) (hQ2 : Continuous Q2) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧
      |∫ x, mollifyWave R f x ^ 2 ∂cfgHaar N M - multiMass f| ≤ η ∧
      |∫ x, Q1 x * mollifyWave R f x ^ 2 ∂cfgHaar N M - ∫ x, Q1 x * f.wave x ^ 2 ∂cfgHaar N M| ≤ η ∧
      |∫ x, Q2 x * mollifyWave R f x ^ 2 ∂cfgHaar N M - ∫ x, Q2 x * f.wave x ^ 2 ∂cfgHaar N M| ≤ η :=
  mollifyWave_simultaneous_approx f Q1 Q2 hQ1 hQ2 hη

example {N M : ℕ} [Fact (2 ≤ N)] {R : ℝ} (hR : 0 < R) (f : MultiLinkState N M) (e : Fin M) :
    linkKin e (mollifySmooth R hR f).toMultiLinkState ≤ linkKin e f :=
  mollifySmooth_linkKin_le hR f e

example {N M P : ℕ} [Fact (2 ≤ N)] (L : PlaquetteModel N M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    coreBottom L κ J = multiBottom L κ J :=
  coreBottom_eq_multiBottom L hκ hJ

example {N V M P : ℕ} [Fact (2 ≤ N)] (G : GaugeLattice N V M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    physBottom G κ J = multiBottom G.model κ J :=
  physBottom_eq_multiBottom G hκ hJ

example {N V M P : ℕ} [Fact (2 ≤ N)] (G : GaugeLattice N V M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    physBottom G κ J = complexMultiBottom G.model κ J :=
  physBottom_eq_complexMultiBottom G hκ hJ

example {N V M P : ℕ} [Fact (2 ≤ N)] (G : HiggsLattice N V M P)
    {g γ J : ℝ} (hg : 0 < g) (hγ : 0 < γ) (hJ : 0 < J) :
    G.coreBottom g γ J = G.bottom g γ J :=
  higgs_coreBottom_eq_bottom G hg hγ hJ

example {N V M P : ℕ} [Fact (2 ≤ N)] (G : HiggsLattice N V M P)
    {g γ J : ℝ} (hg : 0 < g) (hγ : 0 < γ) (hJ : 0 < J) :
    G.physCoreBottom g γ J = G.bottom g γ J :=
  higgs_physCoreBottom_eq_bottom G hg hγ hJ

example {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {K : Ω → Ω → ℝ} (hK_cont : Continuous (fun p : Ω × Ω => K p.1 p.2))
    (hK_symm : ∀ x y, K x y = K y x) (hK_pos : ∀ x y, 0 < K x y)
    {lam : ℝ}
    (hmax : ∀ u : Ω → ℝ, Continuous u →
      ∫ x, u x * (∫ y, K x y * u y ∂μ) ∂μ ≤ lam * ∫ x, u x ^ 2 ∂μ)
    {f : Ω → ℝ} (hf_cont : Continuous f) (hf_nz : ∃ x, f x ≠ 0)
    (hf_eig : ∀ x, ∫ y, K x y * f y ∂μ = lam * f x) :
    0 < lam ∧
    ((∀ x, 0 < f x) ∨ (∀ x, f x < 0)) ∧
    (∀ g : Ω → ℝ, Continuous g → (∀ x, ∫ y, K x y * g y ∂μ = lam * g x) →
      ∃ c : ℝ, ∀ x, g x = c * f x) ∧
    (∀ α : Ω ≃ₜ Ω, MeasurePreserving α μ μ →
      (∀ x y, K (α x) (α y) = K x y) → ∀ x, f (α x) = f x) :=
  positivity_improving_ground_unique_invariant hK_cont hK_symm hK_pos hmax hf_cont hf_nz hf_eig

example (N : ℕ) [Fact (2 ≤ N)] :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V M P d : ℕ} (G : GaugeLattice N V M P) (pid : Fin P) (idx : Fin 4)
        (e : Fin M), ((G.model.plaq pid).links idx).link = e →
        G.src e ≠ G.dst e →
        ∀ (ψ : Cfg N M → ℂ), Continuous ψ →
        (∀ h x, ψ (gaugeAct G.src G.dst h x) = ψ x) →
        (∫ x, ‖ψ x‖ ^ 2 ∂cfgHaar N M = 1) →
        ∀ (φ : Fin d → SUN N → ℂ), (∀ k, Continuous (φ k)) →
        (∀ k l, ∫ u : SUN N, star (φ k u) * φ l u ∂sunHaar N = if k = l then 1 else 0) →
        ∀ (A g η δ : ℝ), 0 < A → 0 < g → 0 ≤ δ →
        0 ≤ η → Real.sqrt δ < η →
        (∫ x, (G.model.plaq pid).deficit x * ‖ψ x‖ ^ 2 ∂cfgHaar N M ≤
          δ * (A * g) ^ 2 / (2 * (N : ℝ))) →
        η ^ 2 ≤ singleLinkProjNormSq e φ ψ →
        c * (η - Real.sqrt δ) ^ 2 * (A * g)⁻¹ ^ (N ^ 2 - 1) ≤ (d : ℝ) :=
  concrete_single_link_rank_lower_bound N

example (N : ℕ) [Fact (2 ≤ N)] :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V M P d : ℕ} (G : GaugeLattice N V M P) (pid : Fin P) (idx : Fin 4)
        (e : Fin M), ((G.model.plaq pid).links idx).link = e →
        G.src e ≠ G.dst e →
        ∀ (ψ : ComplexMultiState N M),
        (∀ h x, ψ.re.wave (gaugeAct G.src G.dst h x) = ψ.re.wave x ∧
          ψ.im.wave (gaugeAct G.src G.dst h x) = ψ.im.wave x) →
        complexMultiMass ψ = 1 →
        ∀ (φ : Fin d → SUN N → ℂ), (∀ k, Continuous (φ k)) →
        (∀ k l, ∫ u : SUN N, star (φ k u) * φ l u ∂sunHaar N = if k = l then 1 else 0) →
        ∀ (A g η Ewin : ℝ), 0 < A → 0 < g → 0 ≤ Ewin →
        0 ≤ η → Real.sqrt (2 * (N : ℝ) * Ewin / A ^ 2) < η →
        complexMultiEnergy G.model (g ^ 2) (g ^ 2)⁻¹ ψ ≤ Ewin →
        η ^ 2 ≤ singleLinkProjNormSq e φ (fun x => ⟨ψ.re.wave x, ψ.im.wave x⟩) →
        c * (η - Real.sqrt (2 * (N : ℝ) * Ewin / A ^ 2)) ^ 2 * (A * g)⁻¹ ^ (N ^ 2 - 1) ≤ (d : ℝ) :=
  concrete_energy_window_rank_lower_bound N

example (N M : ℕ) :
    (entryPolySubalgebra N M).topologicalClosure = ⊤ :=
  matrixPoly_dense_continuous N M

example {N B : ℕ} [Fact (2 ≤ N)] {f h : PolySpace N B} {lam mu : ℝ}
    (hf : polyCasimirLin B f = (lam : ℂ) • f)
    (hh : polyCasimirLin B h = (mu : ℂ) • h)
    (g : GenIdx N)
    (hne : ∫ u : SUN N, star (h.fn u) * (sunGen N g u * f.fn u) ∂sunHaar N ≠ 0) :
    |Real.sqrt mu - Real.sqrt lam| ≤ Real.sqrt (fundamentalCasimir N) :=
  casimir_tensor_shift_bound hf hh g hne

example {N M B : ℕ} [Fact (2 ≤ N)] (w : List (SignedLink M)) (hw : (w.map SignedLink.link).Nodup)
    (supp : Finset (Fin M)) (hsupp : ∀ e, e ∈ w.map SignedLink.link → e ∈ supp)
    (j j' : Fin M → ℕ) (v : MultiPolySpace N M B) :
    let W : Cfg N M → ℝ := fun x => 1 - normTrace (wordHol w x)
    have hW : Continuous W := continuous_const.sub (continuous_normTrace.comp (continuous_wordHol w))
    multiShellProj j' (multiPotOp W hW (multiShellProj j v)) ≠ 0 →
      (∀ e ∈ supp, |(j e : ℝ) - (j' e : ℝ)| ≤ (N : ℝ)) ∧ (∀ e ∉ supp, j e = j' e) :=
  wordDeficit_op_band w hw supp hsupp j j' v

example (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C_f : ℝ, 0 ≤ C_f ∧
      ∀ {M P k : ℕ} (L : PlaquetteModel N M P),
        (∀ e, L.linkDegree e ≤ k) →
        ∀ (B : ℕ) (g : ℝ), 0 < g → g ≤ 1 →
          ∃ sys : ShellSystem (MultiPolySpace N M B) M P,
            sys.g = g ∧ sys.kMax = k ∧ sys.J = N ∧
            sys.E0 = complexMultiBottom L (g ^ 2) (g ^ 2)⁻¹ ∧
            PlaquetteGalerkin L g sys ∧
            sys.C0 = C_f * Real.sqrt (1 + (k : ℝ)) :=
  plaquetteModel_shellSystem N

example (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C_kin : ℝ, 0 ≤ C_kin ∧
      ∀ {V M P : ℕ} (G : HiggsLattice N V M P) (B : ℕ) {g γ J C0_J : ℝ},
        0 < g → g ≤ 1 → 0 < γ → 1 ≤ J → J ≤ C0_J * g⁻¹ ^ 2 → 0 ≤ C0_J →
        ∃ sys : HiggsShellSystem (MultiPolySpace N (V + M) B) (V + M) (P + M),
          sys.Jstep = N ∧ sys.E0 = G.bottom g γ J ∧
          HiggsGalerkin G g γ J C0_J sys ∧
          sys.C0 = 4 * max 1 γ * C_kin +
            ((G.plaqDeg : ℝ) + C0_J + (G.siteDeg : ℝ)) / (8 * (N : ℝ)) :=
  higgsLattice_shellSystem N

example (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C_f : ℝ, 0 ≤ C_f ∧
      ∀ {M P k : ℕ} (L : PlaquetteModel N M P),
        (∀ e, L.linkDegree e ≤ k) →
        ∀ (B : ℕ) (g : ℝ), 0 < g → g ≤ 1 →
          ∃ sys : ShellSystem (MultiPolySpace N M B) M P,
            sys.g = g ∧ sys.kMax = k ∧ sys.J = N ∧
            sys.E0 = complexMultiBottom L (g ^ 2) (g ^ 2)⁻¹ ∧
            PlaquetteGalerkin L g sys ∧
            sys.C0 = C_f * Real.sqrt (1 + (k : ℝ)) ∧
            (∀ (Win : Submodule ℂ (MultiPolySpace N M B)) (E : ℝ), 0 ≤ E →
              (∀ ψ ∈ Win, plaquetteHamiltonian L B g ψ ∈ Win) →
              (∀ ψ ∈ Win, ‖plaquetteHamiltonian L B g ψ‖ ≤ E * ‖ψ‖) →
              (∀ (S : Finset (Fin M)) (b : ℝ) (φ : MultiPolySpace N M B), φ ∈ Win →
                ‖sys.diagWeight (sys.agmonWeight S sys.agmonAlpha b) φ‖ ≤
                  Real.sqrt 2 * Real.exp (2 * sys.agmonAlpha * (E + (sys.C0 + 1) * (S.card : ℝ))) * ‖φ‖) ∧
              (∀ (e : Fin M) (R : ℝ), 0 ≤ R → ∀ φ ∈ Win,
                let α := sys.agmonAlpha
                let C1 := sys.C0 + 1
                let K_α := 2 + 12 / α + 576 / α ^ 2
                let Excess := sys.shells.filter fun j => R < sys.g * ((j e : ℝ) + 1)
                let P_exc : MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B := ∑ j ∈ Excess, sys.Q j
                ‖sys.T e φ‖ ≤ Real.sqrt 2 * K_α * Real.exp (2 * α * (E + C1)) * ‖φ‖ ∧
                ‖(sys.T e - (R ^ 2 : ℂ) • (1 : MultiPolySpace N M B →L[ℂ] MultiPolySpace N M B)) (P_exc φ)‖ ≤
                  Real.sqrt 2 * K_α *
                    Real.exp (2 * α * (E + C1) -
                      (α / 2) * (sys.g ^ 2)⁻¹ * agmonF (sys.g * max (R - sys.g) 0)) * ‖φ‖)) :=
  plaquetteModel_concrete_agmon_bound N

example {N M P B k : ℕ} [Fact (2 ≤ N)] (L : PlaquetteModel N M P)
    (hdeg : ∀ e, L.linkDegree e ≤ k) {g E : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hE : 0 ≤ E)
    (Win : Submodule ℂ (MultiPolySpace N M B))
    (hinv : ∀ ψ ∈ Win, plaquetteHamiltonian L B g ψ ∈ Win)
    (hbound : ∀ ψ ∈ Win, ‖plaquetteHamiltonian L B g ψ‖ ≤ E * ‖ψ‖) :
    ∃ C : ℝ, ∀ e : Fin M, ∀ ψ ∈ Win, ‖multiKinOp (g ^ 2) e ψ‖ ≤ C * ‖ψ‖ := by
  obtain ⟨_, _, h⟩ := plaquetteModel_concrete_agmon_bound N
  obtain ⟨sys, _, _, _, _, hgal, _, hagmon⟩ := h L hdeg B g hg hg1
  let α := sys.agmonAlpha
  refine ⟨Real.sqrt 2 * (2 + 12 / α + 576 / α ^ 2) *
    Real.exp (2 * α * (E + (sys.C0 + 1))), fun e ψ hψ => ?_⟩
  simpa only [hgal.kinetic] using ((hagmon Win E hE hinv hbound).2 e 0 le_rfl ψ hψ).1

example (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C_kin : ℝ, 0 ≤ C_kin ∧
      ∀ {V M P : ℕ} (G : HiggsLattice N V M P) (B : ℕ) {g γ J C0_J : ℝ},
        0 < g → g ≤ 1 → 0 < γ → 1 ≤ J → J ≤ C0_J * g⁻¹ ^ 2 → 0 ≤ C0_J →
        ∃ sys : HiggsShellSystem (MultiPolySpace N (V + M) B) (V + M) (P + M),
          sys.Jstep = N ∧ sys.E0 = G.bottom g γ J ∧
          HiggsGalerkin G g γ J C0_J sys ∧
          sys.C0 = 4 * max 1 γ * C_kin +
            ((G.plaqDeg : ℝ) + C0_J + (G.siteDeg : ℝ)) / (8 * (N : ℝ)) ∧
          (∀ (Win : Submodule ℂ (MultiPolySpace N (V + M) B)) (E : ℝ), 0 ≤ E →
            (∀ ψ ∈ Win, higgsHamiltonian G B g γ J ψ ∈ Win) →
            (∀ ψ ∈ Win, ‖higgsHamiltonian G B g γ J ψ‖ ≤ E * ‖ψ‖) →
            ∀ (S : Finset (Fin (V + M))) (b : ℝ) (φ : MultiPolySpace N (V + M) B), φ ∈ Win →
              let α : ℝ := min (1 / (2 * ((sys.Jstep : ℝ) + 1)))
                (1 / (8 * ((sys.Jstep : ℝ) + 1) *
                  Real.sqrt ((sys.C_coup * ((sys.kMax : ℝ) + 1) * ((2 * sys.Jstep + 1 : ℕ) ^ 4 : ℝ)) *
                    (1 + sys.kUpper * ((sys.Jstep : ℝ) + 1) ^ 2) + 1)))
              ‖sys.diagWeight (sys.agmonWeight S α b) φ‖ ≤
                Real.sqrt 2 * Real.exp (2 * α * (E + (sys.C0 + 1) * (S.card : ℝ))) * ‖φ‖) :=
  higgsLattice_concrete_agmon_bound N

example {N : ℕ} [Fact (2 ≤ N)] :
    weylCasimir (fun i : Fin N => if i.val = 0 then 1 else 0) = fundamentalCasimir N :=
  weylCasimir_fundamental

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : ℝ → H →L[ℂ] H) (hG : Continuous G) {M : ℝ} (hM : 0 ≤ M)
    (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t s : ℝ) :
    dysonProp G t s = 1 + ∫ r in s..t, (-Complex.I) • (G r * dysonProp G r s) :=
  dysonProp_integral_eq G hG hM hG_bdd t s

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : ℝ → H →L[ℂ] H) (hG : Continuous G) {M : ℝ} (hM : 0 ≤ M)
    (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t s : ℝ) :
    HasDerivAt (fun u => dysonProp G u s) ((-Complex.I) • (G t * dysonProp G t s)) t :=
  dysonProp_hasDerivAt G hG hM hG_bdd t s

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : ℝ → H →L[ℂ] H) (hG : Continuous G) (hG_sa : ∀ r, IsSelfAdjoint (G r))
    {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t s : ℝ) (v : H) :
    ‖dysonProp G t s v‖ = ‖v‖ :=
  dysonProp_norm_apply G hG hG_sa hM hG_bdd t s v

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : ℝ → H →L[ℂ] H) (hG : Continuous G) (hG_sa : ∀ r, IsSelfAdjoint (G r))
    {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M)
    (W : ℝ → H →L[ℂ] H) (s : ℝ)
    (hW : ∀ r, HasDerivAt W ((-Complex.I) • (G r * W r)) r) (t : ℝ) :
    W t = dysonProp G t s * W s :=
  dysonProp_unique G hG hG_sa hM hG_bdd W s hW t

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : ℝ → H →L[ℂ] H) (hG : Continuous G) (hG_sa : ∀ r, IsSelfAdjoint (G r))
    {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t r s : ℝ) :
    dysonProp G t r * dysonProp G r s = dysonProp G t s :=
  dysonProp_comp G hG hG_sa hM hG_bdd t r s

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : ℝ → H →L[ℂ] H) (hG : Continuous G) (hG_sa : ∀ r, IsSelfAdjoint (G r))
    {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t s : ℝ) :
    ContinuousLinearMap.adjoint (dysonProp G t s) = dysonProp G s t :=
  dysonProp_adjoint G hG hG_sa hM hG_bdd t s

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (H0 : H →L[ℂ] H) (hH0 : IsSelfAdjoint H0) (t s : ℝ) :
    dysonProp (fun _ => H0) t s = NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H0) :=
  dysonProp_const H0 hH0 t s

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B C : H →L[ℂ] H) (hB : IsSelfAdjoint B) (hC : IsSelfAdjoint C) (t s : ℝ) :
    let H_I : ℝ → H →L[ℂ] H := fun r =>
      NormedSpace.exp ((Complex.I * (r : ℂ)) • B) * C *
        NormedSpace.exp ((-Complex.I * (r : ℂ)) • B)
    dysonProp H_I t s =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • B) *
        NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • (B + C)) *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • B) :=
  dysonProp_interaction_eq B C hB hC t s

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : ℝ → H →L[ℂ] H) (hG : Continuous G) {M : ℝ} (hM : 0 ≤ M)
    (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t s : ℝ) (m : ℕ)
    (hm : 2 * Real.exp 1 * (M * |t - s|) ≤ (m : ℝ)) :
    ‖dysonProp G t s - ∑ n ∈ Finset.range m, dysonTerm G n t s‖ ≤ 2 * (1 / 2 : ℝ) ^ m :=
  dysonProp_trunc_error G hG hM hG_bdd t s m hm

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G1 G2 : ℝ → H →L[ℂ] H)
    (hG1 : Continuous G1) (hG1_sa : ∀ r, IsSelfAdjoint (G1 r)) {M1 : ℝ} (hM1 : 0 ≤ M1)
    (hG1_bdd : ∀ r, ‖G1 r‖ ≤ M1)
    (hG2 : Continuous G2) (hG2_sa : ∀ r, IsSelfAdjoint (G2 r)) {M2 : ℝ} (hM2 : 0 ≤ M2)
    (hG2_bdd : ∀ r, ‖G2 r‖ ≤ M2)
    (t s : ℝ) (hst : s ≤ t) :
    ‖dysonProp G1 t s - dysonProp G2 t s‖ ≤ ∫ r in s..t, ‖G1 r - G2 r‖ :=
  dysonProp_diff_duhamel G1 G2 hG1 hG1_sa hM1 hG1_bdd hG2 hG2_sa hM2 hG2_bdd t s hst

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Type*} [Fintype V] [DecidableEq V]
    (H_term : V → ℝ → H →L[ℂ] H) (J0 : ℝ) (hJ0 : 0 ≤ J0)
    (hcont : ∀ z, Continuous (H_term z))
    (hsa : ∀ z r, IsSelfAdjoint (H_term z r))
    (hbdd : ∀ z r, ‖H_term z r‖ ≤ J0)
    (adj : V → Finset V) (Δ : ℕ) (hdeg : ∀ y, (adj y).card ≤ Δ)
    (hoverlap : ∀ y z, z ∉ adj y → ∀ r u, Commute (H_term z r) (H_term y u))
    (O : H →L[ℂ] H) (X : Finset V) (d : V → ℕ)
    (hO_comm : ∀ y ∉ X, ∀ u, Commute O (H_term y u))
    (hX : ∀ y ∈ X, d y = 0)
    (hstep : ∀ y, ∀ z ∈ adj y, d y ≤ d z + 1)
    (t s : ℝ) (hst : s ≤ t) :
    let H_tot : ℝ → H →L[ℂ] H := fun r => ∑ z : V, H_term z r
    ∀ y : V,
      ‖heisenbergProp H_tot t s O * H_term y s - H_term y s * heisenbergProp H_tot t s O‖ ≤
        2 * ‖O‖ * J0 * Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (d y : ℝ)) :=
  operator_lieb_robinson_local_term H_term J0 hJ0 hcont hsa hbdd adj Δ hdeg hoverlap O X d hO_comm
    hX hstep t s hst

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Type*} [Fintype V] [DecidableEq V]
    (H_term : V → ℝ → H →L[ℂ] H) (J0 : ℝ) (hJ0 : 0 ≤ J0)
    (hcont : ∀ z, Continuous (H_term z))
    (hsa : ∀ z r, IsSelfAdjoint (H_term z r))
    (hbdd : ∀ z r, ‖H_term z r‖ ≤ J0)
    (adj : V → Finset V) (Δ : ℕ) (hdeg : ∀ y, (adj y).card ≤ Δ)
    (hoverlap : ∀ y z, z ∉ adj y → ∀ r u, Commute (H_term z r) (H_term y u))
    (O B : H →L[ℂ] H) (X Y : Finset V) (d : V → ℕ)
    (hO_comm : ∀ y ∉ X, ∀ u, Commute O (H_term y u))
    (hB_comm : ∀ z ∉ Y, ∀ r, Commute (H_term z r) B)
    (hX : ∀ y ∈ X, d y = 0)
    (hstep : ∀ y, ∀ z ∈ adj y, d y ≤ d z + 1)
    (t s : ℝ) (hst : s ≤ t) :
    let H_tot : ℝ → H →L[ℂ] H := fun r => ∑ z : V, H_term z r
    ‖heisenbergProp H_tot t s O * B - B * heisenbergProp H_tot t s O‖ ≤
      ‖O * B - B * O‖ +
        4 * ‖O‖ * ‖B‖ * J0 * (t - s) *
          ∑ z ∈ Y, Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (d z : ℝ)) :=
  operator_lieb_robinson_commutator H_term J0 hJ0 hcont hsa hbdd adj Δ hdeg hoverlap O B X Y d
    hO_comm hB_comm hX hstep t s hst

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Type*} [Fintype V] [DecidableEq V]
    (H_term : V → ℝ → H →L[ℂ] H) (J0 : ℝ) (hJ0 : 0 ≤ J0)
    (hcont : ∀ z, Continuous (H_term z))
    (hsa : ∀ z r, IsSelfAdjoint (H_term z r))
    (hbdd : ∀ z r, ‖H_term z r‖ ≤ J0)
    (adj : V → Finset V) (Δ : ℕ) (hdeg : ∀ y, (adj y).card ≤ Δ)
    (hoverlap : ∀ y z, z ∉ adj y → ∀ r u, Commute (H_term z r) (H_term y u))
    (O : H →L[ℂ] H) (X S : Finset V) (d : V → ℕ)
    (hO_comm : ∀ y ∉ X, ∀ u, Commute O (H_term y u))
    (hX : ∀ y ∈ X, d y = 0)
    (hstep : ∀ y, ∀ z ∈ adj y, d y ≤ d z + 1)
    (t s : ℝ) (hst : s ≤ t) :
    let H_full : ℝ → H →L[ℂ] H := fun r => ∑ z : V, H_term z r
    let H_sub : ℝ → H →L[ℂ] H := fun r => ∑ z ∈ S, H_term z r
    ‖heisenbergProp H_full t s O - heisenbergProp H_sub t s O‖ ≤
      2 * ‖O‖ * J0 * (t - s) *
        ∑ z ∈ Sᶜ, Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (d z : ℝ)) :=
  operator_lieb_robinson_restriction H_term J0 hJ0 hcont hsa hbdd adj Δ hdeg hoverlap O X S d
    hO_comm hX hstep t s hst

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Type*} [Fintype V] [DecidableEq V]
    (H_term : V → ℝ → H →L[ℂ] H) (J0 : ℝ) (hJ0 : 0 ≤ J0)
    (hcont : ∀ z, Continuous (H_term z))
    (hsa : ∀ z r, IsSelfAdjoint (H_term z r))
    (hbdd : ∀ z r, ‖H_term z r‖ ≤ J0)
    (adj : V → Finset V) (Δ : ℕ) (hdeg : ∀ y, (adj y).card ≤ Δ)
    (hoverlap : ∀ y z, z ∉ adj y → ∀ r u, Commute (H_term z r) (H_term y u))
    (A B : Finset V) (dist : V → V → ℕ)
    (hdist_adj : ∀ y z, z ∈ adj y → dist y z = 0)
    (hdist_step : ∀ y z w, w ∈ adj z → dist y z ≤ dist y w + 1)
    (t s : ℝ) (hst : s ≤ t) :
    let H_AB : ℝ → H →L[ℂ] H := fun r => ∑ z ∈ A ∪ B, H_term z r
    let H_A : ℝ → H →L[ℂ] H := fun r => ∑ z ∈ A, H_term z r
    let H_B : ℝ → H →L[ℂ] H := fun r => ∑ z ∈ B, H_term z r
    let H_int : ℝ → H →L[ℂ] H := fun r => ∑ z ∈ A ∩ B, H_term z r
    ‖dysonProp H_AB t s - dysonProp H_A t s * dysonProp H_int s t * dysonProp H_B t s‖ ≤
      2 * J0 ^ 2 * (t - s) ^ 2 *
        ∑ y ∈ B \ A, ∑ z ∈ A \ B,
          Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (dist y z : ℝ)) :=
  hhkl_overlap_decomposition_error H_term J0 hJ0 hcont hsa hbdd adj Δ hdeg hoverlap A B dist
    hdist_adj hdist_step t s hst

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P : ℕ}
    (B : Fin P → H →L[ℂ] H) (hB_comm : ∀ p q, Commute (B p) (B q)) (hB_sa : ∀ p, IsSelfAdjoint (B p))
    (C : Fin M → H →L[ℂ] H) (hC_sa : ∀ e, IsSelfAdjoint (C e))
    (R : ℝ) (hC_norm : ∀ e, ‖C e‖ ≤ R ^ 2)
    (inc : Fin M → Finset (Fin P))
    (hBC_far : ∀ e, ∀ p ∉ inc e, Commute (B p) (C e))
    (adj : Fin M → Finset (Fin M)) (Δ : ℕ) (hdeg : ∀ e, (adj e).card ≤ Δ)
    (hdisj : ∀ e e', e' ∉ adj e → Disjoint (inc e) (inc e') ∧ Commute (C e') (C e))
    (O : H →L[ℂ] H) (incO : Finset (Fin P)) (X : Finset (Fin M)) (d : Fin M → ℕ)
    (hBO_far : ∀ p ∉ incO, Commute (B p) O)
    (hOX : ∀ e ∉ X, Disjoint incO (inc e) ∧ Commute O (C e))
    (hX : ∀ e ∈ X, d e = 0)
    (hstep : ∀ e, ∀ e' ∈ adj e, d e ≤ d e' + 1)
    (Λ_r Λ_half : Finset (Fin M)) (hsub : Λ_half ⊆ Λ_r)
    (t : ℝ) (ht : 0 ≤ t) :
    let Btot := ∑ p : Fin P, B p
    let H_r := Btot + ∑ e ∈ Λ_r, C e
    let H_half := Btot + ∑ e ∈ Λ_half, C e
    ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • H_r) * O *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_r) -
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H_half) * O *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_half)‖ ≤
      2 * ‖O‖ * R ^ 2 * t *
        ∑ e ∈ Λ_r \ Λ_half, Real.exp (2 * Real.exp 1 * R ^ 2 * (Δ : ℝ) * t - (d e : ℝ)) :=
  interaction_picture_restriction_bound B hB_comm hB_sa C hC_sa R hC_norm inc hBC_far adj Δ hdeg
    hdisj O incO X d hBO_far hOX hX hstep Λ_r Λ_half hsub t ht

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P : ℕ} (sys : ShellSystem H M P) (e : Fin M) {R : ℝ} :
    ‖cappedKin sys e R‖ ≤ R ^ 2 :=
  cappedKin_norm_le sys e

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P : ℕ} (sys : ShellSystem H M P)
    (Win : Submodule ℂ H) [FiniteDimensional ℂ Win]
    (E R : ℝ) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hWin_inv : ∀ ψ ∈ Win, sys.A ψ ∈ Win)
    (hWin_norm : ∀ ψ ∈ Win, ‖sys.A ψ‖ ≤ E * ‖ψ‖)
    (hV_comm : ∀ p q, Commute (sys.V p) (sys.V q))
    (hTV_far : ∀ e p, e ∉ sys.supp p → Commute (sys.V p) (sys.T e))
    (hQV_far : ∀ e p, e ∉ sys.supp p → Commute (sys.V p) (excessProj sys e R))
    (hTT_comm : ∀ e e', Commute (sys.T e) (sys.T e'))
    (hTQ_comm : ∀ e e', Commute (sys.T e) (excessProj sys e' R))
    (hQQ_comm : ∀ e e', Commute (excessProj sys e R) (excessProj sys e' R))
    (adj : Fin M → Finset (Fin M)) (Δ : ℕ) (hdeg : ∀ e, (adj e).card ≤ Δ)
    (hadj_plaq : ∀ e e', e' ∉ adj e → ∀ p : Fin P, ¬ (e ∈ sys.supp p ∧ e' ∈ sys.supp p))
    (O : H →L[ℂ] H) (hO_sa : IsSelfAdjoint O) (hO_norm : ‖O‖ ≤ 1)
    (incO : Finset (Fin P)) (X : Finset (Fin M)) (d : Fin M → ℕ)
    (hBO_far : ∀ p ∉ incO, Commute (sys.V p) O)
    (hOX_plaq : ∀ e ∉ X, ∀ p ∈ incO, e ∉ sys.supp p)
    (hOX_T : ∀ e ∉ X, Commute O (sys.T e))
    (hOX_Q : ∀ e ∉ X, Commute O (excessProj sys e R))
    (hX : ∀ e ∈ X, d e = 0)
    (hstep : ∀ e, ∀ e' ∈ adj e, d e ≤ d e' + 1)
    (Λ_half Λ_r S_r : Finset (Fin M)) (hsub1 : Λ_half ⊆ Λ_r) (hsub2 : Λ_r ⊆ S_r)
    (hfar_comm : ∀ e ∉ S_r, Commute (sys.T e) O ∧
      (∀ p : Fin P, e ∈ sys.supp p → p ∉ incO ∧ ∀ e' ∈ Λ_r, e' ∉ sys.supp p))
    (hbdry_comm : ∀ e ∈ S_r \ Λ_r, Commute (sys.T e) O ∧
      (∀ p : Fin P, e ∈ sys.supp p → p ∉ incO ∧ ∀ e' ∈ Λ_half, e' ∉ sys.supp p))
    (ψ : H) (hψ : ψ ∈ Win) (hψ_norm : ‖ψ‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    let H_g : H →L[ℂ] H := ∑ e : Fin M, sys.T e + (sys.g ^ 2)⁻¹ • ∑ p : Fin P, sys.V p
    let H_r : H →L[ℂ] H := (sys.g ^ 2)⁻¹ • ∑ p : Fin P, sys.V p + ∑ e ∈ Λ_r, cappedKin sys e R
    let α := sys.agmonAlpha
    let C1 := sys.C0 + 1
    let K_α := 2 + 12 / α + 576 / α ^ 2
    let err_int := Real.sqrt 2 * K_α *
      Real.exp (2 * α * (E + C1) - (α / 2) * (sys.g ^ 2)⁻¹ * agmonF (sys.g * max (R - sys.g) 0))
    let err_mom := Real.sqrt 2 * K_α * Real.exp (2 * α * (E + C1))
    let err_lr := 2 * R ^ 2 * t *
      ∑ e ∈ Λ_r \ Λ_half, Real.exp (2 * Real.exp 1 * R ^ 2 * (Δ : ℝ) * t - (d e : ℝ))
    ∀ (hHg_sa : IsSelfAdjoint H_g) (hHr_sa : IsSelfAdjoint H_r),
      let U_g := boundedUnitaryGroup H_g hHg_sa
      let U_r := boundedUnitaryGroup H_r hHr_sa
      |(⟪U_g.U t ψ, O (U_g.U t ψ)⟫_ℂ - ⟪ψ, (U_r.U (-t) * O * U_r.U t) ψ⟫_ℂ).re| ≤
        2 * t * ((Λ_r.card : ℝ) * err_int + ((S_r \ Λ_r).card : ℝ) * err_mom * err_lr) :=
  end_to_end_local_prediction sys Win E R hE hR hWin_inv hWin_norm hV_comm hTV_far hQV_far
    hTT_comm hTQ_comm hQQ_comm adj Δ hdeg hadj_plaq O hO_sa hO_norm incO X d hBO_far hOX_plaq
    hOX_T hOX_Q hX hstep Λ_half Λ_r S_r hsub1 hsub2 hfar_comm hbdry_comm ψ hψ hψ_norm t ht

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Band : ℕ → Submodule ℂ H)
    (hBand_mono : ∀ {a b}, a ≤ b → Band a ≤ Band b)
    (hBand_closed : ∀ k, IsClosed (Band k : Set H))
    (C B P_L1 : H →L[ℂ] H)
    (hC_sa : IsSelfAdjoint C)
    (hC_band : ∀ k, ∀ f ∈ Band k, C f ∈ Band k)
    (Jstep b0 L1 m : ℕ) (hbuf : b0 + m * Jstep ≤ L1)
    (hB_band : ∀ k, ∀ f ∈ Band k, B f ∈ Band (k + Jstep))
    (hP_band : ∀ f ∈ Band L1, P_L1 f = f)
    (hP_norm : ‖P_L1‖ ≤ 1)
    (t s : ℝ) (hm : 2 * Real.exp 1 * (‖B‖ * |t - s|) ≤ (m : ℝ))
    (f : H) (hf : f ∈ Band b0) :
    let H_I : ℝ → H →L[ℂ] H := fun r =>
      NormedSpace.exp ((Complex.I * (r : ℂ)) • C) * B *
        NormedSpace.exp ((-Complex.I * (r : ℂ)) • C)
    let H_I_hw : ℝ → H →L[ℂ] H := fun r =>
      NormedSpace.exp ((Complex.I * (r : ℂ)) • C) * (P_L1 * B * P_L1) *
        NormedSpace.exp ((-Complex.I * (r : ℂ)) • C)
    (∀ k < m, dysonTerm H_I k t s f = dysonTerm H_I_hw k t s f) ∧
    ‖dysonProp H_I t s f - dysonProp H_I_hw t s f‖ ≤ 4 * (1 / 2 : ℝ) ^ m * ‖f‖ :=
  dyson_bandwidth_buffer_agreement Band hBand_mono hBand_closed C B P_L1 hC_sa hC_band Jstep b0 L1 m
    hbuf hB_band hP_band hP_norm t s hm f hf

example {H1 H2 : Type*} [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]
    [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2]
    (K_ref : ℕ) (A B : H1 →L[ℂ] H2) (Ψ : PiLp 2 (fun _ : Fin K_ref => H1)) :
    ‖tensorRefOp K_ref A Ψ - tensorRefOp K_ref B Ψ‖ ≤ ‖A - B‖ * ‖Ψ‖ :=
  purification_channel_error K_ref A B Ψ

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K_ref : ℕ) (P : H →L[ℂ] H) (Ψ : PiLp 2 (fun _ : Fin K_ref => H)) (δ : ℝ)
    (hloss : ∀ a : Fin K_ref, ‖Ψ.ofLp a - P (Ψ.ofLp a)‖ ^ 2 ≤ δ * ‖Ψ.ofLp a‖ ^ 2) :
    ‖Ψ - tensorRefOp K_ref P Ψ‖ ^ 2 ≤ δ * ‖Ψ‖ ^ 2 :=
  purification_projection_loss K_ref P Ψ δ hloss

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : ℝ → H →L[ℂ] H) (hG : Continuous G)
    (hG_sa : ∀ r, IsSelfAdjoint (G r)) {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M)
    (T : ℝ) (hT : 0 ≤ T) (S m : ℕ) (hS : 1 ≤ S)
    (hm : 2 * Real.exp 1 * (M * (T / (S : ℝ))) ≤ (m : ℝ)) :
    ‖dysonProp G T 0 - dysonSegmentProd G m T S S‖ ≤
      (S : ℝ) * (2 * (1 / 2 : ℝ) ^ m) * (1 + 2 * (1 / 2 : ℝ) ^ m) ^ S :=
  low_wiebe_dyson_segment_error G hG hG_sa hM hG_bdd T hT S m hS hm

example : HiggsKineticBounds := higgs_kinetic_bounds

example : LocalTermPrediction := noncommuting_local_prediction

example : GalerkinLocality := galerkin_locality

end Digitization.StatementAudit
