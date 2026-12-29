module

public import Digitization

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Finset Real Topology Filter Matrix
open YMMassGap.SUNRigidity
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
open Digitization.MultiLinkForm
open Digitization.GaugeGround
open Digitization.AgmonWeight
open Digitization.HardWall
open Digitization.LocalPrediction
open Digitization.MagneticFastForward
open Digitization.AlmostCommuting
open Digitization.GaugeCoordinates
open Digitization.BoundaryGluing
open Digitization.ChargedMatter
open Digitization.StaggeredFermions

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
      (∀ e, L.linkDegree e ≤ k) → ∀ (κ J : ℝ), 0 < κ → 0 ≤ J →
      ∀ (S : Finset (Fin M)) (f : MultiLinkState N M),
        κ * subsetKin S f ≤ multiEnergy L κ J f - multiBottom L κ J * multiMass f +
          C * (S.card : ℝ) * Real.sqrt (κ * (κ + J * (k : ℝ))) * multiMass f :=
  simultaneous_freezing_uniform N

example (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M P k : ℕ} (L : PlaquetteModel N M P),
      (∀ e, L.linkDegree e ≤ k) → ∀ (κ J : ℝ), 0 < κ → 0 ≤ J →
      ∀ (S : Finset (Fin M)) (f : ComplexMultiState N M),
        κ * complexSubsetKin S f ≤
          complexMultiEnergy L κ J f - complexMultiBottom L κ J * complexMultiMass f +
          C * (S.card : ℝ) * Real.sqrt (κ * (κ + J * (k : ℝ))) * complexMultiMass f :=
  complex_simultaneous_freezing_uniform N

example (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M P k : ℕ} (L : PlaquetteModel N M P),
      (∀ e, L.linkDegree e ≤ k) → ∀ (g : ℝ), 0 < g → g ≤ 1 →
      ∀ (S : Finset (Fin M)) (f : ComplexMultiState N M),
        g ^ 2 * complexSubsetKin S f ≤
          complexMultiEnergy L (g ^ 2) (g ^ 2)⁻¹ f -
            complexMultiBottom L (g ^ 2) (g ^ 2)⁻¹ * complexMultiMass f +
          C * (S.card : ℝ) * Real.sqrt (1 + (k : ℝ)) * complexMultiMass f :=
  weak_coupling_simultaneous_freezing N

example (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M P k : ℕ} (L : PlaquetteModel N M P),
      (∀ e, L.linkDegree e ≤ k) → ∀ (κ J : ℝ), 0 < κ → 0 ≤ J →
        multiBottom L κ J ≤ C * (M : ℝ) * Real.sqrt (κ * (κ + J * (k : ℝ))) :=
  ground_energy_linear_volume N

example {N V M P : ℕ} [Fact (2 ≤ N)] (G : GaugeLattice N V M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) (f : SmoothCoreState N M) (ε : ℝ) (hε : 0 < ε) :
    multiEnergy G.model κ J (gaugeAverage G.src G.dst f ε hε).toMultiLinkState ≤
      multiEnergy G.model κ J f.toMultiLinkState +
        ε ^ 2 * J * ∫ x, G.model.potential x ∂cfgHaar N M :=
  gaugeAverage_energy_le G hκ hJ f ε hε

example {N V M P : ℕ} [Fact (2 ≤ N)] (G : GaugeLattice N V M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    physBottom G κ J = coreBottom G.model κ J :=
  physBottom_eq_coreBottom G hκ hJ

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
    (S : Finset (Fin M)) (R : Fin M → ℝ) (φ : H) (hφ : φ ∈ Win) :
    let α := sys.agmonAlpha
    let C1 := sys.C0 + 1
    let Event := sys.shells.filter fun j => ∀ e ∈ S, R e < sys.g * ((j e : ℝ) + 1)
    Real.sqrt (∑ j ∈ Event, ‖sys.Q j φ‖ ^ 2) ≤
      Real.sqrt 2 *
        Real.exp (2 * α * (E + C1 * (S.card : ℝ)) -
          α * ∑ e ∈ S, (sys.g ^ 2)⁻¹ * agmonF (sys.g * max (R e - sys.g) 0)) * ‖φ‖ :=
  sys.joint_electric_tail Win E hE hWin_inv hWin_norm S R φ hφ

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

example {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (nbr : V → Fin D → Option V) (v0 : V) (k : ℕ) :
    let Clusters := (Finset.univ : Finset (Finset V)).filter fun S =>
      S.card = k ∧ v0 ∈ S ∧
      ∀ T ⊆ S, T.Nonempty → T ≠ S → ∃ u ∈ T, ∃ w ∈ S \ T, ∃ d : Fin D, nbr u d = some w
    Clusters.card ≤ (D + 1) ^ (2 * (k - 1)) :=
  card_connected_clusters_le nbr v0 k

example {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (nbr : V → Fin D → Option V) (v0 : V) (k : ℕ)
    (prob : Finset V → ℝ) (p0 : ℝ) (hp0 : 0 ≤ p0)
    (hprob : ∀ S : Finset V, S.card = k → v0 ∈ S → prob S ≤ p0) :
    let Clusters := (Finset.univ : Finset (Finset V)).filter fun S =>
      S.card = k ∧ v0 ∈ S ∧
      ∀ T ⊆ S, T.Nonempty → T ≠ S → ∃ u ∈ T, ∃ w ∈ S \ T, ∃ d : Fin D, nbr u d = some w
    ∑ S ∈ Clusters, prob S ≤ ((D + 1) ^ (2 * (k - 1)) : ℝ) * p0 :=
  connected_cluster_union_bound nbr v0 k prob p0 hp0 hprob

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hAsa : IsSelfAdjoint A) (hAnonneg : ∀ v : H, 0 ≤ (⟪v, A v⟫_ℂ).re)
    (P : H →L[ℂ] H) (ψ w : H) (hw : P w = w)
    (hproj : ∀ v : H, P v = v → ⟪v, (A + 1) w⟫_ℂ = ⟪v, (A + 1) ψ⟫_ℂ)
    (v : H) (hv : P v = v) :
    ‖ψ - w‖ ^ 2 ≤ (⟪ψ - w, (A + 1) (ψ - w)⟫_ℂ).re ∧
    (⟪ψ - w, (A + 1) (ψ - w)⟫_ℂ).re ≤ (⟪ψ - v, (A + 1) (ψ - v)⟫_ℂ).re :=
  form_projection_optimality A hAsa hAnonneg P ψ w hw hproj v hv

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

example {g c A L0 : ℝ} (hg0 : 0 < g) (hc : 0 < c) (hA : 1 ≤ A)
    (hL : L0 = 32 * (c⁻¹ + 1) * (g⁻¹ * Real.sqrt A + A)) :
    (c / 4) * (g ^ 2)⁻¹ * agmonF (g ^ 2 * L0) ≥ A :=
  sufficient_cutoff_radius hg0 hc hA hL

example {N : ℕ} [Fact (2 ≤ N)] {L : ℝ} (hL : 0 ≤ L) :
    let B := Nat.floor (Real.sqrt 2 * L)
    let Weights := (Finset.univ : Finset (Fin (N - 1) → Fin (B + 1))).image
      (fun f : Fin (N - 1) → Fin (B + 1) =>
        fun i : Fin N => if h : i.1 < N - 1 then (f ⟨i.1, h⟩).1 else 0)
    let Active := Weights.filter fun lam =>
      Antitone lam ∧ lam ⟨N - 1, by have h : 2 ≤ N := Fact.out; omega⟩ = 0 ∧
        weylCasimir lam ≤ L ^ 2
    ∑ lam ∈ Active, weylDim lam ^ 2 ≤ (1 + Real.sqrt 2 * L) ^ (N ^ 2 - 1) :=
  peter_weyl_dim_bound hL

example (N : ℕ) [Fact (2 ≤ N)] :
    ∃ c : ℝ, 0 < c ∧ ∀ (A g η δ : ℝ), 0 < A → 0 < g → 0 ≤ δ → Real.sqrt δ < η →
      ∀ (d : ℕ),
        (η - Real.sqrt δ) ^ 2 ≤ (d : ℝ) * (sunHaar N).real (matrixCap N (A * g)) →
        c * (η - Real.sqrt δ) ^ 2 * (A * g)⁻¹ ^ (N ^ 2 - 1) ≤ (d : ℝ) :=
  single_link_rank_lower_bound N

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℕ} (B : Fin P → H →L[ℂ] H)
    (hB_comm : ∀ p q, Commute (B p) (B q)) (hB_sa : ∀ p, IsSelfAdjoint (B p))
    (inc : Finset (Fin P)) (C : H →L[ℂ] H) (hC_far : ∀ p ∉ inc, Commute (B p) C) (s : ℝ) :
    let Btot := ∑ p : Fin P, B p
    let Binc := ∑ p ∈ inc, B p
    NormedSpace.exp ((Complex.I * (s : ℂ)) • Btot) * C *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • Btot) =
      NormedSpace.exp ((Complex.I * (s : ℂ)) • Binc) * C *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • Binc) ∧
    ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • Btot) * C *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • Btot)‖ ≤ ‖C‖ :=
  dressed_operator_locality B hB_comm hB_sa inc C hC_far s

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A Bext O : H →L[ℂ] H} (hAB : Commute A Bext) (hOB : Commute Bext O) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • (A + Bext)) * O *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • (A + Bext)) =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • A) * O *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) :=
  heisenberg_support_cancel hAB hOB t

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

example {N : ℕ} (hN : 2 ≤ N)
    (S_card : ℕ) (L0 T C_buf ε g : ℝ)
    (hL0 : 0 ≤ L0) (hT : 0 ≤ T) (hC : 0 ≤ C_buf) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hg0 : 0 < g) (hg1 : g ≤ 1) (hL0_bound : L0 ≤ C_buf * (1 + g⁻¹))
    (m : ℝ) (hm0 : 0 ≤ m)
    (hm : m ≤ C_buf * (1 + T * (S_card : ℝ) * (g ^ 2)⁻¹ + Real.log (1 / ε))) :
    let L1 := L0 + C_buf * m
    (S_card : ℝ) * ((N ^ 2 - 1 : ℕ) : ℝ) * Real.log (1 + L1) ≤
      (S_card : ℝ) * ((N ^ 2 - 1 : ℕ) : ℝ) *
        (Real.log (1 + C_buf + C_buf ^ 2 * (1 + T * (S_card : ℝ) + Real.log (1 / ε))) +
          2 * Real.log (2 + g⁻¹)) :=
  local_patch_qubit_budget hN S_card L0 T C_buf ε g hL0 hT hC hε hε1 hg0 hg1 hL0_bound m hm0 hm

example {c1 C2 T A R r : ℝ}
    (hc1 : 0 < c1) (hC2 : 0 ≤ C2) (hT : 0 ≤ T) (hA : 1 ≤ A)
    (hR : R = c1⁻¹ * A) (hr : r = 2 * c1⁻¹ * (C2 * R ^ 2 * T + A)) :
    Real.exp (-c1 * R) ≤ Real.exp (-A) ∧
    Real.exp (C2 * R ^ 2 * T - c1 * r / 2) ≤ Real.exp (-A) :=
  causal_radius_choice_general hc1 hC2 hT hA hR hr

example {c1 C2 g T A R r : ℝ}
    (hc1 : 0 < c1) (hC2 : 0 ≤ C2) (hg : 0 < g) (hT : 0 ≤ T) (hA : 1 ≤ A)
    (hgauss : g ^ 2 * (4 * c1⁻¹ * A) ≤ 1)
    (hR : R = Real.sqrt (4 * c1⁻¹ * A))
    (hr : r = 2 * c1⁻¹ * (C2 * R ^ 2 * T + A)) :
    Real.exp (-c1 * (g ^ 2)⁻¹ * agmonF (g * R)) ≤ Real.exp (-A) ∧
    Real.exp (C2 * R ^ 2 * T - c1 * r / 2) ≤ Real.exp (-A) ∧
    r = 2 * c1⁻¹ * (4 * c1⁻¹ * C2 * T + 1) * A :=
  causal_radius_choice_gaussian hc1 hC2 hg hT hA hgauss hR hr

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : ℕ} (H_g H_c : H →L[ℂ] H) (U_g : UnitaryGroup H H_g) (U_c : UnitaryGroup H H_c)
    (T C_cap : Fin M → H →L[ℂ] H) (hdiff : H_g - H_c = ∑ e : Fin M, (T e - C_cap e))
    (ψ : H) (t : ℝ) (err : Fin M → ℝ)
    (herr : ∀ e (s : ℝ), ‖(T e - C_cap e) (U_g.U s ψ)‖ ≤ err e) :
    ‖U_g.U t ψ - U_c.U t ψ‖ ≤ |t| * ∑ e : Fin M, err e :=
  cap_before_sampling_duhamel H_g H_c U_g U_c T C_cap hdiff ψ t err herr

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (H_a H_b : H →L[ℂ] H) (hHa : IsSelfAdjoint H_a) (hHb : IsSelfAdjoint H_b) (t : ℝ) :
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_a) -
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_b)‖ ≤ |t| * ‖H_a - H_b‖ :=
  generator_perturbation_duhamel H_a H_b hHa hHb t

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

example {H1 H2 : Type*} [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]
    [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2]
    (P_val L : H1 →L[ℂ] H1) (U J : H1 →L[ℂ] H2)
    (R2 δ : ℝ) (hR2 : 0 ≤ R2) (hδ : 0 ≤ δ)
    (hL_supp : L = P_val.comp (L.comp P_val)) (hL_norm : ‖L‖ ≤ R2)
    (hU_norm : ‖U‖ ≤ 1) (hJ_norm : ‖J‖ ≤ 1) (hP_norm : ‖P_val‖ ≤ 1)
    (hP_sa : IsSelfAdjoint P_val) (hfwd : ‖(U - J).comp P_val‖ ≤ δ) :
    ‖U.comp (L.comp (ContinuousLinearMap.adjoint U)) -
      J.comp (L.comp (ContinuousLinearMap.adjoint J))‖ ≤ 2 * R2 * δ :=
  full_register_operator_error P_val L U J R2 δ hR2 hδ hL_supp hL_norm hU_norm hJ_norm
    hP_norm hP_sa hfwd

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B_I C_I : H →L[ℂ] H) (s τ : ℝ) :
    let W : ℝ → H →L[ℂ] H := fun u =>
      NormedSpace.exp ((Complex.I * ((s + u : ℝ) : ℂ)) • B_I) *
        NormedSpace.exp ((-Complex.I * (u : ℂ)) • (B_I + C_I)) *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • B_I)
    let H_I : ℝ → H →L[ℂ] H := fun u =>
      NormedSpace.exp ((Complex.I * ((s + u : ℝ) : ℂ)) • B_I) * C_I *
        NormedSpace.exp ((-Complex.I * ((s + u : ℝ) : ℂ)) • B_I)
    W 0 = 1 ∧ HasDerivAt W ((-Complex.I) • (H_I τ * W τ)) τ :=
  block_propagator_factorization B_I C_I s τ

example {H1 H2 : Type*} [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]
    [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2]
    (U J : H1 →L[ℂ] H2)
    (hU_unit : (ContinuousLinearMap.adjoint U).comp U = ContinuousLinearMap.id ℂ H1)
    (hUa_norm : ‖ContinuousLinearMap.adjoint U‖ ≤ 1)
    (x : H1) (y : H2) (η δ : ℝ)
    (hy : ‖y - J x‖ ≤ η) (hUJ : ‖U x - J x‖ ≤ δ * ‖x‖) :
    ‖ContinuousLinearMap.adjoint U y - x‖ ≤ η + δ * ‖x‖ :=
  decoding_closeness_bound U J hU_unit hUa_norm x y η δ hy hUJ

example (C_par C_poly : ℝ) (deg_poly : ℕ)
    (hCpar : 1 ≤ C_par) (hCpoly : 0 < C_poly) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (M P : ℕ) (T E g ε R b0 m δ G_evol : ℝ),
        1 ≤ M → (P : ℝ) ≤ C_par * (M : ℝ) →
        0 ≤ T → 0 ≤ E → 0 < g → g ≤ 1 → 0 < ε → ε ≤ 1 → 0 ≤ R →
        let L : ℝ := Real.log (((2 + (M : ℝ)) * (2 + T) * (2 + E) * (2 + g⁻¹)) / ε)
        R ≤ C_par * (1 + E + L) →
        0 ≤ b0 → b0 ≤ C_par * (g⁻¹ * Real.sqrt (1 + E + L) + (1 + E + L)) →
        0 ≤ m → m ≤ C_par * (1 + T * (2 * (P : ℝ) * (g ^ 2)⁻¹ + (M : ℝ) * R ^ 2) + Real.log (1 / ε)) →
        0 < δ → δ ≤ 1 → ε / (C_par * (1 + T) * (M : ℝ) * (1 + R ^ 2)) ≤ δ →
        G_evol ≤ C_poly * (M : ℝ) * (1 + T * (1 + R ^ 2)) *
          (1 + Real.log (1 + b0 + m) + Real.log (1 / δ)) ^ deg_poly →
        G_evol ≤ K * (M : ℝ) * (1 + T * (1 + R ^ 2)) * (1 + L) ^ deg_poly :=
  magnetic_fast_forwarding_gate_bound C_par C_poly deg_poly hCpar hCpoly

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

example {N T C : ℕ} (src dst : Fin C → Fin T) :
    MeasurePreserving
      (fun p : (Fin T → SUN N) × (Fin C → SUN N) =>
        (p.1, fun c => p.1 (src c) * p.2 c * (p.1 (dst c))⁻¹))
      ((Measure.pi fun _ : Fin T => sunHaar N).prod (Measure.pi fun _ : Fin C => sunHaar N))
      ((Measure.pi fun _ : Fin T => sunHaar N).prod (Measure.pi fun _ : Fin C => sunHaar N)) :=
  chordTransform_measurePreserving src dst

example {N P K : ℕ} [Fact (2 ≤ N)] (U_p : Fin P → SUN N) (y : Fin K → SUN N) (L : ℕ)
    (hrel : ∀ i : Fin K, ∃ facs : List (SUN N × Fin P × Bool),
      facs.length ≤ L ∧
      y i = conjProd (facs.map fun f => (f.1, U_p f.2.1, f.2.2))) :
    ∑ i : Fin K, ‖(y i).val - 1‖ ^ 2 ≤
      (2 * (N : ℝ) * (K : ℝ) * (L : ℝ) ^ 2) * ∑ p : Fin P, deficit (U_p p) :=
  chord_relator_frob_sq_bound U_p y L hrel

example {N P : ℕ} [Fact (2 ≤ N)] (U_p : Fin P → SUN N) (q1 q2 : SUN N) (L : ℕ)
    (hrel : ∃ facs : List (SUN N × Fin P × Bool),
      facs.length ≤ L ∧
      q1 * q2 * q1⁻¹ * q2⁻¹ = conjProd (facs.map fun f => (f.1, U_p f.2.1, f.2.2))) :
    ‖q1.val * q2.val - q2.val * q1.val‖ ≤
      (L : ℝ) * Real.sqrt (2 * (N : ℝ) * ∑ p : Fin P, deficit (U_p p)) :=
  winding_commutator_frob_bound U_p q1 q2 L hrel

example {N M P : ℕ} [Fact (2 ≤ N)]
    (V : Fin P → (Fin M → SUN N) → ℝ)
    (dV : Fin M → Axis N → Fin P → (Fin M → SUN N) → ℝ)
    (inc : Fin M → Finset (Fin P)) (deg pMax : ℕ)
    (hdeg : ∀ e, (inc e).card ≤ deg)
    (hpMax : ∀ p, (Finset.univ.filter fun e : Fin M => p ∈ inc e).card ≤ pMax)
    (hzero : ∀ e a p x, p ∉ inc e → dV e a p x = 0)
    (hbound : ∀ e a p x, p ∈ inc e → (dV e a p x) ^ 2 ≤ (2 / (N : ℝ)) * V p x)
    (hV0 : ∀ p x, 0 ≤ V p x) (x : Fin M → SUN N) :
    ∑ e : Fin M, ∑ a : Axis N, (∑ p : Fin P, dV e a p x) ^ 2 ≤
      (2 * (deg : ℝ) * (Fintype.card (Axis N) : ℝ) * (pMax : ℝ) / (N : ℝ)) *
        (∑ p : Fin P, V p x) :=
  wilson_grad_sq_le_potential V dV inc deg pMax hdeg hpMax hzero hbound hV0 x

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

example {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w u χ : α → ℝ) (R : ℝ) (hR : 0 < R) (hw : ∀ x, 0 ≤ w x)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hsupp : ∀ x, w x ≤ R → χ x = 1)
    (hint_w4 : Integrable (fun x => (w x) ^ 4 * (u x) ^ 2) μ)
    (hint_u2 : Integrable (fun x => (u x) ^ 2) μ)
    (hint_w2u2 : Integrable (fun x => (w x) ^ 2 * (u x) ^ 2) μ)
    (hχ_meas : Measurable χ) (hw_meas : Measurable w) (hu_meas : Measurable u) :
    ∫ x, ((1 - χ x) * u x) ^ 2 ∂μ ≤ (1 / R ^ 4) * ∫ x, (w x) ^ 4 * (u x) ^ 2 ∂μ ∧
    ∫ x, (w x) ^ 2 * ((1 - χ x) * u x) ^ 2 ∂μ ≤ (1 / R ^ 2) * ∫ x, (w x) ^ 4 * (u x) ^ 2 ∂μ :=
  curvature_cutoff_tail_bounds μ w u χ R hR hw hχ0 hχ1 hsupp hint_w4 hint_u2 hint_w2u2
    hχ_meas hw_meas hu_meas

example {N k : ℕ} (hN : 1 ≤ N) (V : Fin k → SUN N)
    (hcomm : ∀ a b : Fin k, (V a).val * (V b).val = (V b).val * (V a).val) :
    ∃ (Q : SUN N) (lam : Fin k → Fin N → ℂ),
      (∀ a i, ‖lam a i‖ = 1) ∧
      (∀ a, ∏ i : Fin N, lam a i = 1) ∧
      (∀ a, (V a).val = Q.val * Matrix.diagonal (lam a) * Q.valᴴ) :=
  simultaneous_sun_diagonalize hN V hcomm

example (N : ℕ) (hN : 2 ≤ N)
    (g h C_T C_B C_Y : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) (hh0 : 0 < h)
    (hCT : 0 ≤ C_T) (hCB : 0 ≤ C_B) (hCY : 0 ≤ C_Y)
    (nT nB nY : ℕ)
    (hnT : (nT : ℝ) ≤ C_T * g ^ (-(3 * (N - 1) : ℝ) / 2))
    (hnB : (nB : ℝ) ≤ C_B * (1 / (Real.sqrt g * h)) ^ (3 * (N ^ 2 - 1)))
    (hnY : (nY : ℝ) ≤ C_Y) :
    let d : ℕ := N ^ 2 - 1
    let r : ℕ := N - 1
    ((nT * nB * nY : ℕ) : ℝ) ≤
      (C_T * C_B * C_Y * h ^ (-(3 * (d : ℝ)))) * g ^ (-(3 * ((d + r : ℕ) : ℝ) / 2)) :=
  periodic_orbit_covering_count N hN g h C_T C_B C_Y hg0 hg1 hh0 hCT hCB hCY nT nB nY hnT hnB hnY

example {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {J : ℕ} (f : α → ℝ) (p : Fin J → α → ℝ) (θ : Fin J → α → ℝ)
    (hθ_nn : ∀ j x, 0 ≤ θ j x)
    (hθ_sum : ∀ x, f x ≠ 0 → ∑ j : Fin J, θ j x = 1)
    (hθ_le : ∀ x, ∑ j : Fin J, θ j x ≤ 1)
    (hInt : ∀ j, Integrable (fun x => θ j x * (f x - p j x) ^ 2) μ)
    (hInt_err : Integrable (fun x => (f x - ∑ j : Fin J, θ j x * p j x) ^ 2) μ) :
    ∫ x, (f x - ∑ j : Fin J, θ j x * p j x) ^ 2 ∂μ ≤
      ∑ j : Fin J, ∫ x, θ j x * (f x - p j x) ^ 2 ∂μ :=
  orbit_weighted_form_approx μ f p θ hθ_nn hθ_sum hθ_le hInt hInt_err

example {N : ℕ} (X Y : sunLieAlgebra N) (g B : ℝ) (hg : 0 < g) (hB : 0 ≤ B)
    (hX : ‖X.val‖ ≤ B) (hY : ‖Y.val‖ ≤ B) (hsmall : Real.sqrt g * B ≤ 1) :
    let q1 : SUN N := lieFlow X (Real.sqrt g)
    let q2 : SUN N := lieFlow Y (Real.sqrt g)
    ‖q1.val * q2.val - q2.val * q1.val‖ ≤ 32 * B ^ 2 * g :=
  quartic_region_commutator_bound X Y g B hg hB hX hY hsmall

example (d : ℕ) (L g : ℝ) (hL : 0 < L) (hg : 0 < g) (hsmall : Real.sqrt g ≤ L / 2) :
    (L / 2) ^ (2 * d) * g ^ (-(d : ℝ)) ≤ ((Nat.floor (L / Real.sqrt g)) ^ (2 * d) : ℝ) :=
  quartic_slice_grid_count d L g hL hg hsmall

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (H_sub W : Submodule ℂ E) (c g : ℝ) (d : ℕ)
    (hcard : c * g ^ (-(d : ℝ)) ≤ (Module.finrank ℂ H_sub : ℝ))
    (hW : (Module.finrank ℂ W : ℝ) < c * g ^ (-(d : ℝ))) :
    ∃ v : E, v ∈ H_sub ∧ ‖v‖ = 1 ∧ ∀ w ∈ W, 1 ≤ ‖v - w‖ :=
  periodic_rank_obstruction H_sub W c g d hcard hW

example {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((lowerFaceVertices ℓ).card + 3 * ℓ ^ 2) - 1 = 6 * ℓ ^ 2 - 3 * ℓ :=
  patch_boundary_frame_count hℓ

example {L ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hdvd : ℓ ∣ L) :
    let M : ℝ := 3 * (L : ℝ) ^ 3
    let numPatches : ℝ := ((L / ℓ : ℕ) : ℝ) ^ 3
    let framesPerPatch : ℝ := ((6 * ℓ ^ 2 - 3 * ℓ : ℕ) : ℝ)
    numPatches * framesPerPatch = (2 / (ℓ : ℝ) - 1 / (ℓ : ℝ) ^ 2) * M :=
  total_boundary_frames_identity hℓ hdvd

example (N b : ℕ) (hN : 2 ≤ N)
    (g Cf Dch : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) (hCf : 0 ≤ Cf) (hDch : 0 ≤ Dch)
    (frameDim : ℕ) (hfd : (frameDim : ℝ) ≤ (1 + Real.sqrt 2 * (Cf / g)) ^ (N ^ 2 - 1)) :
    let d : ℕ := N ^ 2 - 1
    Dch * (frameDim : ℝ) ^ (b - 1) ≤
      (Dch * (1 + Real.sqrt 2 * Cf) ^ ((b - 1) * d)) * g ^ (-(((b - 1) * d : ℕ) : ℝ)) :=
  boundary_patch_rank_upper N b hN g Cf Dch hg0 hg1 hCf hDch frameDim hfd

example (N b : ℕ) [Fact (2 ≤ N)] :
    ∃ c : ℝ, 0 < c ∧
      ∀ g : ℝ, 0 < g → g ≤ 1 / 8 →
        ∃ (K : ℕ) (pts : Fin K → (Fin (b - 1) → SUN N)),
          c * g ^ (-(((b - 1) * (N ^ 2 - 1) : ℕ) : ℝ)) ≤ (K : ℝ) ∧
          Pairwise fun i j =>
            Disjoint {x : Fin (b - 1) → SUN N | ∀ k, x k ∈ matrixBall (pts i k) g}
                     {x : Fin (b - 1) → SUN N | ∀ k, x k ∈ matrixBall (pts j k) g} :=
  boundary_patch_rank_lower N b

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W W0 Px : E →L[ℂ] E) (C : ℝ) (hC : 0 ≤ C)
    (hcomm : Px.comp W0 = W0.comp Px)
    (hdiff : ∀ v : E, ‖(W - W0) v‖ ≤ C * ‖v‖) (f : E) :
    ‖W ((1 - Px) f)‖ ≤ ‖(1 - Px) (W0 f)‖ + C * ‖(1 - Px) f‖ :=
  crossing_plaquette_weighted_proj W W0 Px C hC hcomm hdiff f

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W τ : E →L[ℂ] E) (f : E) :
    ‖W (f - τ f)‖ ≤ ‖(1 - τ) (W f)‖ + ‖(τ.comp W - W.comp τ) f‖ :=
  weighted_translation_commutator_norm W τ f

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

example {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (d k : ℕ) (c1 c2 C1 C2 : ℝ) (hk : d + 3 ≤ 2 * k)
    (hc1 : 0 < c1) (hC1 : 0 < C1) (hC2 : 0 < C2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (r J : α → ℝ),
        1 ≤ m →
        (∀ x, 0 ≤ r x) → (∀ x, 0 ≤ J x) →
        c1 * (m : ℝ) ^ (2 * k - d) ≤ ∫ x, J x ∂μ →
        (∀ n : ℕ, (∫ x in {x | (n : ℝ) / (m : ℝ) ≤ r x ∧ r x < ((n + 1 : ℕ) : ℝ) / (m : ℝ)},
          r x * J x ∂μ) ≤
          (C1 * C2 * (max 1 c2) ^ (2 * k)) * (m : ℝ) ^ (2 * k - d - 1) *
            (if n = 0 then (1 : ℝ) else ((n + 1 : ℕ) : ℝ) ^ (d + 1) / (n : ℝ) ^ (2 * k))) →
        (∫ x, r x * J x ∂μ ≤
          ∑' n : ℕ, ∫ x in {x | (n : ℝ) / (m : ℝ) ≤ r x ∧ r x < ((n + 1 : ℕ) : ℝ) / (m : ℝ)},
            r x * J x ∂μ) →
        (∫ x, r x * J x ∂μ) / (∫ x, J x ∂μ) ≤ C / (m : ℝ) :=
  annular_first_moment_bound μ d k c1 c2 C1 C2 hk hc1 hC1 hC2

example (N L ℓ : ℕ) (hN : 2 ≤ N) (hℓ : 1 ≤ ℓ) (hdvd : ℓ ∣ L)
    (g E T ε Cf Cc : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hE : 0 ≤ E) (hT : 0 ≤ T) (hε : 0 < ε) (hCf : 1 ≤ Cf) (hCc : 1 ≤ Cc) (pF pC : ℕ) :
    let d : ℕ := N ^ 2 - 1
    let M : ℝ := 3 * (L : ℝ) ^ 3
    let X : ℝ := 2 + M + E + T + ε⁻¹
    let numFrames : ℝ := ((L / ℓ : ℕ) : ℝ) ^ 3 * ((6 * ℓ ^ 2 - 3 * ℓ : ℕ) : ℝ)
    let frameRank : ℝ := Cf * (X ^ pF / g) ^ d
    let chordRank : ℝ := Cc * X ^ pC
    let Q : ℝ := numFrames * Real.logb 2 frameRank + M * Real.logb 2 chordRank
    Q ≤ (d : ℝ) * (2 / (ℓ : ℝ) - 1 / (ℓ : ℝ) ^ 2) * M * Real.logb 2 (1 / g) +
        (2 * (Real.logb 2 Cf + Real.logb 2 Cc + ((d * pF + pC : ℕ) : ℝ))) * M * Real.logb 2 X :=
  glued_global_qubit_bound N L ℓ hN hℓ hdvd g E T ε Cf Cc hg0 hg1 hE hT hε hCf hCc pF pC

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q Qclip : H →L[ℂ] H) (L0 B : ℝ) (hL0 : 0 < L0) (hB : 0 ≤ B) (ψ : H)
    (hclip : L0 * ‖(Q - Qclip) ψ‖ ≤ ‖Q (Q ψ)‖) (hQ2 : ‖Q (Q ψ)‖ ≤ B) :
    ‖(Q - Qclip) ψ‖ ≤ B / L0 :=
  clipped_observable_error Q Qclip L0 B hL0 hB ψ hclip hQ2

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P_high H1 : H →L[ℂ] H) (E' B : ℝ) (hE' : 0 ≤ E') (v : H)
    (hmarkov : (1 + E') * ‖P_high v‖ ≤ ‖H1 v‖) (hB : ‖H1 v‖ ≤ B) :
    ‖P_high v‖ ≤ B / (1 + E') :=
  enlarged_window_tail_bound P_high H1 E' B hE' v hmarkov hB

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u1 u2 v1 v2 : H) (M1 M2 ε1 ε2 : ℝ)
    (hM1 : ‖u1‖ ≤ M1) (hM2 : ‖v2‖ ≤ M2) (hε1 : ‖u1 - v1‖ ≤ ε1) (hε2 : ‖u2 - v2‖ ≤ ε2) :
    ‖@inner ℂ H _ u1 u2 - @inner ℂ H _ v1 v2‖ ≤ M1 * ε2 + M2 * ε1 :=
  two_time_readout_approx u1 u2 v1 v2 M1 M2 ε1 ε2 hM1 hM2 hε1 hε2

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

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (γ J E0 : ℝ) (deg : ℕ) (hγ : 0 < γ) (hJ : 0 < J)
    (Kx H_op H_rem V_inc : H →L[ℂ] H)
    (hsplit : ∀ v : H, H_op v = ((γ / J : ℝ) : ℂ) • Kx v + H_rem v + V_inc v)
    (hV_nn : ∀ v : H, 0 ≤ (⟪v, V_inc v⟫_ℂ).re)
    (hrem_lb : ∀ u : H, (E0 - 2 * J * (deg : ℝ)) * ‖u‖ ^ 2 ≤ (⟪u, H_rem u⟫_ℂ).re)
    (u : H) :
    ((γ / J) * (⟪u, Kx u⟫_ℂ).re) ≤
      ((⟪u, H_op u⟫_ℂ).re - E0 * ‖u‖ ^ 2) + (2 * J * (deg : ℝ)) * ‖u‖ ^ 2 :=
  higgs_site_deletion_small_J γ J E0 deg hγ hJ Kx H_op H_rem V_inc hsplit hV_nn hrem_lb u

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (γ J E b0 : ℝ) (deg : ℕ) (hγ : 0 < γ) (hJ : 0 < J) (hb0 : 0 < b0)
    (Kx P_high : H →L[ℂ] H) (ψ : H) (hψ : ‖ψ‖ = 1)
    (hcasimir : (b0 ^ 2 / 2) * ‖P_high ψ‖ ^ 2 ≤ (⟪ψ, Kx ψ⟫_ℂ).re)
    (hsite : (γ / J) * (⟪ψ, Kx ψ⟫_ℂ).re ≤ E + 2 * J * (deg : ℝ)) :
    ‖P_high ψ‖ ^ 2 ≤ (2 * J * (E + 2 * J * (deg : ℝ))) / (γ * b0 ^ 2) :=
  higgs_site_markov_band_bound γ J E b0 deg hγ hJ hb0 Kx P_high ψ hψ hcasimir hsite

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A_fast B_rem : H →L[ℂ] H) (P_shell : ℕ → H →L[ℂ] H)
    (hfast_comm : ∀ b : ℕ, A_fast * P_shell b = P_shell b * A_fast)
    (hrem_shift : ∀ b : ℕ, (1 - P_shell (b + 1)) * B_rem * P_shell b = 0)
    (hmono : ∀ a b : ℕ, a ≤ b → P_shell b * P_shell a = P_shell a) :
    ∀ (k b0 : ℕ) (s : Fin k → ℝ),
      (1 - P_shell (b0 + k)) *
        (List.ofFn fun i : Fin k =>
          NormedSpace.exp ((Complex.I * (s i : ℂ)) • A_fast) * B_rem *
            NormedSpace.exp ((-(Complex.I * (s i : ℂ))) • A_fast)).prod *
        P_shell b0 = 0 :=
  higgs_small_J_dyson_buffer A_fast B_rem P_shell hfast_comm hrem_shift hmono

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A W P_high : H →L[ℂ] H) (E E' C_comm : ℝ) (hE : 0 ≤ E) (hE' : 0 ≤ E') (hC : 0 ≤ C_comm)
    (ψ : H) (hψ : ‖ψ‖ = 1) (hW_norm : ‖W‖ ≤ 1)
    (hA_win : ‖(A + 1) ψ‖ ≤ 1 + E)
    (hcomm : ‖(A * W - W * A) ψ‖ ≤ C_comm)
    (hmarkov : (1 + E') * ‖P_high (W ψ)‖ ≤ ‖(A + 1) (W ψ)‖) :
    ‖(A + 1) (W ψ)‖ ≤ 1 + E + C_comm ∧
    ‖P_high (W ψ)‖ ≤ (1 + E + C_comm) / (1 + E') :=
  higgs_bond_insertion_readout A W P_high E E' C_comm hE hE' hC ψ hψ hW_norm hA_win hcomm hmarkov

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (H_g F : H →L[ℂ] H) (phys : Submodule ℂ H) (Eg Ephys BF : ℝ)
    (hBF : 0 ≤ BF)
    (hF_norm : ∀ v : H, |(⟪v, F v⟫_ℂ).re| ≤ BF * ‖v‖ ^ 2)
    (hEg_lb : ∀ v : H, Eg * ‖v‖ ^ 2 ≤ (⟪v, H_g v⟫_ℂ).re)
    (hphys_lb : ∀ v ∈ phys, Ephys * ‖v‖ ^ 2 ≤ (⟪v, (H_g + F) v⟫_ℂ).re)
    (hphys_inf : ∀ ε : ℝ, 0 < ε → ∃ v ∈ phys, ‖v‖ = 1 ∧ (⟪v, (H_g + F) v⟫_ℂ).re ≤ Ephys + ε)
    (htrial : ∀ ε : ℝ, 0 < ε → ∃ v ∈ phys, ‖v‖ = 1 ∧ (⟪v, H_g v⟫_ℂ).re ≤ Eg + ε) :
    Eg - BF ≤ Ephys ∧ Ephys ≤ Eg + BF :=
  staggered_phys_bottom_bounds H_g F phys Eg Ephys BF hBF hF_norm hEg_lb hphys_lb hphys_inf htrial

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : ℕ} (H_g F : H →L[ℂ] H) (T : Fin M → H →L[ℂ] H)
    (Eg Ephys BF C : ℝ)
    (hF_norm : ∀ v : H, |(⟪v, F v⟫_ℂ).re| ≤ BF * ‖v‖ ^ 2)
    (hEphys_ub : Ephys ≤ Eg + BF)
    (hpure_freeze : ∀ (S : Finset (Fin M)) (u : H),
      ∑ e ∈ S, (⟪u, T e u⟫_ℂ).re ≤
        ((⟪u, H_g u⟫_ℂ).re - Eg * ‖u‖ ^ 2) + C * (S.card : ℝ) * ‖u‖ ^ 2) :
    ∀ (S : Finset (Fin M)) (u : H),
      ∑ e ∈ S, (⟪u, T e u⟫_ℂ).re ≤
        ((⟪u, (H_g + F) u⟫_ℂ).re - Ephys * ‖u‖ ^ 2) +
          (C * (S.card : ℝ) + 2 * BF) * ‖u‖ ^ 2 :=
  staggered_simultaneous_freezing H_g F T Eg Ephys BF C hF_norm hEphys_ub hpure_freeze

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P : ℕ} (sys : ShellSystem H M P) (Win : Submodule ℂ H) [FiniteDimensional ℂ Win]
    (E BF : ℝ) (hE : 0 ≤ E) (hBF : 0 ≤ BF)
    (hWin_inv : ∀ ψ ∈ Win, sys.A ψ ∈ Win)
    (hWin_norm : ∀ ψ ∈ Win, ‖sys.A ψ‖ ≤ (E + 2 * BF) * ‖ψ‖)
    (S : Finset (Fin M)) (b : ℝ) :
    let α := sys.agmonAlpha
    let W := sys.diagWeight (sys.agmonWeight S α b)
    let C1 := sys.C0 + 1
    ∀ φ ∈ Win, ‖W φ‖ ≤ Real.sqrt 2 * Real.exp (2 * α * ((E + 2 * BF) + C1 * (S.card : ℝ))) * ‖φ‖ :=
  staggered_agmon_uniform_bound sys Win E BF hE hBF hWin_inv hWin_norm S b

example (C_par C_poly : ℝ) (deg_poly : ℕ)
    (hCpar : 1 ≤ C_par) (hCpoly : 0 < C_poly) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (M P : ℕ) (g E BF T ε R b0 m δ G_evol : ℝ),
        1 ≤ M → 0 < g → g ≤ 1 →
        0 ≤ E → 0 ≤ BF → 0 ≤ T → 0 < ε → ε ≤ 1 → 0 ≤ R →
        (P : ℝ) ≤ C_par * (M : ℝ) → BF ≤ C_par * (M : ℝ) →
        (∀ Af, Af = 1 + E + BF + Real.log (((2 + (M : ℝ)) * (2 + T)) / ε) →
          R ≤ C_par * (Real.sqrt Af + g * Af) ∧ b0 ≤ C_par * (g⁻¹ * Real.sqrt Af + Af)) →
        0 ≤ b0 →
        m ≤ C_par * ((1 + T) * (2 * (P : ℝ) / g ^ 2 + (M : ℝ) * (1 + R ^ 2) + BF) +
          Real.log (2 / ε) + 1) →
        0 ≤ m →
        ε / (C_par * (1 + T) * (M : ℝ) * (1 + R ^ 2 + BF)) ≤ δ →
        0 < δ → δ ≤ 1 →
        let L : ℝ := Real.log (((2 + (M : ℝ)) * (2 + T) * (2 + E) * (2 + g⁻¹)) / ε)
        G_evol ≤ C_poly * (M : ℝ) * (1 + T * (1 + R ^ 2)) *
          (1 + Real.log (1 + b0 + m) + Real.log (1 / δ)) ^ deg_poly →
        G_evol ≤ K * (M : ℝ) * (1 + T * (1 + R ^ 2)) * (1 + L) ^ deg_poly :=
  staggered_fixed_volume_gate_bound C_par C_poly deg_poly hCpar hCpoly

example (D p α β : ℕ)
    (C_gate C_V C_g c_ε t_phys E_phys : ℝ)
    (hC_gate : 0 < C_gate) (hC_V : 1 ≤ C_V) (hC_g : 1 ≤ C_g)
    (hc_ε : 0 < c_ε) (hc_ε1 : c_ε ≤ 1) (ht : 0 ≤ t_phys) (hE : 0 ≤ E_phys) :
    ∃ (K : ℝ) (q : ℕ), 0 < K ∧
      ∀ (a M g ε G_evol : ℝ),
        0 < a → a ≤ 1 →
        1 ≤ M → M ≤ C_V * a⁻¹ ^ D →
        0 < g → g ≤ 1 → g⁻¹ ≤ C_g * a⁻¹ ^ α →
        c_ε * a ^ β ≤ ε → ε ≤ 1 →
        let T : ℝ := t_phys / a
        let E : ℝ := a * E_phys
        let L : ℝ := Real.log (((2 + M) * (2 + T) * (2 + E) * (2 + g⁻¹)) / ε)
        G_evol ≤ C_gate * M * (1 + T * (1 + L ^ 2)) * (1 + L) ^ p →
        G_evol ≤ K * a⁻¹ ^ (D + 1) * (1 + Real.log (2 + a⁻¹)) ^ q :=
  physical_limit_gate_scaling D p α β C_gate C_V C_g c_ε t_phys E_phys hC_gate hC_V hC_g hc_ε
    hc_ε1 ht hE

example (y y_sim : ℝ → ℝ) (y_lim C_O : ℝ) (γ : ℕ)
    (hconv : Tendsto y (nhdsWithin 0 (Ioi 0)) (nhds y_lim))
    (hC : 0 ≤ C_O)
    (herr : ∀ a : ℝ, 0 < a → a ≤ 1 → |y_sim a - y a| ≤ (C_O * a⁻¹ ^ γ) * a ^ (γ + 1)) :
    Tendsto y_sim (nhdsWithin 0 (Ioi 0)) (nhds y_lim) :=
  physical_limit_readout_convergence y y_sim y_lim C_O γ hconv hC herr

end Digitization.StatementAudit
