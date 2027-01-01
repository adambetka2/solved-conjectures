module

public import ConformalDecomposition.QuantitativeNash
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import WeightedPullbacks.NormalShapes

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open Filter Topology Set Metric
open Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.MongeAmpere
open Wave3.Pullbacks Wave3.Pullbacks.Frame HigherOrderPDE.Waring

namespace ConformalDecomposition

section OrderZeroMachine

variable {n a d : ℕ}

def jet0 (z : Tower n 2 (R (a + d))) : R (a + d) :=
  z ⟨0, by omega⟩ 0

def jet1 (z : Tower n 2 (R (a + d))) (i : Fin n) : R (a + d) :=
  z ⟨1, by omega⟩ ![basisVector i]

def jet2 (z : Tower n 2 (R (a + d))) (i j : Fin n) : R (a + d) :=
  z ⟨2, by omega⟩ ![basisVector i, basisVector j]

lemma contDiff_jet0 (idx : Fin (a + d)) :
    ContDiff ℝ ∞ (fun z : Tower n 2 (R (a + d)) => jet0 z idx) :=
  ((contDiff_apply ℝ (fun _ : Fin (a + d) => ℝ) idx).comp
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => R n) (R (a + d)) 0).contDiff.comp
      (contDiff_apply ℝ (fun j : Fin 3 => ContinuousMultilinearMap ℝ (fun _ : Fin j.val => R n) (R (a + d))) ⟨0, by omega⟩)))

lemma contDiff_jet1 (i : Fin n) (idx : Fin (a + d)) :
    ContDiff ℝ ∞ (fun z : Tower n 2 (R (a + d)) => jet1 z i idx) :=
  ((contDiff_apply ℝ (fun _ : Fin (a + d) => ℝ) idx).comp
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => R n) (R (a + d)) ![basisVector i]).contDiff.comp
      (contDiff_apply ℝ (fun j : Fin 3 => ContinuousMultilinearMap ℝ (fun _ : Fin j.val => R n) (R (a + d))) ⟨1, by omega⟩)))

lemma contDiff_jet2 (i j : Fin n) (idx : Fin (a + d)) :
    ContDiff ℝ ∞ (fun z : Tower n 2 (R (a + d)) => jet2 z i j idx) :=
  ((contDiff_apply ℝ (fun _ : Fin (a + d) => ℝ) idx).comp
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R n) (R (a + d)) ![basisVector i, basisVector j]).contDiff.comp
      (contDiff_apply ℝ (fun j : Fin 3 => ContinuousMultilinearMap ℝ (fun _ : Fin j.val => R n) (R (a + d))) ⟨2, by omega⟩)))

lemma jet0_apply (X : R n → R (a + d)) (x : R n) :
    jet0 (jet 2 X x) = X x := by
  simp [jet0, jet, iteratedFDeriv_zero_apply]

lemma jet1_apply (X : R n → R (a + d)) (x : R n) (i : Fin n) :
    jet1 (jet 2 X x) i = d1 i X x := by
  simp [jet1, jet, d1, iteratedFDeriv_one_apply]

lemma jet2_apply {X : R n → R (a + d)} {x : R n} (hX : ContDiffAt ℝ ∞ X x) (i j : Fin n) :
    jet2 (jet 2 X x) i j = d2 i j X x := by
  rw [d2_eq_fderiv2 hX i j]
  simp only [jet2, jet]
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) X x ![basisVector i, basisVector j]
  simpa using h2

def w0Jet (c : Assignment a d) (z : Tower n 2 (R (a + d))) (r : Fin d) : ℝ :=
  match c r with
  | none => 1
  | some a₀ => jet0 z (Fin.castAdd d a₀)

def dw0Jet (c : Assignment a d) (z : Tower n 2 (R (a + d))) (r : Fin d) (i : Fin n) : ℝ :=
  match c r with
  | none => 0
  | some a₀ => jet1 z i (Fin.castAdd d a₀)

lemma contDiff_w0Jet (c : Assignment a d) (r : Fin d) :
    ContDiff ℝ ∞ (fun z : Tower n 2 (R (a + d)) => w0Jet c z r) := by
  unfold w0Jet
  cases c r with
  | none => exact contDiff_const
  | some a₀ => exact contDiff_jet0 (Fin.castAdd d a₀)

lemma contDiff_dw0Jet (c : Assignment a d) (r : Fin d) (i : Fin n) :
    ContDiff ℝ ∞ (fun z : Tower n 2 (R (a + d)) => dw0Jet c z r i) := by
  unfold dw0Jet
  cases c r with
  | none => exact contDiff_const
  | some a₀ => exact contDiff_jet1 i (Fin.castAdd d a₀)

def linMat0 (c : Assignment a d) (z : Tower n 2 (R (a + d))) :
    Matrix (Fin n ⊕ SymSlotP n 2) (Fin (a + d)) ℝ :=
  Matrix.of fun row idx =>
    match row with
    | Sum.inl j =>
      Fin.addCases (fun _ => (0 : ℝ))
        (fun r => (w0Jet c z r) ^ 2 * jet1 z j (Fin.natAdd a r)) idx
    | Sum.inr t =>
      let i := repT t 0
      let j := repT t 1
      Fin.addCases
        (fun a₀ => 2 * jet0 z (Fin.castAdd d a₀) *
          ∑ r ∈ Finset.univ.filter (fun r : Fin d => c r = some a₀),
            jet1 z i (Fin.natAdd a r) * jet1 z j (Fin.natAdd a r))
        (fun r =>
          -(2 * (w0Jet c z r) ^ 2 * jet2 z i j (Fin.natAdd a r)) -
          2 * w0Jet c z r *
            (dw0Jet c z r i * jet1 z j (Fin.natAdd a r) +
             dw0Jet c z r j * jet1 z i (Fin.natAdd a r))) idx

lemma contDiff_linMat0_entry (c : Assignment a d)
    (row : Fin n ⊕ SymSlotP n 2) (idx : Fin (a + d)) :
    ContDiff ℝ ∞ (fun z : Tower n 2 (R (a + d)) => linMat0 c z row idx) := by
  cases row with
  | inl j =>
    refine Fin.addCases (fun a₀ => ?_) (fun r => ?_) idx
    · simp only [linMat0, Matrix.of_apply, Fin.addCases_left]
      exact contDiff_const
    · simp only [linMat0, Matrix.of_apply, Fin.addCases_right]
      exact ((contDiff_w0Jet c r).pow 2).mul (contDiff_jet1 j (Fin.natAdd a r))
  | inr t =>
    refine Fin.addCases (fun a₀ => ?_) (fun r => ?_) idx
    · simp only [linMat0, Matrix.of_apply, Fin.addCases_left]
      exact (contDiff_const.mul (contDiff_jet0 (Fin.castAdd d a₀))).mul
        (ContDiff.sum fun r _ => (contDiff_jet1 (repT t 0) (Fin.natAdd a r)).mul
          (contDiff_jet1 (repT t 1) (Fin.natAdd a r)))
    · simp only [linMat0, Matrix.of_apply, Fin.addCases_right]
      exact ((contDiff_const.mul ((contDiff_w0Jet c r).pow 2)).mul
          (contDiff_jet2 (repT t 0) (repT t 1) (Fin.natAdd a r))).neg.sub
        ((contDiff_const.mul (contDiff_w0Jet c r)).mul
          (((contDiff_dw0Jet c r (repT t 0)).mul (contDiff_jet1 (repT t 1) (Fin.natAdd a r))).add
            ((contDiff_dw0Jet c r (repT t 1)).mul (contDiff_jet1 (repT t 0) (Fin.natAdd a r)))))

def sqSubMat (c : Assignment a d) (sel : (Fin n ⊕ SymSlotP n 2) ↪ Fin (a + d))
    (z : Tower n 2 (R (a + d))) :
    Matrix (Fin n ⊕ SymSlotP n 2) (Fin n ⊕ SymSlotP n 2) ℝ :=
  Matrix.of fun row col => linMat0 c z row (sel col)

def denom0 (c : Assignment a d) (sel : (Fin n ⊕ SymSlotP n 2) ↪ Fin (a + d))
    (z : Tower n 2 (R (a + d))) : ℝ :=
  (sqSubMat c sel z).det

lemma contDiff_denom0 (c : Assignment a d) (sel : (Fin n ⊕ SymSlotP n 2) ↪ Fin (a + d)) :
    ContDiff ℝ ∞ (denom0 c sel) := by
  unfold denom0
  rw [show (fun z => (sqSubMat c sel z).det) =
      fun z => ∑ σ : Equiv.Perm (Fin n ⊕ SymSlotP n 2),
        (Equiv.Perm.sign σ : ℝ) * ∏ i, sqSubMat c sel z (σ i) i by
    funext z; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]]
  exact ContDiff.sum fun σ _ => contDiff_const.mul
    (contDiff_prod fun i _ => contDiff_linMat0_entry c (σ i) (sel i))

lemma contDiff_adjugate_entry {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix ι ι ℝ} (hM : ∀ i j, ContDiff ℝ ∞ (fun z => M z i j)) (i j : ι) :
    ContDiff ℝ ∞ (fun z => (M z).adjugate i j) := by
  have heq : (fun z => (M z).adjugate i j) =
      fun z => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
        ∏ k : ι, (Matrix.updateRow (M z) j (Pi.single i 1)) (σ k) k := by
    funext z
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun k _ => ?_)
  by_cases hk : σ k = j
  · simp [Matrix.updateRow_apply, hk]; exact contDiff_const
  · simp [Matrix.updateRow_apply, hk]; exact hM (σ k) k

def num0Linear (c : Assignment a d) (sel : (Fin n ⊕ SymSlotP n 2) ↪ Fin (a + d))
    (z : Tower n 2 (R (a + d))) : Tower n 2 (Mat n) →ₗ[ℝ] R (a + d) where
  toFun H idx :=
    ∑ col ∈ Finset.univ.filter (fun col : Fin n ⊕ SymSlotP n 2 => sel col = idx),
      ∑ t : SymSlotP n 2, (sqSubMat c sel z).adjugate col (Sum.inr t) *
        H ⟨0, by omega⟩ 0 (repT t 0) (repT t 1)
  map_add' H₁ H₂ := by
    funext idx
    simp only [Pi.add_apply, add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' s H := by
    funext idx
    simp only [Pi.smul_apply, smul_apply, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun col _ => Finset.sum_congr rfl fun t _ => by ring

def num0 (c : Assignment a d) (sel : (Fin n ⊕ SymSlotP n 2) ↪ Fin (a + d))
    (z : Tower n 2 (R (a + d))) : Lin (Tower n 2 (Mat n)) (R (a + d)) :=
  (num0Linear c sel z).toContinuousLinearMap

lemma contDiff_num0 (c : Assignment a d) (sel : (Fin n ⊕ SymSlotP n 2) ↪ Fin (a + d)) :
    ContDiff ℝ ∞ (num0 c sel) := by
  refine contDiff_clm_apply_iff.mpr fun H => contDiff_pi.mpr fun idx => ?_
  change ContDiff ℝ ∞ fun z : Tower n 2 (R (a + d)) =>
    ∑ col ∈ Finset.univ.filter (fun col : Fin n ⊕ SymSlotP n 2 => sel col = idx),
      ∑ t : SymSlotP n 2, (sqSubMat c sel z).adjugate col (Sum.inr t) *
        H ⟨0, by omega⟩ 0 (repT t 0) (repT t 1)
  refine ContDiff.sum fun col _ => ContDiff.sum fun t _ => ?_
  exact (contDiff_adjugate_entry (fun r k => contDiff_linMat0_entry c r (sel k)) col (Sum.inr t)).mul
    contDiff_const

lemma sqSubMat_mul_num0 (c : Assignment a d) (sel : (Fin n ⊕ SymSlotP n 2) ↪ Fin (a + d))
    (z : Tower n 2 (R (a + d))) (H : Tower n 2 (Mat n)) (row : Fin n ⊕ SymSlotP n 2) :
    ∑ idx : Fin (a + d), linMat0 c z row idx * num0 c sel z H idx =
      denom0 c sel z *
        match row with
        | Sum.inl _ => 0
        | Sum.inr t => H ⟨0, by omega⟩ 0 (repT t 0) (repT t 1) := by
  let v : (Fin n ⊕ SymSlotP n 2) → ℝ := fun col =>
    ∑ t : SymSlotP n 2, (sqSubMat c sel z).adjugate col (Sum.inr t) *
      H ⟨0, by omega⟩ 0 (repT t 0) (repT t 1)
  have hnum (idx : Fin (a + d)) : num0 c sel z H idx =
      ∑ col ∈ Finset.univ.filter (fun col => sel col = idx), v col := rfl
  have hsum_emb : ∑ idx : Fin (a + d), linMat0 c z row idx * num0 c sel z H idx =
      ∑ col : Fin n ⊕ SymSlotP n 2, sqSubMat c sel z row col * v col := by
    simp_rw [hnum, Finset.mul_sum]
    rw [← Finset.sum_fiberwise Finset.univ sel (fun col => sqSubMat c sel z row col * v col)]
    refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun col hcol => ?_
    rw [← (Finset.mem_filter.mp hcol).2]
    rfl
  rw [hsum_emb]
  let rhs : (Fin n ⊕ SymSlotP n 2) → ℝ := fun r =>
    match r with
    | Sum.inl _ => 0
    | Sum.inr t => H ⟨0, by omega⟩ 0 (repT t 0) (repT t 1)
  have hv_eq (col : Fin n ⊕ SymSlotP n 2) :
      v col = ((sqSubMat c sel z).adjugate.mulVec rhs) col := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp [v, rhs]
  simp_rw [hv_eq]
  change ((sqSubMat c sel z).mulVec ((sqSubMat c sel z).adjugate.mulVec rhs)) row = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul]
  rfl

def orderZeroMachine (c : Assignment a d) (sel : (Fin n ⊕ SymSlotP n 2) ↪ Fin (a + d)) :
    GenMachine (sqOp (n := n) c) 2 where
  domain := {z : Tower n 2 (R (a + d)) | denom0 c sel z ≠ 0}
  coeff := fun z => (denom0 c sel z)⁻¹ • num0 c sel z
  isOpen := isOpen_ne_fun (contDiff_denom0 c sel).continuous continuous_const
  regular := fun z hz =>
    (((contDiff_denom0 c sel).contDiffAt.inv hz).smul (contDiff_num0 c sel).contDiffAt).contDiffWithinAt
  solves := by
    intro X h x hX hdom hh hval
    have hdom_open : IsOpen {z : Tower n 2 (R (a + d)) | denom0 c sel z ≠ 0} :=
      isOpen_ne_fun (contDiff_denom0 c sel).continuous continuous_const
    have hdom_ev : ∀ᶠ y in 𝓝 x, denom0 c sel (jet 2 X y) ≠ 0 :=
      (jet_smooth hX.atPt 2).continuousAt (hdom_open.mem_nhds hdom)
    let V : R n → R (a + d) := fun y => ((denom0 c sel (jet 2 X y))⁻¹ • num0 c sel (jet 2 X y)) (jet 2 h y)
    have hV_reg : Reg V x := by
      filter_upwards [eventually_eventually_nhds.mpr hX, eventually_eventually_nhds.mpr hh,
        eventually_eventually_nhds.mpr hdom_ev] with y hyX hyh hydom
      have hX_y : ContDiffAt ℝ ∞ X y := hyX.self_of_nhds
      have hh_y : ContDiffAt ℝ ∞ h y := hyh.self_of_nhds
      have hd_y : denom0 c sel (jet 2 X y) ≠ 0 := hydom.self_of_nhds
      have hc_at : ContDiffAt ℝ ∞ (fun z => (denom0 c sel z)⁻¹ • num0 c sel z) (jet 2 X y) :=
        ((contDiff_denom0 c sel).contDiffAt.inv hd_y).smul (contDiff_num0 c sel).contDiffAt
      exact (hc_at.comp y (jet_smooth hX_y 2)).clm_apply (jet_smooth hh_y 2)
    have hrow_ev : ∀ᶠ y in 𝓝 x, ∀ row : Fin n ⊕ SymSlotP n 2,
        ∑ idx : Fin (a + d), linMat0 c (jet 2 X y) row idx * V y idx =
          match row with
          | Sum.inl _ => 0
          | Sum.inr t => h y (repT t 0) (repT t 1) := by
      filter_upwards [hdom_ev] with y hy row
      have hmul := sqSubMat_mul_num0 c sel (jet 2 X y) (jet 2 h y) row
      have hVy (idx : Fin (a + d)) : V y idx = (denom0 c sel (jet 2 X y))⁻¹ * num0 c sel (jet 2 X y) (jet 2 h y) idx := rfl
      simp_rw [hVy, ← mul_assoc, mul_comm _ ((denom0 c sel (jet 2 X y))⁻¹), mul_assoc, ← Finset.mul_sum]
      rw [hmul, ← mul_assoc, inv_mul_cancel₀ hy, one_mul]
      cases row with
      | inl _ => rfl
      | inr t => simp [jet, iteratedFDeriv_zero_apply]
    have horth_ev (j : Fin n) :
        (fun y => ∑ r : Fin d, (wVal c X r y) ^ 2 * zDeriv X r j y * V y (Fin.natAdd a r)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hrow_ev] with y hy
      have hj := hy (Sum.inl j)
      rw [Fin.sum_univ_add] at hj
      have hleft : ∑ a₀ : Fin a, linMat0 c (jet 2 X y) (Sum.inl j) (Fin.castAdd d a₀) *
          V y (Fin.castAdd d a₀) = 0 :=
        Finset.sum_eq_zero fun a₀ _ => by simp [linMat0]
      rw [hleft, zero_add] at hj
      refine Eq.trans ?_ hj
      refine Finset.sum_congr rfl fun r _ => ?_
      have hw : w0Jet c (jet 2 X y) r = wVal c X r y := by
        unfold w0Jet wVal; cases c r <;> simp [jet0_apply]
      have hz : jet1 (jet 2 X y) j (Fin.natAdd a r) = zDeriv X r j y := by
        simp [jet1_apply, zDeriv]
      simp [linMat0, hw, hz]
    have hdiff_orth (i j : Fin n) :
        ∑ r : Fin d, (wVal c X r x) ^ 2 * zDeriv X r j x * zDeriv V r i x =
        ∑ r : Fin d, (-((wVal c X r x) ^ 2 * d2 i j X x (Fin.natAdd a r)) -
          2 * wVal c X r x * d1 i (wVal c X r) x * zDeriv X r j x) * V x (Fin.natAdd a r) := by
      have hd0 : d1 i (fun y => ∑ r : Fin d, (wVal c X r y) ^ 2 * zDeriv X r j y * V y (Fin.natAdd a r)) x = 0 := by
        rw [d1_congr (horth_ev j) i]; simp [d1]
      have hterm_diff (r : Fin d) :
          DifferentiableAt ℝ (fun y => (wVal c X r y) ^ 2 * zDeriv X r j y * V y (Fin.natAdd a r)) x :=
        ((((reg_wVal (c := c) hX r).atPt.differentiableAt (by simp)).pow 2).mul
          ((reg_zDeriv hX r j).atPt.differentiableAt (by simp))).mul
          ((reg_coord hV_reg (Fin.natAdd a r)).atPt.differentiableAt (by simp))
      rw [d1_sum hterm_diff i] at hd0
      have hterm_val (r : Fin d) :
          d1 i (fun y => (wVal c X r y) ^ 2 * zDeriv X r j y * V y (Fin.natAdd a r)) x =
            (2 * wVal c X r x * d1 i (wVal c X r) x * zDeriv X r j x +
             (wVal c X r x) ^ 2 * d2 i j X x (Fin.natAdd a r)) * V x (Fin.natAdd a r) +
            (wVal c X r x) ^ 2 * zDeriv X r j x * zDeriv V r i x := by
        have hw_d := (reg_wVal (c := c) hX r).atPt.differentiableAt (by simp)
        have hz_d := (reg_zDeriv hX r j).atPt.differentiableAt (by simp)
        have hV_d := (reg_coord hV_reg (Fin.natAdd a r)).atPt.differentiableAt (by simp)
        have hsq_d : DifferentiableAt ℝ (fun y => wVal c X r y ^ 2) x := hw_d.pow 2
        have hmul_d : DifferentiableAt ℝ (fun y => wVal c X r y ^ 2 * zDeriv X r j y) x :=
          hsq_d.mul hz_d
        rw [d1_fun_mul hmul_d hV_d i, d1_fun_mul hsq_d hz_d i]
        have hsq : (fun y => wVal c X r y ^ 2) = fun y => wVal c X r y * wVal c X r y := by
          funext y; ring
        rw [hsq, d1_fun_mul hw_d hw_d i]
        have hz2 : d1 i (zDeriv X r j) x = d2 i j X x (Fin.natAdd a r) := by
          have hd1X := (reg_d1 hX j).atPt.differentiableAt (by simp)
          exact d1_eval_coord hd1X i (Fin.natAdd a r)
        have hVz : d1 i (fun y => V y (Fin.natAdd a r)) x = zDeriv V r i x :=
          d1_eval_coord (hV_reg.atPt.differentiableAt (by simp)) i (Fin.natAdd a r)
        rw [hz2, hVz]
        ring
      simp_rw [hterm_val, Finset.sum_add_distrib] at hd0
      have heq0 : ∑ r : Fin d, (wVal c X r x) ^ 2 * zDeriv X r j x * zDeriv V r i x =
          - ∑ r : Fin d, (2 * wVal c X r x * d1 i (wVal c X r) x * zDeriv X r j x +
             (wVal c X r x) ^ 2 * d2 i j X x (Fin.natAdd a r)) * V x (Fin.natAdd a r) := by
        linarith
      rw [heq0, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    funext i j
    let t : SymSlotP n 2 := slotOf i j
    have hsym_h : h x i j = h x (repT t 0) (repT t 1) := by
      have hvx : IsSymMat (h x) := hval.self_of_nhds
      rcases indices i j with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1]
      · rw [h0, h1, hvx i j]
    have hsym_var : sqVar c X V x i j = sqVar c X V x (repT t 0) (repT t 1) := by
      rcases indices i j with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1]
      · rw [h0, h1, sqVar_symm c X V x i j]
    change sqVar c X V x i j = h x i j
    rw [hsym_h, hsym_var]
    set p := repT t 0
    set q := repT t 1
    have hrow_t := hrow_ev.self_of_nhds (Sum.inr t)
    rw [Fin.sum_univ_add] at hrow_t
    have hvar_eq : sqVar c X V x p q =
        ∑ idx : Fin (a + d), linMat0 c (jet 2 X x) (Sum.inr t) idx * V x idx := by
      rw [Fin.sum_univ_add]
      have hV1 : ∑ r : Fin d, 2 • (wVal c X r x * wVar c V r x * (zDeriv X r p x * zDeriv X r q x)) =
          ∑ a₀ : Fin a, linMat0 c (jet 2 X x) (Sum.inr t) (Fin.castAdd d a₀) * V x (Fin.castAdd d a₀) := by
        have h1 : ∀ a₀ : Fin a, linMat0 c (jet 2 X x) (Sum.inr t) (Fin.castAdd d a₀) * V x (Fin.castAdd d a₀) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin d => c r = some a₀),
              2 * wVal c X r x * wVar c V r x * (zDeriv X r p x * zDeriv X r q x) := by
          intro a₀
          simp only [linMat0, Matrix.of_apply, Fin.addCases_left, jet0_apply, jet1_apply]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hcr : c r = some a₀ := (Finset.mem_filter.mp hr).2
          simp only [wVal, wVar, zDeriv, hcr]
          change 2 * X x (Fin.castAdd d a₀) * (d1 p X x (Fin.natAdd a r) * d1 q X x (Fin.natAdd a r)) *
              V x (Fin.castAdd d a₀) =
            2 * X x (Fin.castAdd d a₀) * V x (Fin.castAdd d a₀) *
              (d1 p X x (Fin.natAdd a r) * d1 q X x (Fin.natAdd a r))
          ring
        simp_rw [h1]
        have hsplit : ∑ r : Fin d, 2 • (wVal c X r x * wVar c V r x * (zDeriv X r p x * zDeriv X r q x)) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin d => (c r).isSome),
              2 * wVal c X r x * wVar c V r x * (zDeriv X r p x * zDeriv X r q x) := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun r : Fin d => (c r).isSome) Finset.univ)]
          · refine Finset.sum_congr rfl fun r _ => by simp [nsmul_eq_mul]; ring
          · intro r _ hnot
            rw [Finset.mem_filter] at hnot
            cases hcr : c r with
            | none => simp [wVar, hcr]
            | some a₀ => exact False.elim (hnot ⟨Finset.mem_univ r, by simp [hcr]⟩)
        rw [hsplit]
        symm
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext r
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          cases c r <;> simp
        · intro a₁ _ a₂ _ hne
          apply Finset.disjoint_left.mpr
          intro r hr1 hr2
          rw [Finset.mem_filter] at hr1 hr2
          exact hne (Option.some.inj (hr1.2.symm.trans hr2.2))
      have hV2 : ∑ r : Fin d, (wVal c X r x * wVal c X r x * (zDeriv X r p x * zDeriv V r q x) +
            wVal c X r x * wVal c X r x * (zDeriv V r p x * zDeriv X r q x)) =
          ∑ r : Fin d, linMat0 c (jet 2 X x) (Sum.inr t) (Fin.natAdd a r) * V x (Fin.natAdd a r) := by
        rw [Finset.sum_add_distrib]
        have he1 : ∑ r : Fin d, wVal c X r x * wVal c X r x * (zDeriv X r p x * zDeriv V r q x) =
            ∑ r : Fin d, (wVal c X r x) ^ 2 * zDeriv X r p x * zDeriv V r q x :=
          Finset.sum_congr rfl fun r _ => by ring
        have he2 : ∑ r : Fin d, wVal c X r x * wVal c X r x * (zDeriv V r p x * zDeriv X r q x) =
            ∑ r : Fin d, (wVal c X r x) ^ 2 * zDeriv X r q x * zDeriv V r p x :=
          Finset.sum_congr rfl fun r _ => by ring
        rw [he1, he2, hdiff_orth q p, hdiff_orth p q, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hw0 : w0Jet c (jet 2 X x) r = wVal c X r x := by
          unfold w0Jet wVal; cases c r <;> simp [jet0_apply]
        have hdw (l : Fin n) : dw0Jet c (jet 2 X x) r l = d1 l (wVal c X r) x := by
          unfold dw0Jet wVal
          cases c r with
          | none => simp [d1]
          | some a₀ =>
            rw [jet1_apply]
            exact (d1_eval_coord (hX.atPt.differentiableAt (by simp)) l (Fin.castAdd d a₀)).symm
        have hz1 (l : Fin n) : jet1 (jet 2 X x) l (Fin.natAdd a r) = zDeriv X r l x := by
          simp [jet1_apply, zDeriv]
        have hz2 : jet2 (jet 2 X x) p q (Fin.natAdd a r) = d2 p q X x (Fin.natAdd a r) := by
          rw [jet2_apply hX.atPt]
        have hcomm : d2 q p X x (Fin.natAdd a r) = d2 p q X x (Fin.natAdd a r) := by
          rw [d2_comm hX.atPt q p]
        simp only [linMat0, Matrix.of_apply, Fin.addCases_right]
        change (-(wVal c X r x ^ 2 * d2 q p X x (Fin.natAdd a r)) -
            2 * wVal c X r x * d1 q (wVal c X r) x * zDeriv X r p x) * V x (Fin.natAdd a r) +
          (-(wVal c X r x ^ 2 * d2 p q X x (Fin.natAdd a r)) -
            2 * wVal c X r x * d1 p (wVal c X r) x * zDeriv X r q x) * V x (Fin.natAdd a r) =
          (-(2 * w0Jet c (jet 2 X x) r ^ 2 * jet2 (jet 2 X x) p q (Fin.natAdd a r)) -
            2 * w0Jet c (jet 2 X x) r *
              (dw0Jet c (jet 2 X x) r p * jet1 (jet 2 X x) q (Fin.natAdd a r) +
               dw0Jet c (jet 2 X x) r q * jet1 (jet 2 X x) p (Fin.natAdd a r))) * V x (Fin.natAdd a r)
        rw [hw0, hdw p, hdw q, hz1 p, hz1 q, hz2, hcomm]
        ring
      have hsq : sqVar c X V x p q =
          (∑ r : Fin d, 2 • (wVal c X r x * wVar c V r x * (zDeriv X r p x * zDeriv X r q x))) +
          ∑ r : Fin d, (wVal c X r x * wVal c X r x * (zDeriv X r p x * zDeriv V r q x) +
            wVal c X r x * wVal c X r x * (zDeriv V r p x * zDeriv X r q x)) := by
        unfold sqVar
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hsq, hV1, hV2]
    rw [hvar_eq, Fin.sum_univ_add]
    exact hrow_t

end OrderZeroMachine

section ScalingAndBoost

variable {n a d : ℕ}

lemma jet2_rescaleMap_potential {r : ℝ} (hr : r ≠ 0) {X : R n → R (a + d)} (hX : ContDiff ℝ ∞ X)
    (x : R n) (i j : Fin n) (k : Fin d) :
    jet2 (jet 2 (rescaleMap a d r X) x) i j (Fin.natAdd a k) =
      r * jet2 (jet 2 X (r • x)) i j (Fin.natAdd a k) := by
  have hXr : ContDiff ℝ ∞ (rescaleMap a d r X) := contDiff_rescaleMap hX
  rw [jet2_apply hXr.contDiffAt, jet2_apply hX.contDiffAt]
  have hd1_eq : (fun y => d1 j (rescaleMap a d r X) y (Fin.natAdd a k)) =
      fun y => d1 j X (r • y) (Fin.natAdd a k) :=
    funext fun y => zDeriv_rescaleMap hr hX.contDiffAt k j
  have h1 : d2 i j (rescaleMap a d r X) x (Fin.natAdd a k) =
      d1 i (fun y => d1 j (rescaleMap a d r X) y (Fin.natAdd a k)) x :=
    (d1_eval_coord ((reg_d1 (Reg.of_global hXr) j).atPt.differentiableAt (by simp)) i (Fin.natAdd a k)).symm
  have h2 : d2 i j X (r • x) (Fin.natAdd a k) =
      d1 i (fun y => d1 j X y (Fin.natAdd a k)) (r • x) :=
    (d1_eval_coord ((reg_d1 (Reg.of_global hX) j).atPt.differentiableAt (by simp)) i (Fin.natAdd a k)).symm
  rw [h1, h2, hd1_eq]
  let f : R n → ℝ := fun y => d1 j X y (Fin.natAdd a k)
  let L : R n →L[ℝ] R n := r • ContinuousLinearMap.id ℝ (R n)
  have hf_diff : DifferentiableAt ℝ f (r • x) :=
    (reg_zDeriv (Reg.of_global hX) k j).atPt.differentiableAt (by simp)
  have hcomp : fderiv ℝ (f ∘ L) x = (fderiv ℝ f (r • x)).comp L :=
    (hf_diff.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ L) x (basisVector i) = r * fderiv ℝ f (r • x) (basisVector i)
  rw [hcomp]
  simp [L, smul_eq_mul]

lemma jet1_rescaleMap_weight (r : ℝ) {X : R n → R (a + d)} (hX : ContDiff ℝ ∞ X)
    (x : R n) (i : Fin n) (a₀ : Fin a) :
    jet1 (jet 2 (rescaleMap a d r X) x) i (Fin.castAdd d a₀) =
      r * jet1 (jet 2 X (r • x)) i (Fin.castAdd d a₀) := by
  have hXr : ContDiff ℝ ∞ (rescaleMap a d r X) := contDiff_rescaleMap hX
  rw [jet1_apply, jet1_apply]
  have h1 := d1_eval_coord (hXr.differentiable (by simp) x) i (Fin.castAdd d a₀)
  have h2 := d1_eval_coord (hX.differentiable (by simp) (r • x)) i (Fin.castAdd d a₀)
  rw [← h1, ← h2]
  have hfn : (fun y => rescaleMap a d r X y (Fin.castAdd d a₀)) =
      fun y => (fun z => X z (Fin.castAdd d a₀)) ((r • ContinuousLinearMap.id ℝ (R n)) y) :=
    funext fun y => rescaleMap_weight r X y a₀
  rw [hfn]
  let f : R n → ℝ := fun z => X z (Fin.castAdd d a₀)
  let L : R n →L[ℝ] R n := r • ContinuousLinearMap.id ℝ (R n)
  have hf_diff : DifferentiableAt ℝ f (r • x) :=
    (contDiff_pi.mp hX (Fin.castAdd d a₀)).differentiable (by simp) (r • x)
  have hcomp : fderiv ℝ (f ∘ L) x = (fderiv ℝ f (r • x)).comp L :=
    (hf_diff.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ L) x (basisVector i) = r * fderiv ℝ f (r • x) (basisVector i)
  rw [hcomp]
  simp [L, smul_eq_mul]

lemma symDim_eq_card (n : ℕ) : Fintype.card (SymSlotP n 2) = symDim n 2 := by
  simp [SymSlotP, symDim, Sym.card_sym_eq_choose]

lemma denom0_rescaleMap {c : Assignment a d} (sel : (Fin n ⊕ SymSlotP n 2) ↪ Fin (a + d))
    {r : ℝ} (hr : r ≠ 0) {X : R n → R (a + d)} (hX : ContDiff ℝ ∞ X) (x : R n)
    (hdet0 : denom0 c sel (jet 2 X 0) ≠ 0) :
    let k_a := (Finset.univ.filter (fun col : Fin n ⊕ SymSlotP n 2 => (sel col).val < a)).card
    k_a ≤ symDim n 2 ∧
    denom0 c sel (jet 2 (rescaleMap a d r X) x) =
      r ^ (symDim n 2 - k_a) * denom0 c sel (jet 2 X (r • x)) := by
  let k_a := (Finset.univ.filter (fun col : Fin n ⊕ SymSlotP n 2 => (sel col).val < a)).card
  have hka_le : k_a ≤ symDim n 2 := by
    by_contra hgt
    push Not at hgt
    apply hdet0
    unfold denom0
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hex : ∃ col : Fin n ⊕ SymSlotP n 2, (sel col).val < a ∧ (σ col).isLeft := by
      by_contra hall
      push Not at hall
      let S := Finset.univ.filter (fun col : Fin n ⊕ SymSlotP n 2 => (sel col).val < a)
      have hmaps : ∀ col ∈ S, ∃ t : SymSlotP n 2, σ col = Sum.inr t := by
        intro col hcol
        have h1 := hall col (Finset.mem_filter.mp hcol).2
        cases hσ : σ col with
        | inl _ => simp [hσ] at h1
        | inr t => exact ⟨t, rfl⟩
      let f : S → SymSlotP n 2 := fun col => (hmaps col.val col.property).choose
      have hf_inj : Function.Injective f := by
        intro c₁ c₂ heq
        have h1 := (hmaps c₁.val c₁.property).choose_spec
        have h2 := (hmaps c₂.val c₂.property).choose_spec
        exact Subtype.ext (σ.injective (h1.trans ((congrArg Sum.inr heq).trans h2.symm)))
      have hcard := Fintype.card_le_of_injective f hf_inj
      rw [Fintype.card_coe, symDim_eq_card] at hcard
      exact (not_le_of_gt hgt) hcard
    obtain ⟨col, hlt, hleft⟩ := hex
    cases hσ : σ col with
    | inr _ => simp [hσ] at hleft
    | inl j =>
      have hzero : sqSubMat c sel (jet 2 X 0) (σ col) col = 0 := by
        rw [hσ]
        have hcast : sel col = Fin.castAdd d ⟨(sel col).val, hlt⟩ := Fin.ext rfl
        simp only [sqSubMat, Matrix.of_apply, linMat0]
        rw [hcast, Fin.addCases_left]
      rw [Finset.prod_eq_zero (f := fun i => sqSubMat c sel (jet 2 X 0) (σ i) i) (Finset.mem_univ col) hzero, smul_zero]
  refine ⟨hka_le, ?_⟩
  let rowScale : (Fin n ⊕ SymSlotP n 2) → ℝ := Sum.elim (fun _ => 1) (fun _ => r)
  let colScale : (Fin n ⊕ SymSlotP n 2) → ℝ := fun col => if (sel col).val < a then r⁻¹ else 1
  have hentry (row col : Fin n ⊕ SymSlotP n 2) :
      sqSubMat c sel (jet 2 (rescaleMap a d r X) x) row col =
        rowScale row * sqSubMat c sel (jet 2 X (r • x)) row col * colScale col := by
    have hXr : ContDiff ℝ ∞ (rescaleMap a d r X) := contDiff_rescaleMap hX
    have hw (k : Fin d) : w0Jet c (jet 2 (rescaleMap a d r X) x) k = w0Jet c (jet 2 X (r • x)) k := by
      unfold w0Jet; cases c k <;> simp [jet0_apply, rescaleMap_weight]
    have hdw (k : Fin d) (l : Fin n) :
        dw0Jet c (jet 2 (rescaleMap a d r X) x) k l = r * dw0Jet c (jet 2 X (r • x)) k l := by
      unfold dw0Jet
      cases c k with
      | none => simp
      | some a₀ => exact jet1_rescaleMap_weight r hX x l a₀
    have hz1 (k : Fin d) (l : Fin n) :
        jet1 (jet 2 (rescaleMap a d r X) x) l (Fin.natAdd a k) =
          jet1 (jet 2 X (r • x)) l (Fin.natAdd a k) := by
      simpa [jet1_apply, zDeriv] using zDeriv_rescaleMap hr hX.contDiffAt k l
    have hz2 (k : Fin d) (i j : Fin n) :
        jet2 (jet 2 (rescaleMap a d r X) x) i j (Fin.natAdd a k) =
          r * jet2 (jet 2 X (r • x)) i j (Fin.natAdd a k) :=
      jet2_rescaleMap_potential hr hX x i j k
    cases row with
    | inl j =>
      by_cases hlt : (sel col).val < a
      · have hcast : sel col = Fin.castAdd d ⟨(sel col).val, hlt⟩ := Fin.ext rfl
        simp only [sqSubMat, Matrix.of_apply, rowScale, colScale, ite_eq_left hlt]
        rw [hcast]; simp only [linMat0, Matrix.of_apply, Fin.addCases_left, mul_zero, zero_mul]
      · have hnat : sel col = Fin.natAdd a ⟨(sel col).val - a, by omega⟩ := Fin.ext (by simp; omega)
        simp only [sqSubMat, Matrix.of_apply, colScale, ite_eq_right hlt]
        rw [hnat]
        simp only [linMat0, Matrix.of_apply, Fin.addCases_right, rowScale, Sum.elim_inl,
          one_mul, mul_one, hw, hz1]
    | inr t =>
      by_cases hlt : (sel col).val < a
      · have hcast : sel col = Fin.castAdd d ⟨(sel col).val, hlt⟩ := Fin.ext rfl
        simp only [sqSubMat, Matrix.of_apply, colScale, ite_eq_left hlt]
        rw [hcast]
        simp only [linMat0, Matrix.of_apply, Fin.addCases_left, rowScale, Sum.elim_inr,
          jet0_apply, rescaleMap_weight]
        have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin d => c k = some ⟨(sel col).val, hlt⟩),
            jet1 (jet 2 (rescaleMap a d r X) x) (repT t 0) (Fin.natAdd a k) *
            jet1 (jet 2 (rescaleMap a d r X) x) (repT t 1) (Fin.natAdd a k) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin d => c k = some ⟨(sel col).val, hlt⟩),
            jet1 (jet 2 X (r • x)) (repT t 0) (Fin.natAdd a k) *
            jet1 (jet 2 X (r • x)) (repT t 1) (Fin.natAdd a k) :=
          Finset.sum_congr rfl fun k _ => by rw [hz1, hz1]
        rw [hsum]
        field_simp [hr]
      · have hnat : sel col = Fin.natAdd a ⟨(sel col).val - a, by omega⟩ := Fin.ext (by simp; omega)
        simp only [sqSubMat, Matrix.of_apply, colScale, ite_eq_right hlt]
        rw [hnat]
        simp only [linMat0, Matrix.of_apply, Fin.addCases_right, rowScale, Sum.elim_inr,
          mul_one, hw, hdw, hz1, hz2]
        ring
  have hmat_eq : sqSubMat c sel (jet 2 (rescaleMap a d r X) x) =
      Matrix.diagonal rowScale * sqSubMat c sel (jet 2 X (r • x)) * Matrix.diagonal colScale := by
    ext row col
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hentry row col]
  unfold denom0
  rw [hmat_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hprod_row : ∏ row : Fin n ⊕ SymSlotP n 2, rowScale row = r ^ symDim n 2 := by
    rw [Fintype.prod_sum_type]
    simp [rowScale, Finset.prod_const, Finset.card_univ, symDim_eq_card]
  have hprod_col : ∏ col : Fin n ⊕ SymSlotP n 2, colScale col = (r⁻¹) ^ k_a := by
    have h1 : ∏ col : Fin n ⊕ SymSlotP n 2, colScale col =
        ∏ col ∈ Finset.univ.filter (fun col : Fin n ⊕ SymSlotP n 2 => (sel col).val < a), r⁻¹ := by
      rw [← Finset.prod_subset (Finset.filter_subset (fun col => (sel col).val < a) Finset.univ)]
      · refine Finset.prod_congr rfl fun col hcol => ite_eq_left (Finset.mem_filter.mp hcol).2
      · intro col _ hnot
        rw [Finset.mem_filter] at hnot
        exact ite_eq_right (fun h => hnot ⟨Finset.mem_univ col, h⟩)
    rw [h1, Finset.prod_const]
  rw [hprod_row, hprod_col]
  have hpow : r ^ symDim n 2 * (r⁻¹) ^ k_a = r ^ (symDim n 2 - k_a) := by
    rw [inv_pow, ← div_eq_mul_inv, pow_sub₀ r hr hka_le, div_eq_mul_inv]
  calc
    r ^ symDim n 2 * (sqSubMat c sel (jet 2 X (r • x))).det * (r⁻¹) ^ k_a
        = (r ^ symDim n 2 * (r⁻¹) ^ k_a) * (sqSubMat c sel (jet 2 X (r • x))).det := by ring
    _ = r ^ (symDim n 2 - k_a) * (sqSubMat c sel (jet 2 X (r • x))).det := by rw [hpow]

lemma iteratedFDeriv_bilin_vanish {E F G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {x : E} {p q : ℕ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hfp : ∀ l < p, iteratedFDeriv ℝ l f x = 0)
    (hgq : ∀ l < q, iteratedFDeriv ℝ l g x = 0) :
    ∀ l < p + q, iteratedFDeriv ℝ l (fun y => L (f y) (g y)) x = 0 := by
  intro l hl
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := l) (by simp) (by simp)
  obtain ⟨v, hv, hgv⟩ := hg.contDiffOn (m := l) (by simp) (by simp)
  obtain ⟨w, hw, hwop, hzw⟩ := _root_.mem_nhds_iff.mp (inter_mem hu hv)
  have hle := L.norm_iteratedFDerivWithin_le_of_bilinear
    (hfu.mono fun y hy => (hw hy).1) (hgv.mono fun y hy => (hw hy).2) hwop.uniqueDiffOn hzw (n := l) le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hwop hzw] at hle
  have hsum : ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (l - i) g x‖ = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    by_cases hlt : i < p
    · rw [hfp i hlt, norm_zero, mul_zero, zero_mul]
    · have hq : l - i < q := by omega
      rw [hgq (l - i) hq, norm_zero, mul_zero]
  rw [hsum, mul_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

lemma iteratedFDeriv_mul_vanish {f g : R n → ℝ} {p q : ℕ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hfp : ∀ l < p, iteratedFDeriv ℝ l f 0 = 0)
    (hgq : ∀ l < q, iteratedFDeriv ℝ l g 0 = 0) :
    ∀ l < p + q, iteratedFDeriv ℝ l (fun y => f y * g y) 0 = 0 :=
  iteratedFDeriv_bilin_vanish (ContinuousLinearMap.mul ℝ ℝ) hf hg hfp hgq

lemma iteratedFDeriv_d1_vanish {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → F} (hf : ContDiffAt ℝ ∞ f 0) {m : ℕ}
    (hvan : ∀ l < m + 1, iteratedFDeriv ℝ l f 0 = 0) (i : Fin n) :
    ∀ l < m, iteratedFDeriv ℝ l (d1 i f) 0 = 0 := by
  intro l hl
  have h1 : ‖iteratedFDeriv ℝ l (d1 i f) 0‖ ≤
      ‖evalAxis n F i‖ * ‖iteratedFDeriv ℝ l (fderiv ℝ f) 0‖ :=
    (evalAxis n F i).norm_iteratedFDeriv_comp_left (hf.fderiv_right (m := ∞) (by simp)) (by simp)
  rw [norm_iteratedFDeriv_fderiv, hvan (l + 1) (by omega), norm_zero, mul_zero] at h1
  exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))

lemma iteratedFDeriv_coord_vanish {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℕ} {f : R n → Fin q → F} (hf : ContDiffAt ℝ ∞ f 0)
    {m : ℕ} (hvan : ∀ l < m, iteratedFDeriv ℝ l f 0 = 0) (idx : Fin q) :
    ∀ l < m, iteratedFDeriv ℝ l (fun y => f y idx) 0 = 0 := by
  intro l hl
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => F) idx).norm_iteratedFDeriv_comp_left
    hf (n := l) (by simp)
  rw [hvan l hl, norm_zero, mul_zero] at h1
  exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))

lemma iteratedFDeriv_sum_vanish {ι : Type} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {f : ι → R n → F} (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) 0) {m : ℕ}
    (hvan : ∀ i ∈ s, ∀ l < m, iteratedFDeriv ℝ l (f i) 0 = 0) :
    ∀ l < m, iteratedFDeriv ℝ l (fun y => ∑ i ∈ s, f i y) 0 = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro l _
    have hz : (fun y : R n => ∑ i ∈ (∅ : Finset ι), f i y) = fun _ => (0 : F) := funext fun _ => by simp
    rw [hz]
    cases l with
    | zero => ext; simp
    | succ l => simp
  | @insert a s ha ih =>
    intro l hl
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ContDiffAt ℝ ∞ (fun y => ∑ i ∈ s, f i y) 0 :=
      ContDiffAt.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun y => ∑ i ∈ insert a s, f i y) = f a + fun y => ∑ i ∈ s, f i y :=
      funext fun y => by simp [Finset.sum_insert ha]
    rw [heq, iteratedFDeriv_add_apply (h1.of_le (by simp)) (h2.of_le (by simp)),
      hvan a (Finset.mem_insert_self a s) l hl,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hvan i (Finset.mem_insert_of_mem hi)) l hl, add_zero]

lemma iteratedFDeriv_pi_vanish {ι : Type} [Fintype ι] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → (ι → F)} (hf : ContDiffAt ℝ ∞ f 0) {m : ℕ}
    (hvan : ∀ i : ι, ∀ l < m, iteratedFDeriv ℝ l (fun y => f y i) 0 = 0) :
    ∀ l < m, iteratedFDeriv ℝ l f 0 = 0 := by
  intro l hl
  ext v i
  have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) i).iteratedFDeriv_comp_left
    hf (i := l) (by simp)
  have hev := congrArg (fun M => M v) hcomp
  change (iteratedFDeriv ℝ l f 0 v) i = 0
  refine hev.symm.trans ?_
  rw [show (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) i) ∘ f = (fun y => f y i) from rfl, hvan i l hl]
  rfl

lemma sqRem_vanish_boost {c : Assignment a d} {X V : R n → R (a + d)}
    (hX : ContDiff ℝ ∞ X) (hV : ContDiff ℝ ∞ V) {m : ℕ} (hm : 3 ≤ m)
    (hV_van : ∀ l < m, iteratedFDeriv ℝ l V 0 = 0) :
    ∀ l < m + 1, iteratedFDeriv ℝ l (sqRem c X V) 0 = 0 := by
  have hwV (r : Fin d) : ∀ l < m - 1, iteratedFDeriv ℝ l (wVar c V r) 0 = 0 := by
    unfold wVar
    cases c r with
    | none =>
      intro l _
      cases l with
      | zero => ext; simp
      | succ l => simp
    | some i =>
      intro l hl
      exact iteratedFDeriv_coord_vanish hV.contDiffAt hV_van (Fin.castAdd d i) l (by omega)
  have hzV (r : Fin d) (i : Fin n) : ∀ l < m - 1, iteratedFDeriv ℝ l (zDeriv V r i) 0 = 0 := by
    intro l hl
    have hd1 : ∀ j < m - 1, iteratedFDeriv ℝ j (d1 i V) 0 = 0 :=
      iteratedFDeriv_d1_vanish hV.contDiffAt (fun j hj => hV_van j (by omega)) i
    exact iteratedFDeriv_coord_vanish (reg_d1 (Reg.of_global hV) i).atPt hd1 (Fin.natAdd a r) l hl
  have h2m : m + 1 ≤ (m - 1) + (m - 1) := by omega
  have hprod_van {f g u : R n → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
      (hu : ContDiffAt ℝ ∞ u 0)
      (hfv : ∀ l < m - 1, iteratedFDeriv ℝ l f 0 = 0)
      (hgv : ∀ l < m - 1, iteratedFDeriv ℝ l g 0 = 0) :
      ∀ l < m + 1, iteratedFDeriv ℝ l (fun y => u y * (f y * g y)) 0 = 0 := by
    intro l hl
    have hfg := iteratedFDeriv_mul_vanish hf hg hfv hgv
    exact iteratedFDeriv_mul_vanish (p := 0) (q := (m - 1) + (m - 1)) hu (hf.mul hg)
      (fun _ h => absurd h (Nat.not_lt_zero _)) hfg l (by omega)
  refine iteratedFDeriv_pi_vanish (reg_sqRem (Reg.of_global hX) (Reg.of_global hV)).atPt fun i => ?_
  refine iteratedFDeriv_pi_vanish (by
    exact contDiffAt_pi.mpr fun j => ContDiffAt.sum fun r _ =>
      (reg_sqRemTerm (Reg.of_global hX) (Reg.of_global hV) r i j).atPt) fun j => ?_
  refine iteratedFDeriv_sum_vanish Finset.univ
    (fun r _ => (reg_sqRemTerm (Reg.of_global hX) (Reg.of_global hV) r i j).atPt) fun r _ => ?_
  have rwX := (reg_wVal (c := c) (Reg.of_global (x := (0 : R n)) hX) r).atPt
  have rwV := (reg_wVar (c := c) (Reg.of_global (x := (0 : R n)) hV) r).atPt
  have rzXi := (reg_zDeriv (Reg.of_global (x := (0 : R n)) hX) r i).atPt
  have rzXj := (reg_zDeriv (Reg.of_global (x := (0 : R n)) hX) r j).atPt
  have rzVi := (reg_zDeriv (Reg.of_global (x := (0 : R n)) hV) r i).atPt
  have rzVj := (reg_zDeriv (Reg.of_global (x := (0 : R n)) hV) r j).atPt
  have h1 := hprod_van rwV rwV (rzXi.mul rzXj) (hwV r) (hwV r)
  have h2 := hprod_van rwV rzVj ((contDiffAt_const (c := (2 : ℝ))).mul (rwX.mul rzXi)) (hwV r) (hzV r j)
  have h3 := hprod_van rwV rzVi ((contDiffAt_const (c := (2 : ℝ))).mul (rwX.mul rzXj)) (hwV r) (hzV r i)
  have h4 := hprod_van rzVi rzVj (rwX.mul rwX) (hzV r i) (hzV r j)
  have h5 := hprod_van rwV rwV (rzXi.mul rzVj) (hwV r) (hwV r)
  have h6 := hprod_van rwV rwV (rzVi.mul rzXj) (hwV r) (hwV r)
  have h7 := hprod_van rwV rzVi ((contDiffAt_const (c := (2 : ℝ))).mul (rwX.mul rzVj)) (hwV r) (hzV r i)
  have h8 := hprod_van rwV rwV (rzVi.mul rzVj) (hwV r) (hwV r)
  intro l hl
  have hrew : sqRemTerm c X V r i j =
      (fun y => (zDeriv X r i y * zDeriv X r j y) * (wVar c V r y * wVar c V r y)) +
      (fun y => (2 * (wVal c X r y * zDeriv X r i y)) * (wVar c V r y * zDeriv V r j y)) +
      (fun y => (2 * (wVal c X r y * zDeriv X r j y)) * (wVar c V r y * zDeriv V r i y)) +
      (fun y => (wVal c X r y * wVal c X r y) * (zDeriv V r i y * zDeriv V r j y)) +
      (fun y => (zDeriv X r i y * zDeriv V r j y) * (wVar c V r y * wVar c V r y)) +
      (fun y => (zDeriv V r i y * zDeriv X r j y) * (wVar c V r y * wVar c V r y)) +
      (fun y => (2 * (wVal c X r y * zDeriv V r j y)) * (wVar c V r y * zDeriv V r i y)) +
      (fun y => (zDeriv V r i y * zDeriv V r j y) * (wVar c V r y * wVar c V r y)) := by
    funext y; simp only [sqRemTerm, Pi.add_apply]; ring
  rw [hrew]
  have add_van {u v : R n → ℝ} (hu : ContDiffAt ℝ ∞ u 0) (hv : ContDiffAt ℝ ∞ v 0)
      (h0u : iteratedFDeriv ℝ l u 0 = 0) (h0v : iteratedFDeriv ℝ l v 0 = 0) :
      iteratedFDeriv ℝ l (u + v) 0 = 0 := by
    rw [iteratedFDeriv_add_apply (hu.of_le (by simp)) (hv.of_le (by simp)), h0u, h0v, add_zero]
  have c1 : ContDiffAt ℝ ∞ (fun y => (zDeriv X r i y * zDeriv X r j y) * (wVar c V r y * wVar c V r y)) 0 :=
    (rzXi.mul rzXj).mul (rwV.mul rwV)
  have c2 : ContDiffAt ℝ ∞ (fun y => (2 * (wVal c X r y * zDeriv X r i y)) * (wVar c V r y * zDeriv V r j y)) 0 :=
    ((contDiffAt_const (c := (2 : ℝ))).mul (rwX.mul rzXi)).mul (rwV.mul rzVj)
  have c3 : ContDiffAt ℝ ∞ (fun y => (2 * (wVal c X r y * zDeriv X r j y)) * (wVar c V r y * zDeriv V r i y)) 0 :=
    ((contDiffAt_const (c := (2 : ℝ))).mul (rwX.mul rzXj)).mul (rwV.mul rzVi)
  have c4 : ContDiffAt ℝ ∞ (fun y => (wVal c X r y * wVal c X r y) * (zDeriv V r i y * zDeriv V r j y)) 0 :=
    (rwX.mul rwX).mul (rzVi.mul rzVj)
  have c5 : ContDiffAt ℝ ∞ (fun y => (zDeriv X r i y * zDeriv V r j y) * (wVar c V r y * wVar c V r y)) 0 :=
    (rzXi.mul rzVj).mul (rwV.mul rwV)
  have c6 : ContDiffAt ℝ ∞ (fun y => (zDeriv V r i y * zDeriv X r j y) * (wVar c V r y * wVar c V r y)) 0 :=
    (rzVi.mul rzXj).mul (rwV.mul rwV)
  have c7 : ContDiffAt ℝ ∞ (fun y => (2 * (wVal c X r y * zDeriv V r j y)) * (wVar c V r y * zDeriv V r i y)) 0 :=
    ((contDiffAt_const (c := (2 : ℝ))).mul (rwX.mul rzVj)).mul (rwV.mul rzVi)
  have c8 : ContDiffAt ℝ ∞ (fun y => (zDeriv V r i y * zDeriv V r j y) * (wVar c V r y * wVar c V r y)) 0 :=
    (rzVi.mul rzVj).mul (rwV.mul rwV)
  exact add_van ((((((c1.add c2).add c3).add c4).add c5).add c6).add c7) c8
    (add_van (((((c1.add c2).add c3).add c4).add c5).add c6) c7
      (add_van ((((c1.add c2).add c3).add c4).add c5) c6
        (add_van (((c1.add c2).add c3).add c4) c5
          (add_van ((c1.add c2).add c3) c4
            (add_van (c1.add c2) c3 (add_van c1 c2 (h1 l hl) (h2 l hl)) (h3 l hl))
            (h4 l hl)) (h5 l hl)) (h6 l hl)) (h7 l hl)) (h8 l hl)

lemma newton_step_order_zero {c : Assignment a d} (sel : (Fin n ⊕ SymSlotP n 2) ↪ Fin (a + d))
    {X : R n → R (a + d)} (hX : ContDiff ℝ ∞ X)
    {g₀ : Mat n} (hg₀_symm : IsSymMat g₀)
    (hdom : denom0 c sel (jet 2 X 0) ≠ 0)
    {m : ℕ} (hm : 3 ≤ m)
    (hvan : ∀ l < m, iteratedFDeriv ℝ l (fun y => g₀ - sqPhi c X y) 0 = 0) :
    ∃ X' : R n → R (a + d), ContDiff ℝ ∞ X' ∧
      jet 2 X' 0 = jet 2 X 0 ∧
      ∀ l < m + 1, iteratedFDeriv ℝ l (fun y => g₀ - sqPhi c X' y) 0 = 0 := by
  classical
  let S := orderZeroMachine c sel
  have hdom_open : IsOpen S.domain := S.isOpen
  have hmem : jet 2 X 0 ∈ S.domain := hdom
  have hjcont : Continuous (jet 2 X) :=
    continuous_iff_continuousAt.mpr fun y => (jet_smooth hX.contDiffAt 2).continuousAt
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp (hdom_open.preimage hjcont) 0 hmem
  let χ : R n → ℝ := boxBump (ρ / 4) (ρ / 2) (by positivity) (by linarith)
  have hχ_sm : ContDiff ℝ ∞ χ := contDiff_boxBump (by positivity) (by linarith)
  let h_err : R n → Mat n := fun y => g₀ - sqPhi c X y
  have hh_sm : ContDiff ℝ ∞ h_err :=
    contDiff_const.sub (contDiff_iff_contDiffAt.mpr fun y => ((sqOp c).reg_phi (Reg.of_global hX)).atPt)
  let V : R n → R (a + d) := fun y =>
    if y ∈ Metric.ball (0 : R n) ρ then χ y • S.coeff (jet 2 X y) (jet 2 h_err y) else 0
  have hV_sm : ContDiff ℝ ∞ V := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ Metric.closedBall (0 : R n) (ρ / 2)
    · have hyb : y ∈ Metric.ball (0 : R n) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        rw [Metric.mem_ball, dist_zero_right]; linarith
      have hev : V =ᶠ[𝓝 y] fun z => χ z • S.coeff (jet 2 X z) (jet 2 h_err z) := by
        filter_upwards [Metric.isOpen_ball.eventually_mem hyb] with z hz
        simp only [V, ite_eq_left hz]
      have hcz : ContDiffAt ℝ ∞ (fun z => S.coeff (jet 2 X z) (jet 2 h_err z)) y :=
        ((S.coeff_reg (hρ_sub hyb)).atPt.comp y (jet_smooth hX.contDiffAt 2)).clm_apply
          (jet_smooth hh_sm.contDiffAt 2)
      exact (hχ_sm.contDiffAt.smul hcz).congr_of_eventuallyEq hev
    · have hev : V =ᶠ[𝓝 y] 0 := by
        filter_upwards [(boxBump_off (n := n) (rIn := ρ / 4) (rOut := ρ / 2)
          (by positivity) (by linarith)).near isClosed_closedBall hy] with z hz
        dsimp only [V]
        split <;> simp [χ, hz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hV_near : V =ᶠ[𝓝 0] fun y => S.coeff (jet 2 X y) (jet 2 h_err y) := by
    filter_upwards [Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self (show 0 < ρ / 4 by positivity))]
      with y hy
    have hyb : y ∈ Metric.ball (0 : R n) ρ := by
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢; linarith
    have hχ1 : χ y = 1 := boxBump_one (by positivity) (by linarith) (Metric.ball_subset_closedBall hy)
    simp only [V, ite_eq_left hyb, hχ1, one_smul]
  have hV_van : ∀ l < m, iteratedFDeriv ℝ l V 0 = 0 := by
    have hV_expr : V =ᶠ[𝓝 0] fun y idx =>
        ∑ col ∈ Finset.univ.filter (fun col : Fin n ⊕ SymSlotP n 2 => sel col = idx),
          ∑ t : SymSlotP n 2,
            ((denom0 c sel (jet 2 X y))⁻¹ * (sqSubMat c sel (jet 2 X y)).adjugate col (Sum.inr t)) *
              h_err y (repT t 0) (repT t 1) := by
      filter_upwards [hV_near] with y hy
      funext idx
      rw [hy]
      change (denom0 c sel (jet 2 X y))⁻¹ *
        (∑ col ∈ Finset.univ.filter (fun col => sel col = idx),
          ∑ t : SymSlotP n 2, (sqSubMat c sel (jet 2 X y)).adjugate col (Sum.inr t) *
            jet 2 h_err y ⟨0, by omega⟩ 0 (repT t 0) (repT t 1)) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [jet, iteratedFDeriv_zero_apply]
      ring
    have herr_entry (i j : Fin n) : ∀ l < m, iteratedFDeriv ℝ l (fun y => h_err y i j) 0 = 0 := by
      intro l hl
      have h1 : ∀ j' < m, iteratedFDeriv ℝ j' (fun y => h_err y i) 0 = 0 :=
        iteratedFDeriv_coord_vanish hh_sm.contDiffAt hvan i
      exact iteratedFDeriv_coord_vanish ((contDiff_apply ℝ _ i).comp hh_sm).contDiffAt h1 j l hl
    intro l hl
    rw [(hV_expr.iteratedFDeriv ℝ l).eq_of_nhds]
    refine iteratedFDeriv_pi_vanish ?_ (fun idx l' hl' => ?_) l hl
    · exact contDiffAt_pi.mpr fun idx => ContDiffAt.sum fun col _ => ContDiffAt.sum fun t _ =>
        ((((contDiff_denom0 c sel).contDiffAt.inv hdom).comp 0 (jet_smooth hX.contDiffAt 2)).mul
          ((contDiff_adjugate_entry (fun r k => contDiff_linMat0_entry c r (sel k)) col (Sum.inr t)).contDiffAt.comp 0
            (jet_smooth hX.contDiffAt 2))).mul
          (((contDiff_apply ℝ _ (repT t 1)).comp ((contDiff_apply ℝ _ (repT t 0)).comp hh_sm)).contDiffAt)
    · refine iteratedFDeriv_sum_vanish _ (fun col _ => ContDiffAt.sum fun t _ =>
        ((((contDiff_denom0 c sel).contDiffAt.inv hdom).comp 0 (jet_smooth hX.contDiffAt 2)).mul
          ((contDiff_adjugate_entry (fun r k => contDiff_linMat0_entry c r (sel k)) col (Sum.inr t)).contDiffAt.comp 0
            (jet_smooth hX.contDiffAt 2))).mul
          (((contDiff_apply ℝ _ (repT t 1)).comp ((contDiff_apply ℝ _ (repT t 0)).comp hh_sm)).contDiffAt))
        (fun col _ => iteratedFDeriv_sum_vanish _ (fun t _ =>
          ((((contDiff_denom0 c sel).contDiffAt.inv hdom).comp 0 (jet_smooth hX.contDiffAt 2)).mul
            ((contDiff_adjugate_entry (fun r k => contDiff_linMat0_entry c r (sel k)) col (Sum.inr t)).contDiffAt.comp 0
              (jet_smooth hX.contDiffAt 2))).mul
            (((contDiff_apply ℝ _ (repT t 1)).comp ((contDiff_apply ℝ _ (repT t 0)).comp hh_sm)).contDiffAt))
          (fun t _ => iteratedFDeriv_mul_vanish (p := 0) (q := m)
            ((((contDiff_denom0 c sel).contDiffAt.inv hdom).comp 0 (jet_smooth hX.contDiffAt 2)).mul
              ((contDiff_adjugate_entry (fun r k => contDiff_linMat0_entry c r (sel k)) col (Sum.inr t)).contDiffAt.comp 0
                (jet_smooth hX.contDiffAt 2)))
            (((contDiff_apply ℝ _ (repT t 1)).comp ((contDiff_apply ℝ _ (repT t 0)).comp hh_sm)).contDiffAt)
            (fun _ h => absurd h (Nat.not_lt_zero _)) (herr_entry (repT t 0) (repT t 1)))) l' (by omega)
  refine ⟨X + V, hX.add hV_sm, ?_, ?_⟩
  · rw [jet_add hX.contDiffAt hV_sm.contDiffAt 2]
    funext l
    simp only [Pi.add_apply, jet, hV_van l.val (by omega), add_zero]
  · have hsol : sqVar c X V =ᶠ[𝓝 0] h_err := by
      have hex := S.exact_step (X := X) (h := fun _ => g₀) (x := 0) (Reg.of_global hX) hmem
        (Reg.of_global contDiff_const) (Filter.Eventually.of_forall fun _ => hg₀_symm)
      filter_upwards [hex, eventually_eventually_nhds.mpr hV_near] with y hy hVy
      have hvar_eq : sqVar c X V y = sqVar c X (S.correction X fun _ => g₀) y := by
        funext i j
        unfold sqVar
        refine Finset.sum_congr rfl fun r _ => ?_
        have h0 : V y = S.correction X (fun _ => g₀) y := hVy.self_of_nhds
        have hwv : wVar c V r y = wVar c (S.correction X fun _ => g₀) r y := by
          unfold wVar; cases c r <;> simp [h0]
        have hzi : zDeriv V r i y = zDeriv (S.correction X fun _ => g₀) r i y := by
          unfold zDeriv; rw [d1_congr hVy i]; rfl
        have hzj : zDeriv V r j y = zDeriv (S.correction X fun _ => g₀) r j y := by
          unfold zDeriv; rw [d1_congr hVy j]; rfl
        rw [hwv, hzi, hzj]
      exact hvar_eq.trans hy
    have hrem_eq : (fun y => g₀ - sqPhi c (X + V) y) =ᶠ[𝓝 0] fun y => - sqRem c X V y := by
      filter_upwards [hsol] with y hy
      funext i j
      have hdX := hX.differentiable (by simp) y
      have hdV := hV_sm.differentiable (by simp) y
      have hyij : sqVar c X V y i j = g₀ i j - sqPhi c X y i j := congrFun (congrFun hy i) j
      have hexp : sqPhi c (X + V) y i j = sqPhi c X y i j + sqVar c X V y i j + sqRem c X V y i j := by
        unfold sqPhi sqVar sqRem sqRemTerm
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [wVal_add, zDeriv_add hdX hdV, zDeriv_add hdX hdV]
        simp only [nsmul_eq_mul]; ring
      change g₀ i j - sqPhi c (X + V) y i j = -(sqRem c X V y i j)
      rw [hexp, hyij]; ring
    intro l hl
    rw [(hrem_eq.iteratedFDeriv ℝ l).eq_of_nhds]
    change iteratedFDeriv ℝ l (-sqRem c X V) 0 = 0
    rw [iteratedFDeriv_neg_apply,
      sqRem_vanish_boost hX hV_sm hm hV_van l hl, neg_zero]

lemma newton_boost_order_zero {c : Assignment a d} (sel : (Fin n ⊕ SymSlotP n 2) ↪ Fin (a + d))
    {X : R n → R (a + d)} (hX : ContDiff ℝ ∞ X)
    {g₀ : Mat n} (hg₀_symm : IsSymMat g₀)
    (hdom : denom0 c sel (jet 2 X 0) ≠ 0)
    (hvan3 : ∀ l < 3, iteratedFDeriv ℝ l (fun y => g₀ - sqPhi c X y) 0 = 0)
    (M : ℕ) :
    ∃ X' : R n → R (a + d), ContDiff ℝ ∞ X' ∧
      jet 2 X' 0 = jet 2 X 0 ∧
      ∀ l ≤ M, iteratedFDeriv ℝ l (fun y => g₀ - sqPhi c X' y) 0 = 0 := by
  suffices h : ∀ k : ℕ, ∃ X' : R n → R (a + d), ContDiff ℝ ∞ X' ∧
      jet 2 X' 0 = jet 2 X 0 ∧
      ∀ l < k + 3, iteratedFDeriv ℝ l (fun y => g₀ - sqPhi c X' y) 0 = 0 by
    obtain ⟨X', hX', hj, hv⟩ := h M
    exact ⟨X', hX', hj, fun l hl => hv l (by omega)⟩
  intro k
  induction k with
  | zero => exact ⟨X, hX, rfl, hvan3⟩
  | succ k ih =>
    obtain ⟨Xk, hXk, hj, hv⟩ := ih
    obtain ⟨Xk1, hXk1, hj1, hv1⟩ := newton_step_order_zero sel hXk hg₀_symm (hj ▸ hdom) (by omega) hv
    exact ⟨Xk1, hXk1, hj1.trans hj, hv1⟩

end ScalingAndBoost

end ConformalDecomposition
end
