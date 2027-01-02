module

public import ConformalDecomposition.ThreeDimBase

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open Filter Topology Set Metric Matrix Module LinearMap
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Targets Gromov.Nash
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Engine HigherOrderPDE.MongeAmpere
open Wave3.Pullbacks Wave3.Pullbacks.Frame

namespace ConformalDecomposition

section ThreeDimNonvanishing

private lemma rate_eval {k : ℕ} (d : R 3) (z : Tower 3 (k+1) (R 8)) (j : Fin (k+1))
    (v : Fin j.val → R 3) :
    rate 3 k (R 8) d z j v = z j.succ (Fin.cons (α := fun _ => R 3) d v) := rfl

private lemma lower_rate_zero {k : ℕ} {z : Tower 3 (k+2) (R 8)}
    (hz : truncateTower (Nat.le_succ (k+1)) z = 0) (d : R 3) :
    truncateTower (Nat.le_succ k) (rate 3 (k+1) (R 8) d z) = 0 := by
  funext j
  have h : z ⟨j.val+1, by omega⟩ = 0 := congrFun hz j.succ
  change rate 3 (k+1) (R 8) d z ⟨j.val, by omega⟩ = 0
  apply ContinuousMultilinearMap.ext
  intro v
  rw [rate_eval]
  change z ⟨j.val+1, by omega⟩ _ = _
  rw [h]
  rfl

private lemma det_zero_deriv {x : Tower 3 2 (R 8)} {m : ℕ} {M : Tower 3 2 (R 8) → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ a b, ContDiff ℝ ∞ (fun z => M z a b)) {v : Tower 3 2 (R 8)}
    (hz : ∀ a b, fderiv ℝ (fun z => M z a b) x v = 0) :
    fderiv ℝ (fun z => (M z).det) x v = 0 := by
  have heq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin m, M z (σ j) j := by
    funext z; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  have hsum : HasFDerivAt
      (fun z => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin m, M z (σ j) j)
      (∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) •
        ∑ j : Fin m, (∏ k ∈ Finset.univ.erase j, M x (σ k) k) •
          fderiv ℝ (fun z => M z (σ j) j) x)
      x := by
    refine HasFDerivAt.fun_sum fun σ _ => HasFDerivAt.const_mul ?_ _
    exact HasFDerivAt.finsetProd fun j _ => ((hM (σ j) j).differentiable (by simp) _).hasFDerivAt
  rw [hsum.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, hz,
    mul_zero, Finset.sum_const_zero]

private lemma cofactor_deriv_3D {x u : Tower 3 2 (R 8)} (l i : Fin 3)
    (hL0 : L0_3D x = L0Const3D)
    (hL0_deriv : ∀ (s : Fin 6) (col : Fin 5), fderiv ℝ (fun z => L0_3D z s col) x u =
        if l = 0 ∧ i = 0 ∧ s = 0 ∧ col = 2 then -1440 else 0) (s : Fin 6) :
    fderiv ℝ (e3D s) x u =
      if l = 0 ∧ i = 0 ∧ s = 1 then 5529600 else 0 := by
  unfold e3D
  have hsc : fderiv ℝ (fun z => (-1 : ℝ) ^ s.val * ((L0_3D z).submatrix s.succAbove _root_.id).det)
      x u =
      (-1 : ℝ) ^ s.val * fderiv ℝ (fun z => ((L0_3D z).submatrix s.succAbove _root_.id).det)
        x u := by
    have hd := (contDiff_det_matrix (M := fun z => (L0_3D z).submatrix s.succAbove _root_.id) fun r c => contDiff_L0_3D (s.succAbove r) c).differentiable (by simp) x
    rw [(hd.hasFDerivAt.const_mul _).fderiv]; simp [smul_eq_mul]
  rw [hsc]
  cases s using Fin.cases with
  | zero =>
    have h0 : fderiv ℝ (fun z => ((L0_3D z).submatrix (0 : Fin 6).succAbove _root_.id).det)
        x u = 0 := by
      refine det_zero_deriv (fun r c => contDiff_L0_3D ((0 : Fin 6).succAbove r) c) fun r c => ?_
      rw [hL0_deriv]
      simp
    rw [h0, mul_zero]; simp
  | succ t =>
    have hexp : (fun z => ((L0_3D z).submatrix t.succ.succAbove _root_.id).det) =
        fun z => ∑ c : Fin 5, (-1 : ℝ) ^ c.val * L0_3D z 0 c *
          (((L0_3D z).submatrix t.succ.succAbove _root_.id).submatrix Fin.succ c.succAbove).det := by
      funext z
      rw [Matrix.det_succ_row_zero]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hrow0 : t.succ.succAbove 0 = 0 := by simp [Fin.succAbove]
      simp [hrow0]
    rw [hexp]
    have hsub_zero (c : Fin 5) :
        fderiv ℝ (fun z => (((L0_3D z).submatrix t.succ.succAbove _root_.id).submatrix Fin.succ c.succAbove).det)
          x u = 0 := by
      refine det_zero_deriv (fun r k => contDiff_L0_3D (t.succ.succAbove r.succ) (c.succAbove k)) fun r k => ?_
      rw [hL0_deriv]
      simp
    have hsum : HasFDerivAt
        (fun z => ∑ c : Fin 5, (-1 : ℝ) ^ c.val * L0_3D z 0 c *
          (((L0_3D z).submatrix t.succ.succAbove _root_.id).submatrix Fin.succ c.succAbove).det)
        (∑ c : Fin 5,
          (((-1 : ℝ) ^ c.val * L0_3D x 0 c) •
            fderiv ℝ (fun z => (((L0_3D z).submatrix t.succ.succAbove _root_.id).submatrix Fin.succ c.succAbove).det) x +
          (((L0_3D x).submatrix t.succ.succAbove _root_.id).submatrix Fin.succ c.succAbove).det •
            ((-1 : ℝ) ^ c.val • fderiv ℝ (fun z => L0_3D z 0 c) x)))
        x := by
      refine HasFDerivAt.fun_sum fun c _ => ?_
      have h1 := ((contDiff_L0_3D 0 c).differentiable (by simp) x).hasFDerivAt.const_mul ((-1 : ℝ) ^ c.val)
      have h2 := (contDiff_det_matrix
        (M := fun z => ((L0_3D z).submatrix t.succ.succAbove _root_.id).submatrix Fin.succ c.succAbove)
        fun r k => contDiff_L0_3D (t.succ.succAbove r.succ) (c.succAbove k)).differentiable
        (by simp) x |>.hasFDerivAt
      exact h1.mul h2
    rw [hsum.fderiv]
    simp only [sum_apply, add_apply,
      smul_apply, smul_eq_mul, hsub_zero, mul_zero, zero_add, hL0_deriv, hL0]
    rw [Finset.sum_eq_single (2 : Fin 5)]
    · by_cases h : l = 0 ∧ i = 0
      · obtain ⟨rfl,rfl⟩ := h
        fin_cases t <;>
          (simp only [Matrix.det_succ_row_zero (n := 3), Matrix.det_fin_three, Fin.sum_univ_four,
            Matrix.submatrix_apply, _root_.id_eq]
           norm_num [L0Const3D, Fin.succAbove])
      · simp [← and_assoc, h]
    · intro c _ hc
      simp [hc]
    · simp

set_option maxHeartbeats 12000000 in
lemma pert_nc_jump {X₀ X₁ : R 3 → R 8} (hX₀ : ContDiff ℝ ∞ X₀) (hX₁ : ContDiff ℝ ∞ X₁)
    (hw0 : ∀ ν : Fin 2, X₀ 0 (wtIdx3 ν) = 1)
    (hw1 : ∀ ν : Fin 2, ∀ i : Fin 3, d1 i X₀ 0 (wtIdx3 ν) = 0)
    (hz1 : ∀ r : Fin 6, ∀ i : Fin 3, d1 i X₀ 0 (Fin.natAdd 2 r) = U3D r i)
    (hz2 : ∀ r : Fin 6, ∀ i j : Fin 3, d2 i j X₀ 0 (Fin.natAdd 2 r) = B3D (slotOf i j) r)
    (hjet3 : jet 3 X₁ 0 = jet 3 X₀ 0)
    (h4 : ∀ idx : Fin 4 → Fin 3, ∀ c : Fin 8,
      iteratedFDeriv ℝ 4 (X₁ - X₀) 0 (fun j => basisVector (idx j)) c =
        if (∀ j : Fin 4, idx j = 0) then
          ![120, -120, 144, 0, 0, -72, 0, 0] c
        else 0) :
    N_c3D (jet 4 X₁ 0) - N_c3D (jet 4 X₀ 0) = 1089261790808475313373184000000000000 := by
  obtain ⟨hdetg1, hL0, he0, hE, hdetE, hQom⟩ := base2jet_vals hX₀ hw0 hw1 hz1 hz2
  have hjet2 : jet 2 X₁ 0 = jet 2 X₀ 0 := by
    have := congrArg (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 3)) hjet3
    simpa [truncate_jet] using this
  let Δ4 : Tower 3 4 (R 8) := jet 4 (X₁ - X₀) 0
  have hΔ4_3 : truncateTower (by omega : 3 ≤ 4) Δ4 = 0 := by
    rw [truncate_jet]
    funext m
    have h1 := congrFun hjet3 m
    change iteratedFDeriv ℝ m.val (X₁ - X₀) 0 = 0
    rw [iteratedFDeriv_sub_apply (hX₁.contDiffAt.of_le (by simp)) (hX₀.contDiffAt.of_le (by simp))]
    exact sub_eq_zero.mpr h1
  let v3 (l : Fin 3) : Tower 3 3 (R 8) := rate 3 3 (R 8) (basisVector l) Δ4
  have hv3_2 (l : Fin 3) : truncateTower (by omega : 2 ≤ 3) (v3 l) = 0 :=
    lower_rate_zero hΔ4_3 (basisVector l)
  let u2 (l i : Fin 3) : Tower 3 2 (R 8) := rate 3 2 (R 8) (basisVector i) (v3 l)
  have hu2_1 (l i : Fin 3) : truncateTower (by omega : 1 ≤ 2) (u2 l i) = 0 :=
    lower_rate_zero (hv3_2 l) (basisVector i)
  let w1 (l i m : Fin 3) : Tower 3 1 (R 8) := rate 3 1 (R 8) (basisVector m) (u2 l i)
  have hw1_0 (l i m : Fin 3) (idx : Fin 8) : jet0_1 (w1 l i m) idx = 0 := by
    have hzero : (u2 l i) ⟨1, by omega⟩ = 0 := congrFun (hu2_1 l i) ⟨1, by omega⟩
    unfold jet0_1 w1
    rw [rate_eval]
    change (u2 l i) ⟨1, by omega⟩ _ idx = 0
    rw [hzero]
    rfl
  have hw1_1 (l i m p : Fin 3) (idx : Fin 8) :
      jet1_1 (w1 l i m) p idx =
        if l = 0 ∧ i = 0 ∧ m = 0 ∧ p = 0 then
          ![120, -120, 144, 0, 0, -72, 0, 0] idx
        else 0 := by
    have hval : jet1_1 (w1 l i m) p idx =
        iteratedFDeriv ℝ 4 (X₁ - X₀) 0 ![basisVector l, basisVector i, basisVector m, basisVector p] idx := by
      unfold jet1_1 w1 u2 v3
      rw [rate_eval, rate_eval, rate_eval]
      rfl
    rw [hval]
    have hcond : (∀ j : Fin 4, (![l, i, m, p] : Fin 4 → Fin 3) j = 0) ↔ l = 0 ∧ i = 0 ∧ m = 0 ∧ p = 0 := by
      simp [Fin.forall_fin_succ]
    have hfn : (fun j : Fin 4 => basisVector ((![l, i, m, p] : Fin 4 → Fin 3) j)) =
        ![basisVector l, basisVector i, basisVector m, basisVector p] := by
      funext j; fin_cases j <;> rfl
    rw [← hfn]
    have H := h4 ![l, i, m, p] idx
    simpa only [hcond] using H
  have htd_diff {F : Tower 3 3 (R 8) → ℝ} (hF : ContDiff ℝ ∞ F) (l : Fin 3) :
      totalDeriv l F (jet 4 X₁ 0) - totalDeriv l F (jet 4 X₀ 0) =
        fderiv ℝ F (jet 3 X₀ 0) (v3 l) := by
    unfold totalDeriv
    simp only [truncate_jet, hjet3]
    rw [← map_sub, rate_jet_diff hX₀ hX₁ l]
  have hdQ (l : Fin 3) : totalDeriv l Q_om3D (jet 4 X₁ 0) = totalDeriv l Q_om3D (jet 4 X₀ 0) := by
    apply sub_eq_zero.mp
    rw [htd_diff contDiff_Q_om3D l]
    have hcomp : Q_om3D = (fun z2 => detG1_at2 z2 * detE3D z2) ∘
        truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 3) := rfl
    rw [hcomp]
    exact fderiv_const_along ((contDiff_detG1_at2.mul contDiff_detE3D).differentiable (by simp) _) (hv3_2 l)
  have hdg_deriv (ν : Fin 2) (l i m p q : Fin 3) :
      fderiv ℝ (dg3D ν m p q) (jet 2 X₀ 0) (u2 l i) =
        if l = 0 ∧ i = 0 ∧ m = 0 ∧ p = 0 ∧ q = 0 then
          match ν with | ⟨0, _⟩ => 288 | ⟨1, _⟩ => -288
        else 0 := by
    unfold dg3D
    rw [fderiv_totalDeriv_high m (contDiff_g3D_entry ν p q) (hu2_1 l i), truncate_jet]
    change fderiv ℝ (fun z => g3D ν z p q) (jet 1 X₀ 0) (w1 l i m) = _
    have hsq := ((contDiff_jet0_1 (wtIdx3 ν)).differentiable (by simp) (jet 1 X₀ 0)).hasFDerivAt.pow 2
    have hsum : HasFDerivAt
        (fun z : Tower 3 1 (R 8) => ∑ k : Fin 3, jet1_1 z p (potIdx3 ν k) * jet1_1 z q (potIdx3 ν k))
        (∑ k : Fin 3,
          (jet1_1 (jet 1 X₀ 0) p (potIdx3 ν k) • fderiv ℝ (fun z => jet1_1 z q (potIdx3 ν k)) (jet 1 X₀ 0) +
           jet1_1 (jet 1 X₀ 0) q (potIdx3 ν k) • fderiv ℝ (fun z => jet1_1 z p (potIdx3 ν k)) (jet 1 X₀ 0)))
        (jet 1 X₀ 0) := by
      refine HasFDerivAt.fun_sum fun k _ => ?_
      have hp' := ((contDiff_jet1_1 p (potIdx3 ν k)).differentiable (by simp) (jet 1 X₀ 0)).hasFDerivAt
      have hq' := ((contDiff_jet1_1 q (potIdx3 ν k)).differentiable (by simp) (jet 1 X₀ 0)).hasFDerivAt
      exact hp'.mul hq'
    unfold g3D
    simp only [Matrix.of_apply]
    erw [(hsq.mul hsum).fderiv]
    have hl0 : fderiv ℝ (fun z : Tower 3 1 (R 8) => jet0_1 z (wtIdx3 ν)) (jet 1 X₀ 0) (w1 l i m) = 0 := by
      let L0 : Tower 3 1 (R 8) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (wtIdx3 ν)).comp
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => R 3) (R 8) 0).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin 2 => ContinuousMultilinearMap ℝ (fun _ : Fin j.val => R 3) (R 8)) ⟨0, by omega⟩))
      have hfeq : (fun z : Tower 3 1 (R 8) => jet0_1 z (wtIdx3 ν)) = L0 := rfl
      rw [hfeq, L0.fderiv]
      exact hw1_0 l i m (wtIdx3 ν)
    have hl1 (a : Fin 3) (idx : Fin 8) :
        fderiv ℝ (fun z : Tower 3 1 (R 8) => jet1_1 z a idx) (jet 1 X₀ 0) (w1 l i m) =
          jet1_1 (w1 l i m) a idx := by
      let L1 : Tower 3 1 (R 8) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj idx).comp
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => R 3) (R 8) ![basisVector a]).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin 2 => ContinuousMultilinearMap ℝ (fun _ : Fin j.val => R 3) (R 8)) ⟨1, by omega⟩))
      have hfeq : (fun z : Tower 3 1 (R 8) => jet1_1 z a idx) = L1 := rfl
      rw [hfeq, L1.fderiv]; rfl
    simp only [add_apply, smul_apply,
      sum_apply, smul_eq_mul, jet0_1_apply, jet1_1_apply, hl0, hl1, mul_zero, add_zero, hw0 ν, one_pow,
      one_mul, potIdx3, hz1]
    by_cases h : l = 0 ∧ i = 0 ∧ m = 0
    · obtain ⟨rfl,rfl,rfl⟩ := h
      fin_cases ν <;> fin_cases p <;> fin_cases q <;> norm_num [Fin.sum_univ_three, U3D, hw1_1]
    · have h' (p : Fin 3) : ¬ (l = 0 ∧ i = 0 ∧ m = 0 ∧ p = 0) := fun hp => h ⟨hp.1,hp.2.1,hp.2.2.1⟩
      simp only [hw1_1, ite_eq_right (h' p), ite_eq_right (h' q), mul_zero, add_zero, Finset.sum_const_zero]
      rw [ite_eq_right (fun H => h ⟨H.1,H.2.1,H.2.2.1⟩)]
  have hgam_deriv (ν : Fin 2) (l i p q m : Fin 3) :
      fderiv ℝ (gam2_3D ν p q m) (jet 2 X₀ 0) (u2 l i) =
        if l = 0 ∧ i = 0 ∧ p = 0 ∧ q = 0 ∧ m = 0 then
          match ν with | ⟨0, _⟩ => 288 | ⟨1, _⟩ => -288
        else 0 := by
    unfold gam2_3D
    have h1 := ((contDiff_dg3D ν p q m).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt
    have h2 := ((contDiff_dg3D ν q p m).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt
    have h3 := ((contDiff_dg3D ν m p q).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt
    erw [((h1.add h2).sub h3).fderiv]
    simp only [sub_apply, add_apply, hdg_deriv]
    split_ifs <;> first | (exfalso; tauto) | ring
  have hL0_deriv (l i : Fin 3) (s : Fin 6) (col : Fin 5) :
      fderiv ℝ (fun z => L0_3D z s col) (jet 2 X₀ 0) (u2 l i) =
        if l = 0 ∧ i = 0 ∧ s = 0 ∧ col = 2 then -1440 else 0 := by
    have hg_zero (ν : Fin 2) (a b : Fin 3) :
        fderiv ℝ (fun z => g3D_at2 ν z a b) (jet 2 X₀ 0) (u2 l i) = 0 :=
      fderiv_const_along ((contDiff_g3D_entry ν a b).differentiable (by simp) _) (hu2_1 l i)
    have hdet_zero : fderiv ℝ detG1_at2 (jet 2 X₀ 0) (u2 l i) = 0 :=
      fderiv_const_along ((contDiff_det_matrix (contDiff_g3D_entry 1)).differentiable (by simp) _) (hu2_1 l i)
    have hadj_zero (a b : Fin 3) : fderiv ℝ (fun z => adjG1_at2 z a b) (jet 2 X₀ 0) (u2 l i) = 0 :=
      fderiv_const_along ((contDiff_adjugate_entry (contDiff_g3D_entry 1) a b).differentiable (by simp) _) (hu2_1 l i)
    have hcol_m (m : Fin 3) :
        fderiv ℝ (fun z =>
          (∑ a : Fin 3, ∑ b : Fin 3, gam2_3D 1 (pair6 s).1 (pair6 s).2 a z * adjG1_at2 z a b *
            g3D_at2 0 z b m) - detG1_at2 z * gam2_3D 0 (pair6 s).1 (pair6 s).2 m z)
          (jet 2 X₀ 0) (u2 l i) =
        (∑ a : Fin 3, ∑ b : Fin 3,
          fderiv ℝ (gam2_3D 1 (pair6 s).1 (pair6 s).2 a) (jet 2 X₀ 0) (u2 l i) *
            adjG1_at2 (jet 2 X₀ 0) a b * g3D_at2 0 (jet 2 X₀ 0) b m) -
          detG1_at2 (jet 2 X₀ 0) * fderiv ℝ (gam2_3D 0 (pair6 s).1 (pair6 s).2 m) (jet 2 X₀ 0) (u2 l i) := by
      have ht1 : HasFDerivAt (fun z => ∑ a : Fin 3, ∑ b : Fin 3,
            gam2_3D 1 (pair6 s).1 (pair6 s).2 a z * adjG1_at2 z a b * g3D_at2 0 z b m)
          (∑ a : Fin 3, ∑ b : Fin 3,
            ((gam2_3D 1 (pair6 s).1 (pair6 s).2 a (jet 2 X₀ 0) * adjG1_at2 (jet 2 X₀ 0) a b) •
                fderiv ℝ (fun z => g3D_at2 0 z b m) (jet 2 X₀ 0) +
              g3D_at2 0 (jet 2 X₀ 0) b m •
                (gam2_3D 1 (pair6 s).1 (pair6 s).2 a (jet 2 X₀ 0) •
                    fderiv ℝ (fun z => adjG1_at2 z a b) (jet 2 X₀ 0) +
                  adjG1_at2 (jet 2 X₀ 0) a b •
                    fderiv ℝ (gam2_3D 1 (pair6 s).1 (pair6 s).2 a) (jet 2 X₀ 0))))
          (jet 2 X₀ 0) := by
        refine HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => ?_
        have ha := ((contDiff_gam2_3D 1 (pair6 s).1 (pair6 s).2 a).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt
        have hb := ((contDiff_adjG1_at2 a b).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt
        have hc := ((contDiff_g3D_at2 0 b m).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt
        exact (ha.mul hb).mul hc
      have ht2 : HasFDerivAt (fun z => detG1_at2 z * gam2_3D 0 (pair6 s).1 (pair6 s).2 m z)
          (detG1_at2 (jet 2 X₀ 0) • fderiv ℝ (gam2_3D 0 (pair6 s).1 (pair6 s).2 m) (jet 2 X₀ 0) +
            gam2_3D 0 (pair6 s).1 (pair6 s).2 m (jet 2 X₀ 0) • fderiv ℝ detG1_at2 (jet 2 X₀ 0))
          (jet 2 X₀ 0) :=
        (contDiff_detG1_at2.differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt.mul
          ((contDiff_gam2_3D 0 (pair6 s).1 (pair6 s).2 m).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt
      erw [(ht1.sub ht2).fderiv]
      simp only [sub_apply, sum_apply,
        add_apply, smul_apply, smul_eq_mul,
        hg_zero, hadj_zero, hdet_zero, mul_zero, zero_add, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hg0_0 : g3D_at2 0 (jet 2 X₀ 0) = ![![1, 0, 0], ![0, 4, 0], ![0, 0, 1]] := by
      unfold g3D_at2; rw [truncate_jet]
      ext a b; fin_cases a <;> fin_cases b <;>
        (simp only [g3D, Matrix.of_apply, jet0_1_apply, jet1_1_apply, hw0, potIdx3, hz1, Fin.sum_univ_three]
         norm_num [U3D])
    have hadj1_0 : adjG1_at2 (jet 2 X₀ 0) = ![![1, 0, 0], ![0, 4, 0], ![0, 0, 4]] := by
      have hg1 : g3D 1 (jet 1 X₀ 0) = ![![4, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by
        ext a b; fin_cases a <;> fin_cases b <;>
          (simp only [g3D, Matrix.of_apply, jet0_1_apply, jet1_1_apply, hw0, potIdx3, hz1, Fin.sum_univ_three]
           norm_num [U3D])
      unfold adjG1_at2 g3D_at2; rw [truncate_jet, hg1]
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.adjugate_fin_three]
    fin_cases col
    · exact (hg_zero 0 (pair6 s).1 (pair6 s).2).trans (by simp)
    · exact (hg_zero 1 (pair6 s).1 (pair6 s).2).trans (by simp)
    · change fderiv ℝ (fun z => (∑ a : Fin 3, ∑ b : Fin 3,
          gam2_3D 1 (pair6 s).1 (pair6 s).2 a z * adjG1_at2 z a b * g3D_at2 0 z b 0) -
        detG1_at2 z * gam2_3D 0 (pair6 s).1 (pair6 s).2 0 z) (jet 2 X₀ 0) (u2 l i) = _
      rw [hcol_m 0, hdetg1, hg0_0, hadj1_0]
      simp_rw [hgam_deriv]
      fin_cases s <;> norm_num [pair6, Fin.sum_univ_three]
      split_ifs <;> norm_num
    · change fderiv ℝ (fun z => (∑ a : Fin 3, ∑ b : Fin 3,
          gam2_3D 1 (pair6 s).1 (pair6 s).2 a z * adjG1_at2 z a b * g3D_at2 0 z b 1) -
        detG1_at2 z * gam2_3D 0 (pair6 s).1 (pair6 s).2 1 z) (jet 2 X₀ 0) (u2 l i) = _
      rw [hcol_m 1, hdetg1, hg0_0, hadj1_0]
      simp_rw [hgam_deriv]
      fin_cases s <;> norm_num [pair6, Fin.sum_univ_three]
    · change fderiv ℝ (fun z => (∑ a : Fin 3, ∑ b : Fin 3,
          gam2_3D 1 (pair6 s).1 (pair6 s).2 a z * adjG1_at2 z a b * g3D_at2 0 z b 2) -
        detG1_at2 z * gam2_3D 0 (pair6 s).1 (pair6 s).2 2 z) (jet 2 X₀ 0) (u2 l i) = _
      rw [hcol_m 2, hdetg1, hg0_0, hadj1_0]
      simp_rw [hgam_deriv]
      fin_cases s <;> norm_num [pair6, Fin.sum_univ_three]
  have he3D_deriv (l i : Fin 3) := cofactor_deriv_3D l i hL0 (hL0_deriv l i)
  have hdE_deriv (l i a b : Fin 3) :
      fderiv ℝ (dE3D i a b) (jet 3 X₀ 0) (v3 l) =
        if l = 0 ∧ i = 0 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) then 5529600 else 0 := by
    unfold dE3D
    rw [fderiv_totalDeriv_high i (contDiff_E3D_entry a b) (hv3_2 l), truncate_jet]
    change fderiv ℝ (fun z => E3D z a b) (jet 2 X₀ 0) (u2 l i) = _
    fin_cases a <;> fin_cases b <;> simp only [E3D, Matrix.of_apply]
    · have := ((contDiff_e3D 0).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt.const_mul 2
      rw [this.fderiv]; simp [smul_eq_mul, he3D_deriv]
    · rw [he3D_deriv]; simp
    · rw [he3D_deriv]; simp
    · rw [he3D_deriv]; simp
    · have := ((contDiff_e3D 3).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt.const_mul 2
      rw [this.fderiv]; simp [smul_eq_mul, he3D_deriv]
    · rw [he3D_deriv]; simp
    · rw [he3D_deriv]; simp
    · rw [he3D_deriv]; simp
    · have := ((contDiff_e3D 5).differentiable (by simp) (jet 2 X₀ 0)).hasFDerivAt.const_mul 2
      rw [this.fderiv]; simp [smul_eq_mul, he3D_deriv]
  have hdNom (l k : Fin 3) :
      totalDeriv l (N_om3D k) (jet 4 X₁ 0) - totalDeriv l (N_om3D k) (jet 4 X₀ 0) =
        - ∑ j : Fin 3, adjE3D (jet 2 X₀ 0) j k * detG1_at2 (jet 2 X₀ 0) *
          ∑ i : Fin 3, fderiv ℝ (dE3D i i j) (jet 3 X₀ 0) (v3 l) := by
    rw [htd_diff (contDiff_N_om3D k) l]
    let T2 := truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 3)
    have hconst {g : Tower 3 2 (R 8) → ℝ} (hg : ContDiff ℝ ∞ g) :
        fderiv ℝ (fun z => g (T2 z)) (jet 3 X₀ 0) (v3 l) = 0 :=
      fderiv_const_along (hg.differentiable (by simp) _) (hv3_2 l)
    unfold N_om3D
    have hneg : HasFDerivAt
        (fun z : Tower 3 3 (R 8) => - ∑ j : Fin 3, adjE3D (T2 z) j k *
          (detG1_at2 (T2 z) * (∑ i : Fin 3, dE3D i i j z) +
           (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ∑ m : Fin 3,
             E3D (T2 z) i a * gam2_3D 1 i a m (T2 z) * adjG1_at2 (T2 z) m j))
        (- ∑ j : Fin 3,
          (adjE3D (jet 2 X₀ 0) j k •
            (detG1_at2 (jet 2 X₀ 0) • (∑ i : Fin 3, fderiv ℝ (dE3D i i j) (jet 3 X₀ 0)) +
             (∑ i : Fin 3, dE3D i i j (jet 3 X₀ 0)) • fderiv ℝ (fun z => detG1_at2 (T2 z)) (jet 3 X₀ 0) +
             fderiv ℝ (fun z => (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ∑ m : Fin 3,
               E3D (T2 z) i a * gam2_3D 1 i a m (T2 z) * adjG1_at2 (T2 z) m j) (jet 3 X₀ 0)) +
          (detG1_at2 (jet 2 X₀ 0) * (∑ i : Fin 3, dE3D i i j (jet 3 X₀ 0)) +
           (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ∑ m : Fin 3,
             E3D (jet 2 X₀ 0) i a * gam2_3D 1 i a m (jet 2 X₀ 0) * adjG1_at2 (jet 2 X₀ 0) m j) •
            fderiv ℝ (fun z => adjE3D (T2 z) j k) (jet 3 X₀ 0)))
        (jet 3 X₀ 0) := by
      refine HasFDerivAt.neg (HasFDerivAt.fun_sum fun j _ => ?_)
      have h1 := ((contDiff_adjE3D j k).comp T2.contDiff).differentiable (by simp) (jet 3 X₀ 0) |>.hasFDerivAt
      have h2a := (contDiff_detG1_at2.comp T2.contDiff).differentiable (by simp) (jet 3 X₀ 0) |>.hasFDerivAt
      have h2b : HasFDerivAt (fun z => ∑ i : Fin 3, dE3D i i j z)
          (∑ i : Fin 3, fderiv ℝ (dE3D i i j) (jet 3 X₀ 0)) (jet 3 X₀ 0) :=
        HasFDerivAt.fun_sum fun i _ => ((contDiff_dE3D i i j).differentiable (by simp) (jet 3 X₀ 0)).hasFDerivAt
      have h2c_sm : ContDiff ℝ ∞ (fun z2 : Tower 3 2 (R 8) =>
          (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ∑ m : Fin 3,
            E3D z2 i a * gam2_3D 1 i a m z2 * adjG1_at2 z2 m j) :=
        contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun a _ => ContDiff.sum fun m _ =>
          ((contDiff_E3D_entry i a).mul (contDiff_gam2_3D 1 i a m)).mul (contDiff_adjG1_at2 m j))
      have h2c := (h2c_sm.comp T2.contDiff).differentiable (by simp) (jet 3 X₀ 0) |>.hasFDerivAt
      exact h1.mul ((h2a.mul h2b).add h2c)
    rw [hneg.fderiv]
    have h2c_zero (j : Fin 3) :
        fderiv ℝ (fun z => (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ∑ m : Fin 3,
          E3D (T2 z) i a * gam2_3D 1 i a m (T2 z) * adjG1_at2 (T2 z) m j) (jet 3 X₀ 0) (v3 l) = 0 :=
      hconst (contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun a _ => ContDiff.sum fun m _ =>
        ((contDiff_E3D_entry i a).mul (contDiff_gam2_3D 1 i a m)).mul (contDiff_adjG1_at2 m j)))
    simp only [neg_apply, sum_apply,
      add_apply, smul_apply, smul_eq_mul,
      hconst contDiff_detG1_at2, hconst (contDiff_adjE3D _ k), h2c_zero, mul_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hNc_diff : N_c3D (jet 4 X₁ 0) - N_c3D (jet 4 X₀ 0) =
      ((totalDeriv 0 (N_om3D 1) (jet 4 X₁ 0) - totalDeriv 0 (N_om3D 1) (jet 4 X₀ 0)) -
       (totalDeriv 1 (N_om3D 0) (jet 4 X₁ 0) - totalDeriv 1 (N_om3D 0) (jet 4 X₀ 0))) *
      Q_om3D (jet 3 X₀ 0) := by
    unfold N_c3D
    simp only [truncate_jet, hjet3, hdQ 0, hdQ 1]
    ring
  rw [hNc_diff, hdNom 0 1, hdNom 1 0, hQom, hdetg1]
  have hadjE_0 : adjE3D (jet 2 X₀ 0) = EConst3D.adjugate := by unfold adjE3D; rw [hE]
  rw [hadjE_0]
  simp_rw [hdE_deriv]
  simp only [Fin.sum_univ_three, Matrix.adjugate_fin_three, EConst3D]
  norm_num

end ThreeDimNonvanishing

section ThreeDimMain

lemma three_dim_of_flat_jet (hex_good : ∃ X' : R 3 → R 8, ContDiff ℝ ∞ X' ∧
      (∀ r : Fin 6, X' 0 (Fin.natAdd 2 r) = 0) ∧
      (∀ ν : Fin 2, X' 0 (wtIdx3 ν) = 1) ∧
      (∀ r : Fin 6, ∀ i : Fin 3, zDeriv X' r i 0 = U3D r i) ∧
      D_3D (jet 6 X' 0) ≠ 0 ∧
      ∀ l ≤ rescaledOrder 6 4 32, iteratedFDeriv ℝ l (fun y => (fun i j => normalMatrix U3D i j) - sqPhi c32 X' y) 0 = 0) :
    ThreeDimTwoConformallyFlat := by
  intro g x₀ hg hg_symm hg_pd
  obtain ⟨X', hX'_sm, hX'_z0, hX'_w0, hX'_z1, hD_ne, hvanM⟩ := hex_good
  have hdet_nbhd (ν : Fin 2) : ∃ δν : ℝ, 0 < δν ∧
      ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ k i, |M k i - blockMat U3D ν k i| ≤ δν) → M.det ≠ 0 := by
    have hopen : IsOpen {M : Matrix (Fin 3) (Fin 3) ℝ | M.det ≠ 0} :=
      isOpen_ne_fun continuous_id.matrix_det continuous_const
    obtain ⟨δν, hδν, hball⟩ := Metric.isOpen_iff.mp hopen (blockMat U3D ν) (blockMat_U3D_det ν)
    refine ⟨δν / 2, half_pos hδν, fun M hM => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hle : ‖M - blockMat U3D ν‖ ≤ δν / 2 := by
      refine (pi_norm_le_iff_of_nonneg (half_pos hδν).le).mpr fun k =>
        (pi_norm_le_iff_of_nonneg (half_pos hδν).le).mpr fun i => ?_
      simpa [Real.norm_eq_abs] using hM k i
    linarith
  choose δν hδν_pos hδν using hdet_nbhd
  let δ_det : ℝ := min (δν 0) (δν 1)
  have hδ_det_pos : 0 < δ_det := lt_min (hδν_pos 0) (hδν_pos 1)
  have hδ_det_le (ν : Fin 2) : δ_det ≤ δν ν := by
    fin_cases ν; exact min_le_left _ _; exact min_le_right _ _
  have hnbhd_z : ∀ᶠ y in 𝓝 (0 : R 3), ∀ (k : Fin 6) (i : Fin 3), |zDeriv X' k i y - U3D k i| ≤ δ_det / 2 := by
    refine Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr fun i => ?_
    have hc_z : ContinuousAt (fun y => |zDeriv X' k i y - U3D k i|) 0 :=
      ((reg_zDeriv (Reg.of_global hX'_sm) k i).atPt.continuousAt.sub continuousAt_const).abs
    have h0 : |zDeriv X' k i 0 - U3D k i| = 0 := by rw [hX'_z1, sub_self, abs_zero]
    exact hc_z.eventually (ge_mem_nhds (show |zDeriv X' k i 0 - U3D k i| < δ_det / 2 by rw [h0]; positivity))
  obtain ⟨ρ_z, hρ_z_pos, hρ_z⟩ := Metric.eventually_nhds_iff.mp hnbhd_z
  let c₀ : ℝ := |D_3D (jet 6 X' 0)| / 2
  have hc₀_pos : 0 < c₀ := half_pos (abs_pos.mpr hD_ne)
  have hcont_d : ContinuousAt (fun y : R 3 => |D_3D (jet 6 X' y)|) 0 :=
    (continuous_abs.comp contDiff_D_3D.continuous).continuousAt.comp
      (jet_smooth hX'_sm.contDiffAt 6).continuousAt
  obtain ⟨ρ_d, hρ_d_pos, hρ_d⟩ := Metric.eventually_nhds_iff.mp
    (hcont_d.eventually (le_mem_nhds (half_lt_self (abs_pos.mpr hD_ne))))
  have hnbhd_w : ∀ᶠ y in 𝓝 (0 : R 3), ∀ i : Fin 2, (1 / 2 : ℝ) ≤ X' y (Fin.castAdd 6 i) :=
    Filter.eventually_all.mpr fun i =>
      (((continuous_apply (Fin.castAdd 6 i)).comp hX'_sm.continuous).continuousAt).eventually
        (le_mem_nhds (show (1 / 2 : ℝ) < X' 0 (wtIdx3 i) by rw [hX'_w0 i]; norm_num))
  obtain ⟨ρ_w, hρ_w_pos, hρ_w⟩ := Metric.eventually_nhds_iff.mp hnbhd_w
  let r₀ : ℝ := min 1 (min (ρ_z / 4) (min (ρ_d / 4) (ρ_w / 4)))
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
  have hlower : ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ x ∈ Metric.closedBall (0 : R 3) 2,
      c₀ * r ^ 32 ≤ |D_3D (jet 6 (rescaleMap 2 6 r X') x)| := by
    intro r hr0 hr1 x hx
    rw [D_3D_rescaleMap hr0.ne' hX'_sm x, abs_mul, abs_pow, abs_of_pos hr0]
    have hrx_dist : dist (r • x) 0 < ρ_d := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hrd : r ≤ ρ_d / 4 := hr1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      nlinarith
    have hlo : c₀ ≤ |D_3D (jet 6 X' (r • x))| := hρ_d hrx_dist
    calc
      c₀ * r ^ 32 = r ^ 32 * c₀ := by ring
      _ ≤ r ^ 32 * |D_3D (jet 6 X' (r • x))| := mul_le_mul_of_nonneg_left hlo (pow_nonneg hr0.le _)
  have hg₀_pd : (normalMatrix U3D).PosDef := positive_normal project_U3D_surj
  have hg₀_symm : IsSymMat (fun i j => normalMatrix U3D i j) := fun i j =>
    congrFun (congrFun hg₀_pd.isHermitian.isSymm.eq j) i
  let ε_use : ℝ := min (1 / 4 : ℝ) (δ_det / 4)
  have hε_use : 0 < ε_use := lt_min (by norm_num) (by positivity)
  obtain ⟨r, u_flat, hr_pos, hr_le_r0, hu_flat_sm, hu_flat_small, hflat, hdom⟩ :=
    exact_flat_of_high_order_jet machine3D contDiff_D_3D contDiff_N_3D
      4 rfl (fun _ _ => rfl) 32 hX'_sm hX'_z0 hg₀_symm hvanM hc₀_pos hr₀_pos hr₀_le1 hlower hε_use
  let X_flat := rescaleMap 2 6 r X' + u_flat
  have hXf_sm : ContDiff ℝ ∞ X_flat := (contDiff_rescaleMap hX'_sm).add hu_flat_sm
  have hw_pos : ∀ x ∈ Metric.closedBall (0 : R 3) 1, ∀ i : Fin 2, 0 < X_flat x (Fin.castAdd 6 i) := by
    intro x hx i
    have hrx_dist : dist (r • x) 0 < ρ_w := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hrw : r ≤ ρ_w / 4 := hr_le_r0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      nlinarith
    have hw1 : (1 / 2 : ℝ) ≤ X' (r • x) (Fin.castAdd 6 i) := hρ_w hrx_dist i
    have hu1 : ‖u_flat x (Fin.castAdd 6 i)‖ ≤ 1 / 4 := by
      have h0 := hu_flat_small x 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero] at h0
      exact ((norm_le_pi_norm (u_flat x) (Fin.castAdd 6 i)).trans h0).trans (min_le_left _ _)
    rw [Real.norm_eq_abs] at hu1
    have hab := neg_abs_le (u_flat x (Fin.castAdd 6 i))
    simp only [X_flat, Pi.add_apply, rescaleMap_weight]
    linarith
  obtain ⟨O, A, lam, u, hO_open, hx₀_O, hlam_pos, hu_sm, hu_small, hO_ball, hw_pos_O, hreal⟩ :=
    local_realization_of_flat_base machine3D hXf_sm hg₀_pd
      hflat hdom hw_pos (show 0 < δ_det / 4 by positivity) hg hg_symm hg_pd
  let invAff : R 3 → R 3 := fun z => lam⁻¹ • ((A⁻¹).val).mulVec (z - x₀)
  have hinv_sm : ContDiff ℝ ∞ invAff := by
    change ContDiff ℝ ∞ (fun z : R 3 => lam⁻¹ • (Matrix.mulVecLin (A⁻¹).val).toContinuousLinearMap (z - x₀))
    fun_prop
  let ψ : Fin 2 → R 3 → ℝ := fun ν z => (X_flat + u) (invAff z) (Fin.castAdd 6 ν)
  let f : Fin 2 → R 3 → R 3 := fun ν z k => lam * (X_flat + u) (invAff z) (Fin.natAdd 2 (blockIdx 3 2 ν k))
  let gs : Fin 2 → R 3 → Matrix (Fin 3) (Fin 3) ℝ := fun ν z => (ψ ν z) ^ 2 • pullbackMat (f ν) z
  have hcf (ν : Fin 2) : IsConformallyFlatOn O (gs ν) := by
    refine ⟨ψ ν, f ν, ?_, ?_, fun x hx => hw_pos_O x hx ν, ?_, fun _ _ => rfl⟩
    · exact ((contDiff_apply ℝ (fun _ => ℝ) (Fin.castAdd 6 ν)).comp (hXf_sm.add hu_sm)).comp hinv_sm
    · exact contDiff_pi.mpr fun k => contDiff_const.mul
        (((contDiff_apply ℝ (fun _ => ℝ) (Fin.natAdd 2 (blockIdx 3 2 ν k))).comp (hXf_sm.add hu_sm)).comp hinv_sm)
    · intro x hx
      let y := invAff x
      have hy_half : y ∈ Metric.closedBall (0 : R 3) (1 / 2 : ℝ) := hO_ball x hx
      have hy1 : y ∈ Metric.closedBall (0 : R 3) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hy_half ⊢; linarith
      let M_loc : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k i =>
        zDeriv (X_flat + u) (blockIdx 3 2 ν k) i y
      have hjac_eq : jacobianMat (f ν) x = M_loc * (A⁻¹).val := by
        ext k i
        unfold jacobianMat M_loc
        simp only [Matrix.of_apply, Matrix.mul_apply, f]
        have hdiff : Differentiable ℝ (fun z => (X_flat + u) z (Fin.natAdd 2 (blockIdx 3 2 ν k))) :=
          ((contDiff_apply ℝ (fun _ => ℝ) (Fin.natAdd 2 (blockIdx 3 2 ν k))).comp (hXf_sm.add hu_sm)).differentiable (by simp)
        rw [partialDeriv_affine_pullback hdiff x₀ (A⁻¹).val lam x i, ite_eq_right hlam_pos.ne']
        refine Finset.sum_congr rfl fun l _ => ?_
        have hd : DifferentiableAt ℝ (X_flat + u) y := (hXf_sm.add hu_sm).differentiable (by simp) y
        have hpd : partialDeriv (fun z => (X_flat + u) z (Fin.natAdd 2 (blockIdx 3 2 ν k))) l y =
            zDeriv (X_flat + u) (blockIdx 3 2 ν k) l y := by
          exact d1_eval_coord hd l (Fin.natAdd 2 (blockIdx 3 2 ν k))
        rw [hpd, mul_comm]
      rw [hjac_eq, Matrix.det_mul]
      have hAinv_det : ((A⁻¹).val).det ≠ 0 := by
        have h1 : A.val.det * ((A⁻¹).val).det = 1 := by
          rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
        exact right_ne_zero_of_mul_eq_one h1
      have hM_det : M_loc.det ≠ 0 := by
        apply hδν ν M_loc
        intro k i
        have hXr_sm := contDiff_rescaleMap (a := 2) (d := 6) (r := r) hX'_sm
        have hzd : zDeriv (X_flat + u) (blockIdx 3 2 ν k) i y =
            zDeriv X' (blockIdx 3 2 ν k) i (r • y) +
            d1 i u_flat y (Fin.natAdd 2 (blockIdx 3 2 ν k)) +
            d1 i u y (Fin.natAdd 2 (blockIdx 3 2 ν k)) := by
          have hd1 := hXr_sm.differentiable (by simp) y
          have hd2 := hu_flat_sm.differentiable (by simp) y
          have hd3 := hu_sm.differentiable (by simp) y
          change zDeriv (rescaleMap 2 6 r X' + u_flat + u) (blockIdx 3 2 ν k) i y = _
          rw [zDeriv_add (hd1.add hd2) hd3, zDeriv_add hd1 hd2,
            zDeriv_rescaleMap hr_pos.ne' hX'_sm.contDiffAt]
          rfl
        have hrx_dist : dist (r • y) 0 < ρ_z := by
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
          rw [Metric.mem_closedBall, dist_zero_right] at hy1
          have hrz : r ≤ ρ_z / 4 := hr_le_r0.trans ((min_le_right _ _).trans (min_le_left _ _))
          nlinarith
        have h1 : |zDeriv X' (blockIdx 3 2 ν k) i (r • y) - U3D (blockIdx 3 2 ν k) i| ≤ δ_det / 2 :=
          hρ_z hrx_dist (blockIdx 3 2 ν k) i
        have h2 : |d1 i u_flat y (Fin.natAdd 2 (blockIdx 3 2 ν k))| ≤ δ_det / 4 :=
          (norm_zDeriv_le_control1 ((hu_flat_small y).mono (by omega) le_rfl) _ i).trans (min_le_right _ _)
        have h3 : |d1 i u y (Fin.natAdd 2 (blockIdx 3 2 ν k))| ≤ δ_det / 4 :=
          norm_zDeriv_le_control1 ((hu_small y).mono (by omega) le_rfl) _ i
        change |zDeriv (X_flat + u) (blockIdx 3 2 ν k) i y - U3D (blockIdx 3 2 ν k) i| ≤ δν ν
        rw [hzd]
        have htri : |zDeriv X' (blockIdx 3 2 ν k) i (r • y) +
            d1 i u_flat y (Fin.natAdd 2 (blockIdx 3 2 ν k)) +
            d1 i u y (Fin.natAdd 2 (blockIdx 3 2 ν k)) - U3D (blockIdx 3 2 ν k) i| ≤
            |zDeriv X' (blockIdx 3 2 ν k) i (r • y) - U3D (blockIdx 3 2 ν k) i| +
            |d1 i u_flat y (Fin.natAdd 2 (blockIdx 3 2 ν k))| +
            |d1 i u y (Fin.natAdd 2 (blockIdx 3 2 ν k))| := by
          have heq : zDeriv X' (blockIdx 3 2 ν k) i (r • y) +
              d1 i u_flat y (Fin.natAdd 2 (blockIdx 3 2 ν k)) +
              d1 i u y (Fin.natAdd 2 (blockIdx 3 2 ν k)) - U3D (blockIdx 3 2 ν k) i =
              (zDeriv X' (blockIdx 3 2 ν k) i (r • y) - U3D (blockIdx 3 2 ν k) i) +
              d1 i u_flat y (Fin.natAdd 2 (blockIdx 3 2 ν k)) +
              d1 i u y (Fin.natAdd 2 (blockIdx 3 2 ν k)) := by ring
          rw [heq]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have hle := hδ_det_le ν
        linarith
      exact mul_ne_zero hM_det hAinv_det
  refine ⟨O, hO_open, hx₀_O, gs 0, gs 1, hcf 0, hcf 1, ?_⟩
  intro x hx
  rw [hreal x hx]
  ext i j
  unfold weightedPullbackMat gs pullbackMat
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Equiv.sum_comp (blockEquiv 3 2 (by norm_num)), Fintype.sum_prod_type, Fin.sum_univ_two]
  congr 1

set_option maxHeartbeats 6500000 in
theorem three_dim_two_conformally_flat : ThreeDimTwoConformallyFlat := by
  obtain ⟨z_base, hLevel⟩ := level B3D_gauss project_U3D_surj
  have hRich : Rich c32 0 z_base :=
    rich_of_shapes (by rw [hLevel.first]; exact project_U3D_surj) hLevel.second
      (by rw [hLevel.first]; exact rich_U3D_B3D)
  have hReady0 : Ready 0 c32 (initial 3 2) z_base := ready_initial hRich
  have hFit3 : Fit c32 (initial 3 2) z_base gFlatJet3D 3 := fun t b hb => by
    exact hLevel.flat B3D_gauss c32 t b (by omega)
  let a0 : Approx 0 c32 gFlatJet3D 0 := ⟨initial 3 2, z_base, hReady0, hFit3⟩
  let a1 : Approx 0 c32 gFlatJet3D 1 := (extend_one 0 a0).choose
  have ha1_m := (extend_one 0 a0).choose_spec
  let a2 : Approx 0 c32 gFlatJet3D 2 := (extend_one 1 a1).choose
  have ha2_m := (extend_one 1 a1).choose_spec
  have hw5_m : Matches a2.w (initial 3 2) 3 := (ha2_m.1.mono (by omega)).trans ha1_m.1
  have hz5_m : Matches a2.z z_base 3 := (ha2_m.2.mono (by omega)).trans ha1_m.2
  have hReady_pert : Ready 0 c32 (a2.w + dW3D) (a2.z + dZ3D) :=
    a2.ready.matches ((Matches.plus low_dW3D).mono (by omega)) ((Matches.plus low_dZ3D).mono (by omega))
  have hFit_pert : Fit c32 (a2.w + dW3D) (a2.z + dZ3D) gFlatJet3D 5 :=
    fit5_perturbed hLevel hw5_m hz5_m a2.fit
  let a2_pert : Approx 0 c32 gFlatJet3D 2 := ⟨a2.w + dW3D, a2.z + dZ3D, hReady_pert, hFit_pert⟩
  let M_ord : ℕ := rescaledOrder 6 4 32
  have hM_pos : 1 ≤ M_ord := by
    refine le_trans ?_ (le_max_left _ _)
    change 1 ≤ Gromov.Nash.order 7
    unfold Gromov.Nash.order
    omega
  have coordCases (c : Fin 8) : (∃ i : Fin 2, c = Fin.castAdd 6 i) ∨ ∃ r : Fin 6, c = Fin.natAdd 2 r :=
    Fin.addCases (m := 2) (n := 6)
      (motive := fun c => (∃ i : Fin 2, c = Fin.castAdd 6 i) ∨ ∃ r : Fin 6, c = Fin.natAdd 2 r)
      (fun i => Or.inl ⟨i, rfl⟩) (fun r => Or.inr ⟨r, rfl⟩) c
  obtain ⟨W₀, V₀, hW₀_5, hV₀_5, hFit₀⟩ := extend_from_five a2 M_ord
  obtain ⟨W₁, V₁, hW₁_5, hV₁_5, hFit₁⟩ := extend_from_five a2_pert M_ord
  obtain ⟨X₀, hX₀_sm, hX₀_W, hX₀_V, hX₀_van⟩ := realize_maps_flat3D (M := M_ord)
    (fun t b hb => hFit₀ t b (by omega))
  obtain ⟨X₁, hX₁_sm, hX₁_W, hX₁_V, hX₁_van⟩ := realize_maps_flat3D (M := M_ord)
    (fun t b hb => hFit₁ t b (by omega))
  have hW₀_3 : Matches W₀ (initial 3 2) 3 := (hW₀_5.mono (by omega)).trans hw5_m
  have hV₀_3 : Matches V₀ z_base 3 := (hV₀_5.mono (by omega)).trans hz5_m
  have hW₁_3 : Matches W₁ (initial 3 2) 3 :=
    (hW₁_5.mono (by omega)).trans (((Matches.plus low_dW3D).mono (by omega)).trans hw5_m)
  have hV₁_3 : Matches V₁ z_base 3 :=
    (hV₁_5.mono (by omega)).trans (((Matches.plus low_dZ3D).mono (by omega)).trans hz5_m)
  let X₀_shift : R 3 → R 8 := fun u => X₀ u - Fin.addCases (m := 2) (n := 6) (motive := fun _ => ℝ) (fun _ => 0) (fun r => X₀ 0 (Fin.natAdd 2 r))
  let X₁_shift : R 3 → R 8 := fun u => X₁ u - Fin.addCases (m := 2) (n := 6) (motive := fun _ => ℝ) (fun _ => 0) (fun r => X₁ 0 (Fin.natAdd 2 r))
  have hshift_props (X : R 3 → R 8) (W : Maps 3 2) (V : Maps 3 6)
      (hX_sm : ContDiff ℝ ∞ X)
      (hXW : ∀ i : Fin 2, ∀ b : MI 3, deg b ≤ M_ord + 3 →
        dList (word_exists b).choose (fun u => X u (Fin.castAdd 6 i)) 0 = W i b)
      (hXV : ∀ r : Fin 6, ∀ b : MI 3, deg b ≤ M_ord + 3 →
        dList (word_exists b).choose (fun u => X u (Fin.natAdd 2 r)) 0 = V r b)
      (hX_van : ∀ l ≤ M_ord, iteratedFDeriv ℝ l (fun y => (fun i j => normalMatrix U3D i j) - sqPhi c32 X y) 0 = 0)
      (hWm : Matches W (initial 3 2) 3) (hVm : Matches V z_base 3) :
      let Xs : R 3 → R 8 := fun u => X u - Fin.addCases (m := 2) (n := 6) (motive := fun _ => ℝ) (fun _ => 0) (fun r => X 0 (Fin.natAdd 2 r))
      ContDiff ℝ ∞ Xs ∧
      (∀ r : Fin 6, Xs 0 (Fin.natAdd 2 r) = 0) ∧
      (∀ ν : Fin 2, Xs 0 (wtIdx3 ν) = 1) ∧
      (∀ ν : Fin 2, ∀ i : Fin 3, d1 i Xs 0 (wtIdx3 ν) = 0) ∧
      (∀ r : Fin 6, ∀ i : Fin 3, d1 i Xs 0 (Fin.natAdd 2 r) = U3D r i) ∧
      (∀ r : Fin 6, ∀ i j : Fin 3, d2 i j Xs 0 (Fin.natAdd 2 r) = B3D (slotOf i j) r) ∧
      (∀ l ≤ M_ord, iteratedFDeriv ℝ l (fun y => (fun i j => normalMatrix U3D i j) - sqPhi c32 Xs y) 0 = 0) ∧
      (∀ (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ M_ord + 3) (idx : Fin m → Fin 3) (c : Fin 8),
        iteratedFDeriv ℝ m Xs 0 (fun j => basisVector (idx j)) c =
          Fin.addCases (m := 2) (n := 6) (motive := fun _ => ℝ) (fun i => W i (RealChart.order (List.ofFn idx))) (fun r => V r (RealChart.order (List.ofFn idx))) c) := by
    intro Xs
    have hXs_sm : ContDiff ℝ ∞ Xs := hX_sm.sub contDiff_const
    have hword_eq {f : R 3 → ℝ} (hf : ContDiff ℝ ∞ f) (ls : List (Fin 3)) :
        dList ls f 0 = dList (word_exists (RealChart.order ls)).choose f 0 := by
      let p0 : (Set.univ : Set (Space 3)) := ⟨0, Set.mem_univ _⟩
      let g_o : ↥(Set.univ : Set (Space 3)) → ℝ := fun u => f u.val
      have hg_o : Smooth p0 g_o := (smooth_univ_iff g_o).mpr hf
      have h1 := lift_word hg_o isOpen_univ ls p0
      rw [iterD_univ_eq_dList] at h1
      have h2 : lift p0 g_o p0 (RealChart.order ls) = dList (word_exists (RealChart.order ls)).choose f 0 := by
        unfold lift; rw [iterD_univ_eq_dList]
      exact h1.symm.trans h2
    have hsq_eq : sqPhi c32 Xs = sqPhi c32 X := by
      funext y i j
      unfold sqPhi wVal zDeriv
      refine Finset.sum_congr rfl fun r _ => ?_
      have hd_eq (k : Fin 3) : d1 k Xs y (Fin.natAdd 2 r) = d1 k X y (Fin.natAdd 2 r) := by
        have h1 : fderiv ℝ Xs y = fderiv ℝ X y := fderiv_sub_const _
        simp [d1, h1]
      rw [hd_eq i, hd_eq j]
      cases c32 r <;> simp [Xs]
    have hderiv_ge1 (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ M_ord + 3) (idx : Fin m → Fin 3) (c : Fin 8) :
        iteratedFDeriv ℝ m Xs 0 (fun j => basisVector (idx j)) c =
          Fin.addCases (m := 2) (n := 6) (motive := fun _ => ℝ) (fun i => W i (RealChart.order (List.ofFn idx))) (fun r => V r (RealChart.order (List.ofFn idx))) c := by
      have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) c).iteratedFDeriv_comp_left
        hXs_sm.contDiffAt (x := 0) (i := m) (by simp)
      have hev := congrArg (fun M => M (fun j => basisVector (idx j))) hcomp
      change iteratedFDeriv ℝ m (fun u => Xs u c) 0 (fun j => basisVector (idx j)) =
        iteratedFDeriv ℝ m Xs 0 (fun j => basisVector (idx j)) c at hev
      rw [← hev]
      have hc : ContDiff ℝ ∞ (fun u => X u c) := contDiff_pi.mp hX_sm c
      have hsub_eq : iteratedFDeriv ℝ m (fun u => Xs u c) 0 = iteratedFDeriv ℝ m (fun u => X u c) 0 := by
        have hfn : (fun u : R 3 => Xs u c) = (fun u => X u c) - fun _ =>
            (Fin.addCases (m := 2) (n := 6) (motive := fun _ => ℝ) (fun _ => (0 : ℝ)) (fun r => X 0 (Fin.natAdd 2 r)) c) := rfl
        rw [hfn]
        exact iteratedFDeriv_sub_const_apply (f := fun u => X u c) hm _
      rw [hsub_eq, iteratedFDeriv_basis_eq_dList hc m idx 0,
        hword_eq hc (List.ofFn idx)]
      have hdeg_ord : deg (RealChart.order (List.ofFn idx)) = m := by
        have hord_deg : ∀ ls : List (Fin 3), deg (RealChart.order ls) = ls.length := by
          intro ls; induction ls with
          | nil => simp [RealChart.order, deg]
          | cons a rest ih => rw [order_cons, deg_step, ih]; simp
        rw [hord_deg, List.length_ofFn]
      obtain ⟨i, rfl⟩ | ⟨r, rfl⟩ := coordCases c
      · simp only [Fin.addCases_left]; exact hXW i _ (by omega)
      · simp only [Fin.addCases_right]; exact hXV r _ (by omega)
    refine ⟨hXs_sm, fun r => by simp [Xs], ?_, ?_, ?_, ?_, by rw [hsq_eq]; exact hX_van, hderiv_ge1⟩
    · intro ν
      have h1 := hXW ν 0 (by simp [deg])
      have h2 := hword_eq ((contDiff_apply ℝ (fun _ => ℝ) (wtIdx3 ν)).comp hX_sm) []
      have hord0 : RealChart.order ([] : List (Fin 3)) = 0 := by funext j; simp [RealChart.order]
      rw [hord0] at h2
      have h3 : X 0 (wtIdx3 ν) = W ν 0 := h2.trans h1
      unfold wtIdx3 at h3
      simp only [Xs, wtIdx3, Pi.sub_apply, Fin.addCases_left, sub_zero, h3, hWm ν 0 (by simp [deg]),
        initial, oneJet]
      rfl
    · intro ν i
      have h1 := hderiv_ge1 1 le_rfl (by omega) ![i] (wtIdx3 ν)
      have hord1 : RealChart.order (List.ofFn (![i] : Fin 1 → Fin 3)) = unitMI i := by
        simp [List.ofFn_succ, order_cons, show RealChart.order ([] : List (Fin 3)) = 0 by funext j; simp [RealChart.order]]
      simp only [iteratedFDeriv_one_apply, wtIdx3, Fin.addCases_left, hord1] at h1
      change d1 i Xs 0 (wtIdx3 ν) = W ν (unitMI i) at h1
      rw [h1, hWm ν (unitMI i) (by simp [deg, unitMI])]
      have hne : unitMI i ≠ 0 := fun h => by have := congrFun h i; simp [unitMI] at this
      simp [initial, oneJet, hne]
    · intro r i
      have h1 := hderiv_ge1 1 le_rfl (by omega) ![i] (Fin.natAdd 2 r)
      have hord1 : RealChart.order (List.ofFn (![i] : Fin 1 → Fin 3)) = unitMI i := by
        simp [List.ofFn_succ, order_cons, show RealChart.order ([] : List (Fin 3)) = 0 by funext j; simp [RealChart.order]]
      simp only [Fin.addCases_right, hord1] at h1
      have hfin : (fun _ : Fin 1 => basisVector i) = fun j : Fin 1 => basisVector ((![i] : Fin 1 → Fin 3) j) := by
        funext j; fin_cases j; rfl
      rw [show d1 i Xs 0 (Fin.natAdd 2 r) = iteratedFDeriv ℝ 1 Xs 0 (fun _ => basisVector i) (Fin.natAdd 2 r) by
        simp [d1, iteratedFDeriv_one_apply], hfin, h1, hVm r (unitMI i) (by simp [deg, unitMI])]
      exact congrFun (congrFun hLevel.first r) i
    · intro r i j
      have h1 := hderiv_ge1 2 (by omega) (by omega) ![i, j] (Fin.natAdd 2 r)
      have hord2 : RealChart.order (List.ofFn (![i, j] : Fin 2 → Fin 3)) = unitMI i + unitMI j := by
        simp [List.ofFn_succ, order_cons, show RealChart.order ([] : List (Fin 3)) = 0 by funext j; simp [RealChart.order], add_comm]
      simp only [Fin.addCases_right, hord2] at h1
      have hd2_eq : d2 i j Xs 0 (Fin.natAdd 2 r) =
          iteratedFDeriv ℝ 2 Xs 0 (fun k : Fin 2 => basisVector ((![i, j] : Fin 2 → Fin 3) k)) (Fin.natAdd 2 r) := by
        rw [d2_eq_fderiv2 hXs_sm.contDiffAt i j]
        have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) Xs 0 ![basisVector i, basisVector j]
        have hfin : (fun k : Fin 2 => basisVector ((![i, j] : Fin 2 → Fin 3) k)) =
            ![basisVector i, basisVector j] := by funext k; fin_cases k <;> rfl
        rw [hfin]; simpa using congrFun h2.symm (Fin.natAdd 2 r)
      rw [hd2_eq, h1, hVm r (unitMI i + unitMI j) (by rw [deg_step]; simp [deg, unitMI])]
      exact congrFun (hLevel.second_at i j) r
  obtain ⟨hX₀s_sm, hX₀s_z0, hX₀s_w0, hX₀s_w1, hX₀s_z1, hX₀s_z2, hX₀s_van, hX₀s_ge1⟩ :=
    hshift_props X₀ W₀ V₀ hX₀_sm hX₀_W hX₀_V hX₀_van hW₀_3 hV₀_3
  obtain ⟨hX₁s_sm, hX₁s_z0, hX₁s_w0, hX₁s_w1, hX₁s_z1, hX₁s_z2, hX₁s_van, hX₁s_ge1⟩ :=
    hshift_props X₁ W₁ V₁ hX₁_sm hX₁_W hX₁_V hX₁_van hW₁_3 hV₁_3
  have hjet3_eq : jet 3 X₁_shift 0 = jet 3 X₀_shift 0 := by
    funext m
    rcases m with ⟨_ | k, hk⟩
    · change iteratedFDeriv ℝ 0 X₁_shift 0 = iteratedFDeriv ℝ 0 X₀_shift 0
      ext v idx
      simp only [iteratedFDeriv_zero_apply]
      obtain ⟨ν, rfl⟩ | ⟨r, rfl⟩ := coordCases idx
      · exact (hX₁s_w0 ν).trans (hX₀s_w0 ν).symm
      · exact (hX₁s_z0 r).trans (hX₀s_z0 r).symm
    · change iteratedFDeriv ℝ (k + 1) X₁_shift 0 = iteratedFDeriv ℝ (k + 1) X₀_shift 0
      have hk1 : 1 ≤ k + 1 := by omega
      have hk3 : k + 1 ≤ 3 := by omega
      ext v c
      have hproj (X : R 3 → R 8) (hX : ContDiff ℝ ∞ X) (v : Fin (k + 1) → R 3) :
          iteratedFDeriv ℝ (k + 1) X 0 v c = iteratedFDeriv ℝ (k + 1) (fun u => X u c) 0 v := by
        have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) c).iteratedFDeriv_comp_left
          hX.contDiffAt (x := 0) (i := k + 1) (by simp)
        exact (congrArg (fun M => M v) hcomp).symm
      rw [hproj X₁_shift hX₁s_sm, hproj X₀_shift hX₀s_sm]
      have hc1 : ContDiff ℝ ∞ (fun u => X₁_shift u c) := contDiff_pi.mp hX₁s_sm c
      have hc0 : ContDiff ℝ ∞ (fun u => X₀_shift u c) := contDiff_pi.mp hX₀s_sm c
      have hsub_zero : iteratedFDeriv ℝ (k + 1) (fun u => (X₁_shift - X₀_shift) u c) 0 = 0 := by
        apply multilinear_eq_zero_of_basis
        intro idx
        have hfn : (fun u => (X₁_shift - X₀_shift) u c) = (fun u => X₁_shift u c) - (fun u => X₀_shift u c) := rfl
        rw [hfn, iteratedFDeriv_sub_apply
          (hc1.contDiffAt.of_le (by simp))
          (hc0.contDiffAt.of_le (by simp))]
        rw [sub_apply, ← hproj X₁_shift hX₁s_sm, ← hproj X₀_shift hX₀s_sm]
        erw [hX₁s_ge1 (k + 1) hk1 (by omega) idx c, hX₀s_ge1 (k + 1) hk1 (by omega) idx c]
        have hdeg_ord : deg (RealChart.order (List.ofFn idx)) = k + 1 := by
          have hord_deg : ∀ ls : List (Fin 3), deg (RealChart.order ls) = ls.length := by
            intro ls; induction ls with
            | nil => simp [RealChart.order, deg]
            | cons a rest ih => rw [order_cons, deg_step, ih]; simp
          rw [hord_deg, List.length_ofFn]
        obtain ⟨i, rfl⟩ | ⟨r, rfl⟩ := coordCases c
        · simp only [Fin.addCases_left]
          rw [hW₁_5 i _ (by omega), hW₀_5 i _ (by omega)]
          have h0 := low_dW3D i (RealChart.order (List.ofFn idx)) (by omega)
          simp only [a2_pert, Pi.add_apply, add_sub_cancel_left, h0]
        · simp only [Fin.addCases_right]
          rw [hV₁_5 r _ (by omega), hV₀_5 r _ (by omega)]
          have h0 := low_dZ3D r (RealChart.order (List.ofFn idx)) (by omega)
          simp only [a2_pert, Pi.add_apply, add_sub_cancel_left, h0]
      have hfn : (fun u => (X₁_shift - X₀_shift) u c) = (fun u => X₁_shift u c) - (fun u => X₀_shift u c) := rfl
      rw [hfn, iteratedFDeriv_sub_apply
        (hc1.contDiffAt.of_le (by simp))
        (hc0.contDiffAt.of_le (by simp))] at hsub_zero
      exact sub_eq_zero.mp (congrArg (fun M => M v) hsub_zero)
  have h4_diff (idx : Fin 4 → Fin 3) (c : Fin 8) :
      iteratedFDeriv ℝ 4 (X₁_shift - X₀_shift) 0 (fun j => basisVector (idx j)) c =
        if (∀ j : Fin 4, idx j = 0) then
          ![120, -120, 144, 0, 0, -72, 0, 0] c
        else 0 := by
    rw [iteratedFDeriv_sub_apply (hX₁s_sm.contDiffAt.of_le (by simp)) (hX₀s_sm.contDiffAt.of_le (by simp))]
    simp only [sub_apply, Pi.sub_apply,
      hX₁s_ge1 4 (by omega) (by omega) idx c, hX₀s_ge1 4 (by omega) (by omega) idx c]
    have hdeg_ord : deg (RealChart.order (List.ofFn idx)) = 4 := by
      have hord_deg : ∀ ls : List (Fin 3), deg (RealChart.order ls) = ls.length := by
        intro ls; induction ls with
        | nil => simp [RealChart.order, deg]
        | cons a rest ih => rw [order_cons, deg_step, ih]; simp
      rw [hord_deg, List.length_ofFn]
    have hiff : RealChart.order (List.ofFn idx) = mi3 4 0 0 ↔ ∀ j : Fin 4, idx j = 0 := by
      constructor
      · intro heq j
        have hmem : idx j ∈ List.ofFn idx := List.mem_ofFn.mpr ⟨j, rfl⟩
        have hpos : 0 < RealChart.order (List.ofFn idx) (idx j) := List.count_pos_iff.mpr hmem
        rw [heq] at hpos
        generalize idx j = a at hpos ⊢
        fin_cases a <;> simp [mi3] at hpos ⊢
      · intro hall
        have hls : List.ofFn idx = [0, 0, 0, 0] := by
          simp [List.ofFn_succ, hall]
        rw [hls]
        funext a; fin_cases a <;> simp [RealChart.order, mi3]
    obtain ⟨i, rfl⟩ | ⟨r, rfl⟩ := coordCases c
    · simp only [Fin.addCases_left]
      rw [hW₁_5 i _ (by omega), hW₀_5 i _ (by omega)]
      simp only [a2_pert, Pi.add_apply, add_sub_cancel_left, dW3D, hiff]
      fin_cases i <;> split_ifs <;> rfl
    · simp only [Fin.addCases_right]
      rw [hV₁_5 r _ (by omega), hV₀_5 r _ (by omega)]
      simp only [a2_pert, Pi.add_apply, add_sub_cancel_left, dZ3D, hiff]
      have hne5 : RealChart.order (List.ofFn idx) ≠ mi3 5 0 0 := fun h => by rw [h, deg_mi3] at hdeg_ord; omega
      have hne41 : RealChart.order (List.ofFn idx) ≠ mi3 4 1 0 := fun h => by rw [h, deg_mi3] at hdeg_ord; omega
      simp only [hne5, hne41, ↓reduceIte]
      fin_cases r <;> split_ifs <;> rfl
  have hjump := pert_nc_jump hX₀s_sm hX₁s_sm hX₀s_w0 hX₀s_w1 hX₀s_z1 hX₀s_z2 hjet3_eq h4_diff
  have hex_good : ∃ X' : R 3 → R 8, ContDiff ℝ ∞ X' ∧
      (∀ r : Fin 6, X' 0 (Fin.natAdd 2 r) = 0) ∧
      (∀ ν : Fin 2, X' 0 (wtIdx3 ν) = 1) ∧
      (∀ r : Fin 6, ∀ i : Fin 3, zDeriv X' r i 0 = U3D r i) ∧
      D_3D (jet 6 X' 0) ≠ 0 ∧
      ∀ l ≤ M_ord, iteratedFDeriv ℝ l (fun y => (fun i j => normalMatrix U3D i j) - sqPhi c32 X' y) 0 = 0 := by
    obtain ⟨hdetg1, _, he0, _, hdetE, _⟩ := base2jet_vals (X := X₀_shift) hX₀s_sm hX₀s_w0 hX₀s_w1 hX₀s_z1 hX₀s_z2
    by_cases hnc0 : N_c3D (jet 4 X₀_shift 0) ≠ 0
    · refine ⟨X₀_shift, hX₀s_sm, hX₀s_z0, hX₀s_w0, hX₀s_z1, ?_, hX₀s_van⟩
      dsimp only [D_3D, D_3D4, truncate_jet]
      rw [hdetg1, he0, hdetE]
      exact mul_ne_zero (by norm_num) hnc0
    · push Not at hnc0
      have hnc1 : N_c3D (jet 4 X₁_shift 0) ≠ 0 := by
        rw [hnc0, sub_zero] at hjump
        rw [hjump]; norm_num
      have hjet2_eq : jet 2 X₁_shift 0 = jet 2 X₀_shift 0 := by
        have := congrArg (truncateTower (n := 3) (F := R 8) (by omega : 2 ≤ 3)) hjet3_eq
        simpa [truncate_jet] using this
      refine ⟨X₁_shift, hX₁s_sm, hX₁s_z0, hX₁s_w0, hX₁s_z1, ?_, hX₁s_van⟩
      dsimp only [D_3D, D_3D4, truncate_jet]
      rw [hjet2_eq, hdetg1, he0, hdetE]
      exact mul_ne_zero (by norm_num) hnc1
  exact three_dim_of_flat_jet hex_good

end ThreeDimMain

end ConformalDecomposition
end
