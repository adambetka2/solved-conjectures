module

public import MassGap.QuantumRigidity.SUNHaarIntegration
public import MassGap.QuantumRigidity.SUNDimension
public import Digitization.MultiLinkForm
public import Digitization.GaugeGround
public import Digitization.AlmostCommuting
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Finset Real Matrix
open YMMassGap.SUNRigidity
open YMMassGap.QuantumRigidity.SUNHamiltonianForm (Axis axisPath)
open Digitization.MultiLinkForm
open Digitization.GaugeGround
open Digitization.AlmostCommuting

namespace Digitization.GaugeCoordinates

section TreeChordCoordinates

variable {N : ℕ}

structure RootedTree (V : ℕ) where
  root : Fin V
  parent : Fin V → Fin V
  depth : Fin V → ℕ
  depth_root : depth root = 0
  parent_root : parent root = root
  depth_parent_lt : ∀ v : Fin V, v ≠ root → depth (parent v) < depth v

def treeHolonomy {V : ℕ} (T : RootedTree V) (u : {v : Fin V // v ≠ T.root} → SUN N) :
    Fin V → SUN N :=
  WellFounded.fix (InvImage.wf T.depth Nat.lt_wfRel.wf) fun v rec =>
    if hv : v = T.root then 1
    else rec (T.parent v) (T.depth_parent_lt v hv) * u ⟨v, hv⟩

theorem treeHolonomy_root {V : ℕ} (T : RootedTree V) (u : {v : Fin V // v ≠ T.root} → SUN N) :
    treeHolonomy T u T.root = 1 := by
  unfold treeHolonomy
  rw [WellFounded.fix_eq]
  simp

theorem treeHolonomy_step {V : ℕ} (T : RootedTree V) (u : {v : Fin V // v ≠ T.root} → SUN N)
    {v : Fin V} (hv : v ≠ T.root) :
    treeHolonomy T u v = treeHolonomy T u (T.parent v) * u ⟨v, hv⟩ := by
  unfold treeHolonomy
  rw [WellFounded.fix_eq]
  simp [hv]

def treeEdgeFromHolonomy {V : ℕ} (T : RootedTree V) (h : {v : Fin V // v ≠ T.root} → SUN N) :
    {v : Fin V // v ≠ T.root} → SUN N :=
  fun v => (if hp : T.parent v.1 = T.root then (1 : SUN N) else h ⟨T.parent v.1, hp⟩)⁻¹ * h v

def treeHolonomyEquiv {V : ℕ} (T : RootedTree V) :
    ({v : Fin V // v ≠ T.root} → SUN N) ≃ ({v : Fin V // v ≠ T.root} → SUN N) where
  toFun u v := treeHolonomy T u v.1
  invFun := treeEdgeFromHolonomy T
  left_inv u := by
    funext v
    dsimp [treeEdgeFromHolonomy]
    rw [treeHolonomy_step T u v.2]
    split_ifs with hp
    · rw [hp, treeHolonomy_root, inv_one, one_mul, one_mul]
    · rw [inv_mul_cancel_left]
  right_inv h := by
    have hall : ∀ v : Fin V, treeHolonomy T (treeEdgeFromHolonomy T h) v =
        if hv : v = T.root then 1 else h ⟨v, hv⟩ := by
      intro v
      induction hd : T.depth v using Nat.strong_induction_on generalizing v with
      | _ d ih =>
        by_cases hv : v = T.root
        · rw [hv, treeHolonomy_root]; simp only [↓reduceDIte]
        · simp only [hv, ↓reduceDIte]
          rw [treeHolonomy_step T _ hv]
          have hlt : T.depth (T.parent v) < d := hd ▸ T.depth_parent_lt v hv
          rw [ih (T.depth (T.parent v)) hlt (T.parent v) rfl]
          dsimp [treeEdgeFromHolonomy]
          split_ifs with hp <;> simp
    funext v
    have hv := hall v.1
    simp only [v.2, ↓reduceDIte] at hv
    exact hv

private theorem sunHaar_left_mp (a : SUN N) :
    MeasurePreserving (fun x : SUN N => a * x) (sunHaar N) (sunHaar N) :=
  MeasureTheory.measurePreserving_mul_left (sunHaar N) a

private theorem sunHaar_right_mp (a : SUN N) :
    MeasurePreserving (fun x : SUN N => x * a) (sunHaar N) (sunHaar N) :=
  MeasureTheory.measurePreserving_mul_right (sunHaar N) a

theorem chordTransform_measurePreserving {T C : ℕ}
    (src dst : Fin C → Fin T) :
    MeasurePreserving
      (fun p : (Fin T → SUN N) × (Fin C → SUN N) =>
        (p.1, fun c => p.1 (src c) * p.2 c * (p.1 (dst c))⁻¹))
      ((Measure.pi fun _ : Fin T => sunHaar N).prod (Measure.pi fun _ : Fin C => sunHaar N))
      ((Measure.pi fun _ : Fin T => sunHaar N).prod (Measure.pi fun _ : Fin C => sunHaar N)) := by
  let F : (Fin T → SUN N) × (Fin C → SUN N) → (Fin T → SUN N) × (Fin C → SUN N) :=
    fun p => (p.1, fun c => p.1 (src c) * p.2 c * (p.1 (dst c))⁻¹)
  have hF_meas : Measurable F := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun c => ?_)
    exact (((measurable_pi_apply (src c)).comp measurable_fst).mul
      ((measurable_pi_apply c).comp measurable_snd)).mul
      (((measurable_pi_apply (dst c)).comp measurable_fst).inv)
  refine ⟨hF_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hF_meas hs, Measure.prod_apply (hF_meas hs), Measure.prod_apply hs]
  refine lintegral_congr fun h => ?_
  have hpre : Prod.mk h ⁻¹' (F ⁻¹' s) =
      (fun u : Fin C → SUN N => fun c => h (src c) * u c * (h (dst c))⁻¹) ⁻¹' (Prod.mk h ⁻¹' s) := by
    ext u; rfl
  rw [hpre]
  have hslice : MeasurePreserving
      (fun u : Fin C → SUN N => fun c => h (src c) * u c * (h (dst c))⁻¹)
      (Measure.pi fun _ : Fin C => sunHaar N) (Measure.pi fun _ : Fin C => sunHaar N) := by
    have hmp_c : ∀ c : Fin C, MeasurePreserving (fun u : SUN N => h (src c) * u * (h (dst c))⁻¹)
        (sunHaar N) (sunHaar N) := fun c =>
      (sunHaar_right_mp (h (dst c))⁻¹).comp (sunHaar_left_mp (h (src c)))
    exact MeasureTheory.measurePreserving_pi (fun _ : Fin C => sunHaar N)
      (fun _ : Fin C => sunHaar N) hmp_c
  exact hslice.measure_preimage (measurable_prodMk_left hs).nullMeasurableSet

theorem gaugeAct_tree_chord_coords {V : ℕ} (T : RootedTree V)
    (g : Fin V → SUN N)
    (u : {v : Fin V // v ≠ T.root} → SUN N)
    (h_edge : {v : Fin V // v ≠ T.root} → SUN N)
    (h_def : ∀ v, h_edge v = g (T.parent v.1) * u v * (g v.1)⁻¹) :
    ∀ v : Fin V, treeHolonomy T h_edge v = g T.root * treeHolonomy T u v * (g v)⁻¹ := by
  intro v
  induction hd : T.depth v using Nat.strong_induction_on generalizing v with
  | _ d ih =>
    by_cases hv : v = T.root
    · subst hv; rw [treeHolonomy_root, treeHolonomy_root, mul_one, mul_inv_cancel]
    · rw [treeHolonomy_step T h_edge hv, treeHolonomy_step T u hv]
      have hlt : T.depth (T.parent v) < d := hd ▸ T.depth_parent_lt v hv
      rw [ih (T.depth (T.parent v)) hlt (T.parent v) rfl, h_def ⟨v, hv⟩]
      group

theorem gaugeAct_chord_conj {N : ℕ} (g_root g_s g_t h_s h_t u : SUN N) :
    (g_root * h_s * g_s⁻¹) * (g_s * u * g_t⁻¹) * (g_root * h_t * g_t⁻¹)⁻¹ =
    g_root * (h_s * u * h_t⁻¹) * g_root⁻¹ := by
  group

end TreeChordCoordinates

section TelescopingBounds

variable {N : ℕ}

theorem frob_mul_sub_one_le (A B : SUN N) :
    ‖(A * B).val - 1‖ ≤ ‖A.val - 1‖ + ‖B.val - 1‖ := by
  have hsp : (A * B).val - 1 = A.val * (B.val - 1) + (A.val - 1) := by
    change A.val * B.val - 1 = _; rw [mul_sub, mul_one]; abel
  rw [hsp]
  have h1 := norm_add_le (A.val * (B.val - 1)) (A.val - 1)
  rw [left_unitary_norm A (B.val - 1)] at h1
  linarith

theorem frob_inv_sub_one (A : SUN N) :
    ‖A⁻¹.val - 1‖ = ‖A.val - 1‖ := by
  have h1 : A⁻¹.val - 1 = -(A⁻¹.val * (A.val - 1)) := by
    have hmul : A⁻¹.val * A.val = 1 := by
      change (A⁻¹ * A).val = (1 : SUN N).val; rw [inv_mul_cancel]
    rw [mul_sub, hmul, mul_one]; abel
  rw [h1, norm_neg, left_unitary_norm A⁻¹ (A.val - 1)]

theorem frob_conj_sub_one (A R : SUN N) :
    ‖(A * R * A⁻¹).val - 1‖ = ‖R.val - 1‖ := by
  have h1 : (A * R * A⁻¹).val - 1 = A.val * (R.val - 1) * A⁻¹.val := by
    have hAA : A.val * A⁻¹.val = 1 := by
      change (A * A⁻¹).val = (1 : SUN N).val; rw [mul_inv_cancel]
    change A.val * R.val * A⁻¹.val - 1 = _
    rw [mul_sub, sub_mul, mul_one, hAA]
  rw [h1]
  have hright : ‖A.val * (R.val - 1) * A⁻¹.val‖ = ‖A.val * (R.val - 1)‖ := by
    have hstar := Matrix.frobenius_norm_conjTranspose (A.val * (R.val - 1) * A⁻¹.val)
    have hstar2 := Matrix.frobenius_norm_conjTranspose (A.val * (R.val - 1))
    rw [← hstar, Matrix.conjTranspose_mul, ← hstar2]
    have hAiH : (A⁻¹.val)ᴴ = A.val := by
      have h1 : A⁻¹.val = A.valᴴ := by
        have hm : A⁻¹.val * A.val = 1 := by
          change (A⁻¹ * A).val = (1 : SUN N).val; rw [inv_mul_cancel]
        have hu : A.val * A.valᴴ = 1 := unitary_eq A
        calc A⁻¹.val = A⁻¹.val * (A.val * A.valᴴ) := by rw [hu, mul_one]
          _ = (A⁻¹.val * A.val) * A.valᴴ := (mul_assoc _ _ _).symm
          _ = A.valᴴ := by rw [hm, one_mul]
      rw [h1, Matrix.conjTranspose_conjTranspose]
    rw [hAiH]
    exact left_unitary_norm A _
  rw [hright, left_unitary_norm A (R.val - 1)]

def conjProd {N : ℕ} (factors : List (SUN N × SUN N × Bool)) : SUN N :=
  factors.foldr (fun f acc => (f.1 * (if f.2.2 then f.2.1⁻¹ else f.2.1) * f.1⁻¹) * acc) 1

theorem telescoping_conj_prod_bound (factors : List (SUN N × SUN N × Bool)) :
    ‖(conjProd factors).val - 1‖ ≤ (factors.map fun f => ‖f.2.1.val - 1‖).sum := by
  induction factors with
  | nil => simp [conjProd]
  | cons f fs ih =>
    change ‖((f.1 * (if f.2.2 then f.2.1⁻¹ else f.2.1) * f.1⁻¹) * conjProd fs).val - 1‖ ≤
      ‖f.2.1.val - 1‖ + (fs.map fun f => ‖f.2.1.val - 1‖).sum
    have h1 := frob_mul_sub_one_le (f.1 * (if f.2.2 then f.2.1⁻¹ else f.2.1) * f.1⁻¹) (conjProd fs)
    rw [frob_conj_sub_one] at h1
    have h2 : ‖(if f.2.2 then f.2.1⁻¹ else f.2.1).val - 1‖ = ‖f.2.1.val - 1‖ := by
      cases f.2.2 <;> simp [frob_inv_sub_one]
    rw [h2] at h1
    linarith

theorem chord_relator_frob_sq_bound [Fact (2 ≤ N)] {P K : ℕ}
    (U_p : Fin P → SUN N)
    (y : Fin K → SUN N)
    (L : ℕ)
    (hrel : ∀ i : Fin K, ∃ facs : List (SUN N × Fin P × Bool),
      facs.length ≤ L ∧
      y i = conjProd (facs.map fun f => (f.1, U_p f.2.1, f.2.2))) :
    ∑ i : Fin K, ‖(y i).val - 1‖ ^ 2 ≤
      (2 * (N : ℝ) * (K : ℝ) * (L : ℝ) ^ 2) * ∑ p : Fin P, deficit (U_p p) := by
  have hV_nonneg : 0 ≤ ∑ p : Fin P, deficit (U_p p) :=
    Finset.sum_nonneg fun p _ => deficit_nonneg (U_p p)
  have hterm (i : Fin K) :
      ‖(y i).val - 1‖ ^ 2 ≤ (2 * (N : ℝ) * (L : ℝ) ^ 2) * ∑ p : Fin P, deficit (U_p p) := by
    obtain ⟨facs, hlen, hy⟩ := hrel i
    have h1 := telescoping_conj_prod_bound (facs.map fun f => (f.1, U_p f.2.1, f.2.2))
    rw [← hy] at h1
    have heach : ∀ f ∈ facs, ‖(U_p f.2.1).val - 1‖ ≤
        Real.sqrt (2 * (N : ℝ) * ∑ p : Fin P, deficit (U_p p)) := by
      intro f _
      have hsq : ‖(U_p f.2.1).val - 1‖ ^ 2 ≤ 2 * (N : ℝ) * ∑ p : Fin P, deficit (U_p p) := by
        rw [identity_deficit (U_p f.2.1)]
        have hle : deficit (U_p f.2.1) ≤ ∑ p : Fin P, deficit (U_p p) :=
          Finset.single_le_sum (fun p _ => deficit_nonneg (U_p p)) (Finset.mem_univ f.2.1)
        exact mul_le_mul_of_nonneg_left hle (by positivity)
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    have hsum_le : (List.map (fun f => ‖f.2.1.val - 1‖)
        (List.map (fun f => (f.1, U_p f.2.1, f.2.2)) facs)).sum ≤
        (L : ℝ) * Real.sqrt (2 * (N : ℝ) * ∑ p : Fin P, deficit (U_p p)) := by
      rw [List.map_map]
      have hlist : ∀ l : List (SUN N × Fin P × Bool),
          (∀ f ∈ l, ‖(U_p f.2.1).val - 1‖ ≤ Real.sqrt (2 * (N : ℝ) * ∑ p : Fin P, deficit (U_p p))) →
          (l.map fun f => ‖(U_p f.2.1).val - 1‖).sum ≤
            (l.length : ℝ) * Real.sqrt (2 * (N : ℝ) * ∑ p : Fin P, deficit (U_p p)) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro h
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := h a (List.mem_cons_self ..)
          have h2 := ih fun f hf => h f (List.mem_cons_of_mem _ hf)
          linarith
      have hlenr : (facs.length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hlen
      exact (hlist facs heach).trans (mul_le_mul_of_nonneg_right hlenr (Real.sqrt_nonneg _))
    have hnorm := h1.trans hsum_le
    calc
      ‖(y i).val - 1‖ ^ 2
          ≤ ((L : ℝ) * Real.sqrt (2 * (N : ℝ) * ∑ p : Fin P, deficit (U_p p))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (L : ℝ) ^ 2 * (2 * (N : ℝ) * ∑ p : Fin P, deficit (U_p p)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ = (2 * (N : ℝ) * (L : ℝ) ^ 2) * ∑ p : Fin P, deficit (U_p p) := by ring
  calc
    ∑ i : Fin K, ‖(y i).val - 1‖ ^ 2
        ≤ ∑ _ : Fin K, (2 * (N : ℝ) * (L : ℝ) ^ 2) * ∑ p : Fin P, deficit (U_p p) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = (2 * (N : ℝ) * (K : ℝ) * (L : ℝ) ^ 2) * ∑ p : Fin P, deficit (U_p p) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem winding_commutator_frob_bound [Fact (2 ≤ N)] {P : ℕ}
    (U_p : Fin P → SUN N) (q1 q2 : SUN N) (L : ℕ)
    (hrel : ∃ facs : List (SUN N × Fin P × Bool),
      facs.length ≤ L ∧
      q1 * q2 * q1⁻¹ * q2⁻¹ = conjProd (facs.map fun f => (f.1, U_p f.2.1, f.2.2))) :
    ‖q1.val * q2.val - q2.val * q1.val‖ ≤
      (L : ℝ) * Real.sqrt (2 * (N : ℝ) * ∑ p : Fin P, deficit (U_p p)) := by
  have hcomm_eq : ‖q1.val * q2.val - q2.val * q1.val‖ = ‖(q1 * q2 * q1⁻¹ * q2⁻¹).val - 1‖ := by
    have hmul : (q1 * q2 * q1⁻¹ * q2⁻¹).val - 1 = (q1.val * q2.val - q2.val * q1.val) * (q2 * q1)⁻¹.val := by
      have hinv : (q2 * q1)⁻¹.val = q1⁻¹.val * q2⁻¹.val := by
        change (q2 * q1)⁻¹.val = (q1⁻¹ * q2⁻¹).val; rw [_root_.mul_inv_rev]
      have h1 : (q2 * q1).val * (q2 * q1)⁻¹.val = 1 := by
        change ((q2 * q1) * (q2 * q1)⁻¹).val = (1 : SUN N).val; rw [mul_inv_cancel]
      change q1.val * q2.val * q1⁻¹.val * q2⁻¹.val - 1 = _
      rw [sub_mul, hinv, show q2.val * q1.val * (q1⁻¹.val * q2⁻¹.val) = 1 by
        rw [← hinv]; exact h1]
      simp [mul_assoc]
    rw [hmul]
    have hstar1 := Matrix.frobenius_norm_conjTranspose ((q1.val * q2.val - q2.val * q1.val) * (q2 * q1)⁻¹.val)
    have hstar2 := Matrix.frobenius_norm_conjTranspose (q1.val * q2.val - q2.val * q1.val)
    rw [← hstar1, Matrix.conjTranspose_mul, ← hstar2]
    have hH : ((q2 * q1)⁻¹.val)ᴴ = (q2 * q1).val := by
      have hm : (q2 * q1)⁻¹.val * (q2 * q1).val = 1 := by
        change ((q2 * q1)⁻¹ * (q2 * q1)).val = (1 : SUN N).val; rw [inv_mul_cancel]
      have hu : (q2 * q1).val * (q2 * q1).valᴴ = 1 := unitary_eq (q2 * q1)
      have hinv : (q2 * q1)⁻¹.val = (q2 * q1).valᴴ := by
        calc (q2 * q1)⁻¹.val = (q2 * q1)⁻¹.val * ((q2 * q1).val * (q2 * q1).valᴴ) := by rw [hu, mul_one]
          _ = ((q2 * q1)⁻¹.val * (q2 * q1).val) * (q2 * q1).valᴴ := (mul_assoc _ _ _).symm
          _ = (q2 * q1).valᴴ := by rw [hm, one_mul]
      rw [hinv, Matrix.conjTranspose_conjTranspose]
    rw [hH]
    exact (left_unitary_norm (q2 * q1) _).symm
  rw [hcomm_eq]
  have hsq := chord_relator_frob_sq_bound (K := 1) U_p (fun _ => q1 * q2 * q1⁻¹ * q2⁻¹) L
    (fun _ => hrel)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one, mul_one] at hsq
  have h2 : ‖(q1 * q2 * q1⁻¹ * q2⁻¹).val - 1‖ ^ 2 ≤
      ((L : ℝ) * Real.sqrt (2 * (N : ℝ) * ∑ p : Fin P, deficit (U_p p))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun p _ => deficit_nonneg (U_p p)))]
    linarith
  nlinarith [norm_nonneg ((q1 * q2 * q1⁻¹ * q2⁻¹).val - 1),
    show 0 ≤ (L : ℝ) * Real.sqrt (2 * (N : ℝ) * ∑ p : Fin P, deficit (U_p p)) by positivity]

end TelescopingBounds

section GradientAndIBP

variable {N : ℕ} [Fact (2 ≤ N)]

theorem wilson_axis_deriv_sq_le (X : sunLieAlgebra N) (u : SUN N) :
    (((X.val * u.val).trace.re / (N : ℝ)) ^ 2) ≤
      (2 * ‖X.val‖ ^ 2 / (N : ℝ)) * deficit u := by
  have htr0 : (X.val).trace.re = 0 := by rw [lie_trace X]; simp
  have hsub : (X.val * u.val).trace.re = (X.val * (u.val - 1)).trace.re := by
    rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re, htr0, sub_zero]
  have hcs : |(X.val * (u.val - 1)).trace.re| ≤ ‖X.val‖ * ‖u.val - 1‖ := by
    have hinner : (X.val * (u.val - 1)).trace.re = -@inner ℝ (Mat N) _ X.val (u.val - 1) := by
      change (X.val * (u.val - 1)).trace.re = -(X.valᴴ * (u.val - 1)).trace.re
      rw [lie_skew X, neg_mul, Matrix.trace_neg, Complex.neg_re, neg_neg]
    rw [hinner, abs_neg]
    exact abs_real_inner_le_norm X.val (u.val - 1)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h : 2 ≤ N := Fact.out; exact_mod_cast (by omega : 0 < N)
  rw [hsub, div_pow]
  have hsq : ((X.val * (u.val - 1)).trace.re) ^ 2 ≤ ‖X.val‖ ^ 2 * ‖u.val - 1‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [identity_deficit u] at hsq
  calc
    (X.val * (u.val - 1)).trace.re ^ 2 / (N : ℝ) ^ 2
        ≤ (‖X.val‖ ^ 2 * (2 * (N : ℝ) * (1 - normTrace u))) / (N : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hsq (sq_nonneg _)
    _ = (2 * ‖X.val‖ ^ 2 / (N : ℝ)) * deficit u := by
      unfold deficit; field_simp [hNpos.ne']

theorem wilson_grad_sq_le_potential {M P : ℕ}
    (V : Fin P → (Fin M → SUN N) → ℝ)
    (dV : Fin M → Axis N → Fin P → (Fin M → SUN N) → ℝ)
    (inc : Fin M → Finset (Fin P))
    (deg pMax : ℕ)
    (hdeg : ∀ e, (inc e).card ≤ deg)
    (hpMax : ∀ p, (Finset.univ.filter fun e : Fin M => p ∈ inc e).card ≤ pMax)
    (hzero : ∀ e a p x, p ∉ inc e → dV e a p x = 0)
    (hbound : ∀ e a p x, p ∈ inc e → (dV e a p x) ^ 2 ≤ (2 / (N : ℝ)) * V p x)
    (hV0 : ∀ p x, 0 ≤ V p x)
    (x : Fin M → SUN N) :
    ∑ e : Fin M, ∑ a : Axis N, (∑ p : Fin P, dV e a p x) ^ 2 ≤
      (2 * (deg : ℝ) * (Fintype.card (Axis N) : ℝ) * (pMax : ℝ) / (N : ℝ)) *
        (∑ p : Fin P, V p x) := by
  have hsum_e (e : Fin M) (a : Axis N) :
      (∑ p : Fin P, dV e a p x) ^ 2 ≤ (deg : ℝ) * ∑ p ∈ inc e, (2 / (N : ℝ)) * V p x := by
    have hfilt : ∑ p : Fin P, dV e a p x = ∑ p ∈ inc e, dV e a p x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp; exact hzero e a p x hp
    rw [hfilt]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (inc e) (fun _ => (1 : ℝ)) (fun p => dV e a p x)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hcard : ((inc e).card : ℝ) ≤ (deg : ℝ) := by exact_mod_cast hdeg e
    have hterm : ∑ p ∈ inc e, dV e a p x ^ 2 ≤ ∑ p ∈ inc e, (2 / (N : ℝ)) * V p x :=
      Finset.sum_le_sum fun p hp => hbound e a p x hp
    calc
      (∑ p ∈ inc e, dV e a p x) ^ 2
          ≤ ((inc e).card : ℝ) * ∑ p ∈ inc e, dV e a p x ^ 2 := hcs
      _ ≤ (deg : ℝ) * ∑ p ∈ inc e, (2 / (N : ℝ)) * V p x :=
        mul_le_mul hcard hterm (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have h1 : ∑ e : Fin M, ∑ a : Axis N, (∑ p : Fin P, dV e a p x) ^ 2 ≤
      (2 * (deg : ℝ) * (Fintype.card (Axis N) : ℝ) / (N : ℝ)) *
        ∑ e : Fin M, ∑ p ∈ inc e, V p x := by
    calc
      ∑ e : Fin M, ∑ a : Axis N, (∑ p : Fin P, dV e a p x) ^ 2
          ≤ ∑ e : Fin M, ∑ _a : Axis N, ((deg : ℝ) * ∑ p ∈ inc e, (2 / (N : ℝ)) * V p x) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun a _ => hsum_e e a
      _ = (2 * (deg : ℝ) * (Fintype.card (Axis N) : ℝ) / (N : ℝ)) *
            ∑ e : Fin M, ∑ p ∈ inc e, V p x := by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        ring
  have hswap : ∑ e : Fin M, ∑ p ∈ inc e, V p x ≤ (pMax : ℝ) * ∑ p : Fin P, V p x := by
    have heq : ∑ e : Fin M, ∑ p ∈ inc e, V p x =
        ∑ p : Fin P, ((Finset.univ.filter fun e : Fin M => p ∈ inc e).card : ℝ) * V p x := by
      calc
        ∑ e : Fin M, ∑ p ∈ inc e, V p x
            = ∑ e : Fin M, ∑ p : Fin P, if p ∈ inc e then V p x else 0 := by
          apply Finset.sum_congr rfl; intro e _; rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ p : Fin P, ∑ e : Fin M, if p ∈ inc e then V p x else 0 := Finset.sum_comm
        _ = ∑ p : Fin P, ((Finset.univ.filter fun e : Fin M => p ∈ inc e).card : ℝ) * V p x := by
          apply Finset.sum_congr rfl; intro p _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [heq, Finset.mul_sum]
    apply Finset.sum_le_sum; intro p _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpMax p) (hV0 p x)
  have hcoeff_nn : 0 ≤ 2 * (deg : ℝ) * (Fintype.card (Axis N) : ℝ) / (N : ℝ) :=
    div_nonneg (by positivity) (Nat.cast_nonneg N)
  exact h1.trans ((mul_le_mul_of_nonneg_left hswap hcoeff_nn).trans_eq (by ring))

structure SmoothIBPData (N M : ℕ) where
  g : ℝ
  hg : 0 < g
  u : (Fin M → SUN N) → ℝ
  du : Fin M → Axis N → (Fin M → SUN N) → ℝ
  d2u : Fin M → Axis N → (Fin M → SUN N) → ℝ
  V : (Fin M → SUN N) → ℝ
  dV : Fin M → Axis N → (Fin M → SUN N) → ℝ
  d2V : Fin M → Axis N → (Fin M → SUN N) → ℝ
  hu_cont : Continuous u
  hdu_cont : ∀ e a, Continuous (du e a)
  hd2u_cont : ∀ e a, Continuous (d2u e a)
  hV_cont : Continuous V
  hdV_cont : ∀ e a, Continuous (dV e a)
  hd2V_cont : ∀ e a, Continuous (d2V e a)
  hu_deriv : ∀ e a x, HasDerivAt (fun t => u (Function.update x e (axisPath N a t * x e))) (du e a x) 0
  hdu_deriv : ∀ e a x, HasDerivAt (fun t => du e a (Function.update x e (axisPath N a t * x e))) (d2u e a x) 0
  hV_deriv : ∀ e a x, HasDerivAt (fun t => V (Function.update x e (axisPath N a t * x e))) (dV e a x) 0
  hdV_deriv : ∀ e a x, HasDerivAt (fun t => dV e a (Function.update x e (axisPath N a t * x e))) (d2V e a x) 0

theorem prodHaar_axis_ibp {M : ℕ} (e : Fin M) (a : Axis N)
    {G G' : (Fin M → SUN N) → ℝ} (hG : Continuous G) (hG' : Continuous G')
    (hderiv : ∀ x, HasDerivAt (fun t => G (Function.update x e (axisPath N a t * x e))) (G' x) 0) :
    ∫ x : Fin M → SUN N, G' x ∂(Measure.pi fun _ : Fin M => sunHaar N) = 0 := by
  let μ := Measure.pi (fun _ : Fin M => sunHaar N)
  let _ : Unique {k : Fin M // k = e} := ⟨⟨⟨e, rfl⟩⟩, fun ⟨k, hk⟩ => Subtype.ext hk⟩
  have hslice_raw := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin M => sunHaar N) (fun k => k = e)
  have hslice : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M => SUN N) (fun k => k = e)) μ
      ((Measure.pi fun _ : {k : Fin M // k = e} => sunHaar N).prod
       (Measure.pi fun _ : {k : Fin M // k ≠ e} => sunHaar N)) := by
    convert hslice_raw
  let e1 : ({k : Fin M // k = e} → SUN N) ≃ᵐ SUN N :=
    MeasurableEquiv.funUnique {k : Fin M // k = e} (SUN N)
  have hmp_e1 : MeasurePreserving e1 (Measure.pi fun _ : {k : Fin M // k = e} => sunHaar N) (sunHaar N) :=
    MeasureTheory.measurePreserving_funUnique (sunHaar N) {k : Fin M // k = e}
  let Φ := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M => SUN N) (fun k => k = e)).trans
    (e1.prodCongr (MeasurableEquiv.refl _))
  have hΦ_symm : ∀ (u : SUN N) (y : {k : Fin M // k ≠ e} → SUN N) (k : Fin M),
      Φ.symm (u, y) k = if hk : k = e then u else y ⟨k, hk⟩ := by
    intro u y k
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M => SUN N) (fun k => k = e)).symm
      (e1.symm u, y) k = if hk : k = e then u else y ⟨k, hk⟩
    by_cases hk : k = e
    · simp only [hk, ↓reduceDIte, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, e1,
        MeasurableEquiv.funUnique_symm_apply]; rfl
    · simp only [hk, ↓reduceDIte, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  have hmp : MeasurePreserving Φ μ
      ((sunHaar N).prod (Measure.pi fun _ : {k : Fin M // k ≠ e} => sunHaar N)) :=
    (hmp_e1.prod (MeasurePreserving.id _)).comp hslice
  rw [← hmp.symm.integral_comp']
  have hint : Integrable (fun p : SUN N × ({k : Fin M // k ≠ e} → SUN N) => G' (Φ.symm p))
      ((sunHaar N).prod (Measure.pi fun _ : {k : Fin M // k ≠ e} => sunHaar N)) := by
    have hcont : Continuous (fun p : SUN N × ({k : Fin M // k ≠ e} → SUN N) => G' (Φ.symm p)) := by
      refine hG'.comp (continuous_pi fun k => ?_)
      have hfun : (fun p : SUN N × ({k : Fin M // k ≠ e} → SUN N) => Φ.symm p k) =
          fun p => if hk : k = e then p.1 else p.2 ⟨k, hk⟩ := funext fun p => hΦ_symm p.1 p.2 k
      rw [hfun]
      by_cases hk : k = e
      · simp only [hk, ↓reduceDIte]; exact continuous_fst
      · simp only [hk, ↓reduceDIte]; exact (continuous_apply (⟨k, hk⟩ : {i : Fin M // i ≠ e})).comp continuous_snd
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  let g_y : SUN N → ℝ := fun u => G (Φ.symm (u, y))
  let g'_y : SUN N → ℝ := fun u => G' (Φ.symm (u, y))
  have hslice_cont : Continuous (fun u : SUN N => Φ.symm (u, y)) := by
    refine continuous_pi fun k => ?_
    have hfun : (fun u : SUN N => Φ.symm (u, y) k) = fun u => if hk : k = e then u else y ⟨k, hk⟩ :=
      funext fun u => hΦ_symm u y k
    rw [hfun]
    by_cases hk : k = e
    · simp only [hk, ↓reduceDIte]; exact continuous_id
    · simp only [hk, ↓reduceDIte]; exact continuous_const
  have hg_cont : Continuous g_y := hG.comp hslice_cont
  have hg'_cont : Continuous g'_y := hG'.comp hslice_cont
  have hdy : ∀ u : SUN N, HasDerivAt (fun t => g_y (axisPath N a t * u)) (g'_y u) 0 := by
    intro u
    have heq : (fun t => g_y (axisPath N a t * u)) =
        (fun t => G (Function.update (Φ.symm (u, y)) e (axisPath N a t * (Φ.symm (u, y)) e))) := by
      funext t
      dsimp only [g_y]
      congr 1; funext k
      rw [hΦ_symm]
      by_cases hk : k = e
      · subst hk; simp [hΦ_symm]
      · simp [hk, hΦ_symm]
    rw [heq]
    exact hderiv (Φ.symm (u, y))
  exact sunHaar_left_ibp a hg_cont hg'_cont hdy

theorem energy_sq_ibp_identity {M : ℕ} (D : SmoothIBPData N M) :
    let μ := Measure.pi (fun _ : Fin M => sunHaar N)
    let Ku := fun x => -∑ e : Fin M, ∑ a : Axis N, D.d2u e a x
    let KV := fun x => -∑ e : Fin M, ∑ a : Axis N, D.d2V e a x
    let w2 := fun x => D.g⁻¹ ^ 2 * D.V x
    let Hu := fun x => D.g ^ 2 * Ku x + w2 x * D.u x
    ∫ x, (Hu x) ^ 2 ∂μ =
      ∫ x, (D.g ^ 2 * Ku x) ^ 2 ∂μ +
      ∫ x, (w2 x * D.u x) ^ 2 ∂μ +
      2 * ∫ x, w2 x * (∑ e : Fin M, ∑ a : Axis N, (D.g * D.du e a x) ^ 2) ∂μ +
      ∫ x, KV x * (D.u x) ^ 2 ∂μ := by
  intro μ Ku KV w2 Hu
  have hcont_Ku : Continuous Ku :=
    (continuous_finset_sum _ fun e _ => continuous_finset_sum _ fun a _ => D.hd2u_cont e a).neg
  have hcont_KV : Continuous KV :=
    (continuous_finset_sum _ fun e _ => continuous_finset_sum _ fun a _ => D.hd2V_cont e a).neg
  have hcont_w2 : Continuous w2 := continuous_const.mul D.hV_cont
  have hcont_Hu : Continuous Hu :=
    (continuous_const.mul hcont_Ku).add (hcont_w2.mul D.hu_cont)
  have hint_c : ∀ f : (Fin M → SUN N) → ℝ, Continuous f → Integrable f μ := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp : ∫ x, (Hu x) ^ 2 ∂μ =
      ∫ x, (D.g ^ 2 * Ku x) ^ 2 ∂μ + ∫ x, (w2 x * D.u x) ^ 2 ∂μ +
      2 * ∫ x, (D.g ^ 2 * Ku x) * (w2 x * D.u x) ∂μ := by
    have hpt : ∀ x, (Hu x) ^ 2 = (D.g ^ 2 * Ku x) ^ 2 + (w2 x * D.u x) ^ 2 +
        2 * ((D.g ^ 2 * Ku x) * (w2 x * D.u x)) := fun x => by dsimp [Hu]; ring
    simp_rw [hpt]
    have hi1 : Integrable (fun x => (D.g ^ 2 * Ku x) ^ 2) μ :=
      hint_c _ ((continuous_const.mul hcont_Ku).pow 2)
    have hi2 : Integrable (fun x => (w2 x * D.u x) ^ 2) μ :=
      hint_c _ ((hcont_w2.mul D.hu_cont).pow 2)
    have hi12 : Integrable (fun x => (D.g ^ 2 * Ku x) ^ 2 + (w2 x * D.u x) ^ 2) μ := hi1.add hi2
    have hi3 : Integrable (fun x => 2 * (D.g ^ 2 * Ku x * (w2 x * D.u x))) μ :=
      hint_c _ (continuous_const.mul ((continuous_const.mul hcont_Ku).mul (hcont_w2.mul D.hu_cont)))
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul]
  rw [hexp]
  suffices hcross : 2 * ∫ x, (D.g ^ 2 * Ku x) * (w2 x * D.u x) ∂μ =
      2 * ∫ x, w2 x * (∑ e : Fin M, ∑ a : Axis N, (D.g * D.du e a x) ^ 2) ∂μ +
      ∫ x, KV x * (D.u x) ^ 2 ∂μ by linarith
  have haxis (e : Fin M) (a : Axis N) :
      ∫ x, (-D.d2u e a x) * (D.V x * D.u x) ∂μ =
      ∫ x, D.V x * (D.du e a x) ^ 2 ∂μ + (1 / 2) * ∫ x, (-D.d2V e a x) * (D.u x) ^ 2 ∂μ := by
    have h0 (x : Fin M → SUN N) : Function.update x e (axisPath N a 0 * x e) = x := by
      simp [axisPath, lieFlow_zero]
    have hibp1 : ∫ x, (D.d2u e a x * (D.V x * D.u x) +
        D.du e a x * (D.dV e a x * D.u x + D.V x * D.du e a x)) ∂μ = 0 := by
      refine prodHaar_axis_ibp e a
        ((D.hdu_cont e a).mul (D.hV_cont.mul D.hu_cont))
        (((D.hd2u_cont e a).mul (D.hV_cont.mul D.hu_cont)).add
          ((D.hdu_cont e a).mul (((D.hdV_cont e a).mul D.hu_cont).add (D.hV_cont.mul (D.hdu_cont e a)))))
        fun x => ?_
      have hd := (D.hdu_deriv e a x).mul ((D.hV_deriv e a x).mul (D.hu_deriv e a x))
      refine hd.congr_deriv ?_
      dsimp only [Pi.mul_apply]
      rw [h0 x]
    have hibp2 : ∫ x, (D.d2V e a x * (D.u x) ^ 2 +
        D.dV e a x * (2 * D.u x * D.du e a x)) ∂μ = 0 := by
      refine prodHaar_axis_ibp e a
        ((D.hdV_cont e a).mul (D.hu_cont.pow 2))
        (((D.hd2V_cont e a).mul (D.hu_cont.pow 2)).add
          ((D.hdV_cont e a).mul ((continuous_const.mul D.hu_cont).mul (D.hdu_cont e a))))
        fun x => ?_
      have hsq : HasDerivAt (fun t => (D.u (Function.update x e (axisPath N a t * x e))) ^ 2)
          (2 * D.u x * D.du e a x) 0 := by
        have hd := (D.hu_deriv e a x).pow 2
        refine hd.congr_deriv ?_
        rw [h0 x]; ring
      have hd := (D.hdV_deriv e a x).mul hsq
      refine hd.congr_deriv ?_
      rw [h0 x]
    have hcomb : ∀ x, (-D.d2u e a x) * (D.V x * D.u x) =
        D.V x * (D.du e a x) ^ 2 + (1 / 2) * ((-D.d2V e a x) * (D.u x) ^ 2) -
        (D.d2u e a x * (D.V x * D.u x) + D.du e a x * (D.dV e a x * D.u x + D.V x * D.du e a x)) +
        (1 / 2) * (D.d2V e a x * (D.u x) ^ 2 + D.dV e a x * (2 * D.u x * D.du e a x)) := by
      intro x; ring
    simp_rw [hcomb]
    have h1 : Integrable (fun x => D.V x * D.du e a x ^ 2) μ :=
      hint_c _ (D.hV_cont.mul ((D.hdu_cont e a).pow 2))
    have h2 : Integrable (fun x => 1 / 2 * (-D.d2V e a x * D.u x ^ 2)) μ :=
      hint_c _ (continuous_const.mul ((D.hd2V_cont e a).neg.mul (D.hu_cont.pow 2)))
    have h12 : Integrable (fun x => D.V x * D.du e a x ^ 2 + 1 / 2 * (-D.d2V e a x * D.u x ^ 2)) μ :=
      h1.add h2
    have h3 : Integrable (fun x => D.d2u e a x * (D.V x * D.u x) +
        D.du e a x * (D.dV e a x * D.u x + D.V x * D.du e a x)) μ :=
      hint_c _ (((D.hd2u_cont e a).mul (D.hV_cont.mul D.hu_cont)).add
        ((D.hdu_cont e a).mul (((D.hdV_cont e a).mul D.hu_cont).add (D.hV_cont.mul (D.hdu_cont e a)))))
    have h123 : Integrable (fun x => D.V x * D.du e a x ^ 2 + 1 / 2 * (-D.d2V e a x * D.u x ^ 2) -
        (D.d2u e a x * (D.V x * D.u x) + D.du e a x * (D.dV e a x * D.u x + D.V x * D.du e a x))) μ :=
      h12.sub h3
    have h4 : Integrable (fun x => 1 / 2 * (D.d2V e a x * D.u x ^ 2 +
        D.dV e a x * (2 * D.u x * D.du e a x))) μ :=
      hint_c _ (continuous_const.mul (((D.hd2V_cont e a).mul (D.hu_cont.pow 2)).add
        ((D.hdV_cont e a).mul ((continuous_const.mul D.hu_cont).mul (D.hdu_cont e a)))))
    rw [integral_add h123 h4, integral_sub h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, hibp1, hibp2]
    ring
  have hgg : D.g ^ 2 * D.g⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ D.hg.ne', one_pow]
  have hlhs : ∫ x, (D.g ^ 2 * Ku x) * (w2 x * D.u x) ∂μ =
      ∑ e : Fin M, ∑ a : Axis N, ∫ x, (-D.d2u e a x) * (D.V x * D.u x) ∂μ := by
    have hpt : ∀ x, (D.g ^ 2 * Ku x) * (w2 x * D.u x) =
        ∑ e : Fin M, ∑ a : Axis N, (-D.d2u e a x) * (D.V x * D.u x) := by
      intro x
      dsimp [Ku, w2]
      rw [show D.g ^ 2 * (-∑ e : Fin M, ∑ a : Axis N, D.d2u e a x) * (D.g⁻¹ ^ 2 * D.V x * D.u x) =
        (D.g ^ 2 * D.g⁻¹ ^ 2) * (-(∑ e : Fin M, ∑ a : Axis N, D.d2u e a x)) * (D.V x * D.u x) by ring,
        hgg, one_mul, ← Finset.sum_neg_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro e _
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    simp_rw [hpt]
    have hi_a (e : Fin M) (a : Axis N) : Integrable (fun x => -D.d2u e a x * (D.V x * D.u x)) μ :=
      hint_c _ ((D.hd2u_cont e a).neg.mul (D.hV_cont.mul D.hu_cont))
    have hi_e (e : Fin M) : Integrable (fun x => ∑ a : Axis N, -D.d2u e a x * (D.V x * D.u x)) μ :=
      integrable_finset_sum _ fun a _ => hi_a e a
    rw [integral_finset_sum _ fun e _ => hi_e e]
    apply Finset.sum_congr rfl; intro e _
    exact integral_finset_sum _ fun a _ => hi_a e a
  have hrhs1 : ∫ x, w2 x * (∑ e : Fin M, ∑ a : Axis N, (D.g * D.du e a x) ^ 2) ∂μ =
      ∑ e : Fin M, ∑ a : Axis N, ∫ x, D.V x * (D.du e a x) ^ 2 ∂μ := by
    have hpt : ∀ x, w2 x * (∑ e : Fin M, ∑ a : Axis N, (D.g * D.du e a x) ^ 2) =
        ∑ e : Fin M, ∑ a : Axis N, D.V x * (D.du e a x) ^ 2 := by
      intro x
      dsimp [w2]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      calc
        D.g⁻¹ ^ 2 * D.V x * (D.g * D.du e a x) ^ 2
            = (D.g ^ 2 * D.g⁻¹ ^ 2) * (D.V x * D.du e a x ^ 2) := by ring
        _ = D.V x * D.du e a x ^ 2 := by rw [hgg, one_mul]
    simp_rw [hpt]
    have hi_a (e : Fin M) (a : Axis N) : Integrable (fun x => D.V x * D.du e a x ^ 2) μ :=
      hint_c _ (D.hV_cont.mul ((D.hdu_cont e a).pow 2))
    have hi_e (e : Fin M) : Integrable (fun x => ∑ a : Axis N, D.V x * D.du e a x ^ 2) μ :=
      integrable_finset_sum _ fun a _ => hi_a e a
    rw [integral_finset_sum _ fun e _ => hi_e e]
    apply Finset.sum_congr rfl; intro e _
    exact integral_finset_sum _ fun a _ => hi_a e a
  have hrhs2 : ∫ x, KV x * (D.u x) ^ 2 ∂μ =
      ∑ e : Fin M, ∑ a : Axis N, ∫ x, (-D.d2V e a x) * (D.u x) ^ 2 ∂μ := by
    have hpt : ∀ x, KV x * (D.u x) ^ 2 =
        ∑ e : Fin M, ∑ a : Axis N, (-D.d2V e a x) * (D.u x) ^ 2 := by
      intro x
      dsimp [KV]
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro e _
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    simp_rw [hpt]
    have hi_a (e : Fin M) (a : Axis N) : Integrable (fun x => -D.d2V e a x * D.u x ^ 2) μ :=
      hint_c _ ((D.hd2V_cont e a).neg.mul (D.hu_cont.pow 2))
    have hi_e (e : Fin M) : Integrable (fun x => ∑ a : Axis N, -D.d2V e a x * D.u x ^ 2) μ :=
      integrable_finset_sum _ fun a _ => hi_a e a
    rw [integral_finset_sum _ fun e _ => hi_e e]
    apply Finset.sum_congr rfl; intro e _
    exact integral_finset_sum _ fun a _ => hi_a e a
  rw [hlhs, hrhs1, hrhs2]
  simp_rw [haxis, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem curvature_cutoff_tail_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w u χ : α → ℝ) (R : ℝ) (hR : 0 < R)
    (_hw : ∀ x, 0 ≤ w x)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hsupp : ∀ x, w x ≤ R → χ x = 1)
    (hint_w4 : Integrable (fun x => (w x) ^ 4 * (u x) ^ 2) μ)
    (_hint_u2 : Integrable (fun x => (u x) ^ 2) μ)
    (_hint_w2u2 : Integrable (fun x => (w x) ^ 2 * (u x) ^ 2) μ)
    (hχ_meas : Measurable χ) (hw_meas : Measurable w) (hu_meas : Measurable u) :
    ∫ x, ((1 - χ x) * u x) ^ 2 ∂μ ≤ (1 / R ^ 4) * ∫ x, (w x) ^ 4 * (u x) ^ 2 ∂μ ∧
    ∫ x, (w x) ^ 2 * ((1 - χ x) * u x) ^ 2 ∂μ ≤ (1 / R ^ 2) * ∫ x, (w x) ^ 4 * (u x) ^ 2 ∂μ := by
  have h1m_sq : ∀ x, ((1 - χ x) * u x) ^ 2 ≤ (1 / R ^ 4) * ((w x) ^ 4 * (u x) ^ 2) := by
    intro x
    by_cases hwx : w x ≤ R
    · rw [hsupp x hwx]; simp; positivity
    · have hgt : R < w x := not_le.mp hwx
      have h1 : (1 - χ x) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ 1 - χ x := by linarith [hχ1 x]
        have hle : 1 - χ x ≤ 1 := by linarith [hχ0 x]
        nlinarith
      have hR4 : R ^ 4 ≤ (w x) ^ 4 := pow_le_pow_left₀ hR.le hgt.le 4
      have hfrac : 1 ≤ (1 / R ^ 4) * (w x) ^ 4 := by
        rw [one_div, inv_mul_eq_div, one_le_div (pow_pos hR 4)]; exact hR4
      calc
        ((1 - χ x) * u x) ^ 2 = (1 - χ x) ^ 2 * (u x) ^ 2 := mul_pow _ _ 2
        _ ≤ 1 * (u x) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ ((1 / R ^ 4) * (w x) ^ 4) * (u x) ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
        _ = (1 / R ^ 4) * ((w x) ^ 4 * (u x) ^ 2) := by ring
  have h2m_sq : ∀ x, (w x) ^ 2 * ((1 - χ x) * u x) ^ 2 ≤ (1 / R ^ 2) * ((w x) ^ 4 * (u x) ^ 2) := by
    intro x
    by_cases hwx : w x ≤ R
    · rw [hsupp x hwx]; simp; positivity
    · have hgt : R < w x := not_le.mp hwx
      have h1 : (1 - χ x) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ 1 - χ x := by linarith [hχ1 x]
        have hle : 1 - χ x ≤ 1 := by linarith [hχ0 x]
        nlinarith
      have hR2 : R ^ 2 ≤ (w x) ^ 2 := pow_le_pow_left₀ hR.le hgt.le 2
      have hfrac : 1 ≤ (1 / R ^ 2) * (w x) ^ 2 := by
        rw [one_div, inv_mul_eq_div, one_le_div (sq_pos_of_pos hR)]; exact hR2
      calc
        (w x) ^ 2 * ((1 - χ x) * u x) ^ 2 = (1 - χ x) ^ 2 * ((w x) ^ 2 * (u x) ^ 2) := by ring
        _ ≤ 1 * ((w x) ^ 2 * (u x) ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ ((1 / R ^ 2) * (w x) ^ 2) * ((w x) ^ 2 * (u x) ^ 2) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = (1 / R ^ 2) * ((w x) ^ 4 * (u x) ^ 2) := by ring
  have hint1 : Integrable (fun x => ((1 - χ x) * u x) ^ 2) μ := by
    refine Integrable.mono' (hint_w4.const_mul (1 / R ^ 4))
      ((((measurable_const.sub hχ_meas).mul hu_meas).pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h1m_sq x
  have hint2 : Integrable (fun x => (w x) ^ 2 * ((1 - χ x) * u x) ^ 2) μ := by
    refine Integrable.mono' (hint_w4.const_mul (1 / R ^ 2))
      (((hw_meas.pow_const 2).mul (((measurable_const.sub hχ_meas).mul hu_meas).pow_const 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact h2m_sq x
  exact ⟨(integral_mono hint1 (hint_w4.const_mul _) h1m_sq).trans_eq (integral_const_mul _ _),
         (integral_mono hint2 (hint_w4.const_mul _) h2m_sq).trans_eq (integral_const_mul _ _)⟩

end GradientAndIBP

section PeriodicCoveringAndPartition

theorem simultaneous_sun_diagonalize {N k : ℕ} (hN : 1 ≤ N)
    (V : Fin k → SUN N)
    (hcomm : ∀ a b : Fin k, (V a).val * (V b).val = (V b).val * (V a).val) :
    ∃ (Q : SUN N) (lam : Fin k → Fin N → ℂ),
      (∀ a i, ‖lam a i‖ = 1) ∧
      (∀ a, ∏ i : Fin N, lam a i = 1) ∧
      (∀ a, (V a).val = Q.val * Matrix.diagonal (lam a) * Q.valᴴ) := by
  classical
  let H : (Fin k × Bool) → Matrix (Fin N) (Fin N) ℂ := fun p =>
    if p.2 then (-Complex.I / 2 : ℂ) • ((V p.1).val - (V p.1).valᴴ)
    else ((1 / 2 : ℝ) : ℂ) • ((V p.1).val + (V p.1).valᴴ)
  have hH_herm (p : Fin k × Bool) : (H p).IsHermitian := by
    change (H p)ᴴ = H p
    cases hp : p.2
    · dsimp [H]; rw [hp]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
      congr 1
    · dsimp [H]; rw [hp]; simp only [↓reduceIte]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
      rw [show star (-Complex.I / 2 : ℂ) = Complex.I / 2 by simp]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
  have hV_star_comm (a b : Fin k) : (V a).valᴴ * (V b).val = (V b).val * (V a).valᴴ := by
    have hUa1 : (V a).val * (V a).valᴴ = 1 := unitary_eq (V a)
    have hUa2 : (V a).valᴴ * (V a).val = 1 := Matrix.mem_unitaryGroup_iff'.mp (V a).property.1
    calc
      (V a).valᴴ * (V b).val = (V a).valᴴ * (V b).val * ((V a).val * (V a).valᴴ) := by rw [hUa1, mul_one]
      _ = (V a).valᴴ * ((V b).val * (V a).val) * (V a).valᴴ := by simp only [mul_assoc]
      _ = (V a).valᴴ * ((V a).val * (V b).val) * (V a).valᴴ := by rw [hcomm b a]
      _ = ((V a).valᴴ * (V a).val) * (V b).val * (V a).valᴴ := by simp only [mul_assoc]
      _ = (V b).val * (V a).valᴴ := by rw [hUa2, one_mul]
  have hV_star_star_comm (a b : Fin k) : (V a).valᴴ * (V b).valᴴ = (V b).valᴴ * (V a).valᴴ := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hcomm b a]
  have hH_comm (p q : Fin k × Bool) : Commute (H p) (H q) := by
    dsimp [Commute, SemiconjBy, H]
    cases p.2 <;> cases q.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_comm]
      congr 2
      simp only [add_mul, mul_add, sub_mul, mul_sub, hcomm p.1 q.1, hV_star_comm p.1 q.1,
        (hV_star_comm q.1 p.1).symm, hV_star_star_comm p.1 q.1]
      abel
  let T : (Fin k × Bool) → Module.End ℂ (EuclideanSpace ℂ (Fin N)) :=
    fun p => Matrix.toEuclideanLin (H p)
  have hT_sym (p : Fin k × Bool) : (T p).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (hH_herm p)
  have hT_comm : Pairwise (Function.onFun Commute T) := by
    intro p q _
    dsimp [Function.onFun, T, Commute, SemiconjBy]
    ext v i
    have h1 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (M *ᵥ v.ofLp) i) (hH_comm p q).eq
    simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using h1
  let S : ((Fin k × Bool) → ℂ) → Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
    fun χ => ⨅ p, Module.End.eigenspace (T p) (χ p)
  have hdecomp : DirectSum.IsInternal S :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hT_sym hT_comm
  have horth := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT_sym
  let b0 := hdecomp.collectedBasis (fun χ => (stdOrthonormalBasis ℂ (S χ)).toBasis)
  have _ : Finite (Σ χ : (Fin k × Bool) → ℂ, Fin (Module.finrank ℂ (S χ))) :=
    Module.Finite.finite_basis b0
  let _ : Fintype (Σ χ : (Fin k × Bool) → ℂ, Fin (Module.finrank ℂ (S χ))) := Fintype.ofFinite _
  have hb0_orth : Orthonormal ℂ b0 := by
    simpa [b0] using horth.orthonormal_sigma_orthonormal
      (show ∀ χ, Orthonormal ℂ (stdOrthonormalBasis ℂ (S χ)).toBasis by
        intro χ; simp)
  let σ : Fin N ≃ (Σ χ : (Fin k × Bool) → ℂ, Fin (Module.finrank ℂ (S χ))) :=
    Fintype.equivOfCardEq (by
      have h1 := Module.finrank_eq_card_basis b0
      simp only [finrank_euclideanSpace_fin] at h1
      rw [Fintype.card_fin]
      exact h1)
  let ob : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
    (b0.reindex σ.symm).toOrthonormalBasis (by
      have : ⇑(b0.reindex σ.symm) = b0 ∘ σ := by funext i; simp [Module.Basis.reindex_apply]
      rw [this]; exact hb0_orth.comp σ σ.injective)
  let Qu : Matrix.unitaryGroup (Fin N) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin N) ℂ).toBasis.toMatrix ob.toBasis,
      (EuclideanSpace.basisFun (Fin N) ℂ).toMatrix_orthonormalBasis_mem_unitary ob⟩
  let detQ := Qu.val.det
  have hdetQ_norm : ‖detQ‖ = 1 := by
    have h1 : detQ * star detQ = 1 := by
      dsimp [detQ]
      rw [← Complex.star_def, ← Matrix.det_conjTranspose, ← Matrix.det_mul,
        ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp Qu.property, Matrix.det_one]
    have h2 := congrArg Complex.re h1
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at h2
    nlinarith [norm_nonneg detQ]
  let θ := Complex.arg detQ
  let ω : ℂ := Complex.exp ((-(θ / (N : ℝ)) : ℝ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hdetQ_eq : detQ = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I detQ
    rw [hdetQ_norm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hω_pow : ω ^ N = detQ⁻¹ := by
    dsimp [ω]
    rw [← Complex.exp_natCast_mul, hdetQ_eq, ← Complex.exp_neg]
    congr 1
    have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    push_cast; field_simp [hN_ne]
  let Q : SUN N := ⟨ω • Qu.val, ⟨Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.star_def, Complex.mul_conj', hω_norm, Complex.ofReal_one, one_pow,
      one_smul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp Qu.property]), by
    change (ω • Qu.val).det = 1
    rw [Matrix.det_smul, Fintype.card_fin, hω_pow, inv_mul_cancel₀ (by
      intro h; rw [h, norm_zero] at hdetQ_norm; norm_num at hdetQ_norm)]⟩⟩
  let lam : Fin k → Fin N → ℂ := fun a j => (σ j).1 (a, false) + Complex.I * (σ j).1 (a, true)
  have hob_mem (j : Fin N) : ob j ∈ S (σ j).1 := by
    have h1 : ob j = b0 (σ j) := by
      simp [ob, Module.Basis.coe_toOrthonormalBasis, Module.Basis.reindex_apply]
    rw [h1]
    simp only [b0, DirectSum.IsInternal.collectedBasis_coe]
    exact ((stdOrthonormalBasis ℂ (S (σ j).1)) (σ j).2).property
  have hV_eig (a : Fin k) (j : Fin N) : (V a).val *ᵥ (ob j).ofLp = lam a j • (ob j).ofLp := by
    have hmem := (Submodule.mem_iInf _).mp (hob_mem j)
    have he1 : T (a, false) (ob j) = (σ j).1 (a, false) • ob j :=
      Module.End.mem_eigenspace_iff.mp (hmem (a, false))
    have he2 : T (a, true) (ob j) = (σ j).1 (a, true) • ob j :=
      Module.End.mem_eigenspace_iff.mp (hmem (a, true))
    have hm1 : H (a, false) *ᵥ (ob j).ofLp = (σ j).1 (a, false) • (ob j).ofLp := by
      simpa [T, Matrix.toLpLin_apply] using congrArg WithLp.ofLp he1
    have hm2 : H (a, true) *ᵥ (ob j).ofLp = (σ j).1 (a, true) • (ob j).ofLp := by
      simpa [T, Matrix.toLpLin_apply] using congrArg WithLp.ofLp he2
    have hV_eq : (V a).val = H (a, false) + Complex.I • H (a, true) := by
      ext i l
      simp only [H, Bool.false_eq_true, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul]
      have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
        have : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination -(1 / 2 : ℂ) * this
      have hcast : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
      rw [hcast, ← mul_assoc, hI]; ring
    rw [hV_eq, Matrix.add_mulVec, Matrix.smul_mulVec, hm1, hm2]
    ext i; simp [lam, add_mul, mul_assoc]
  have hQu_col (j : Fin N) : Qu.val *ᵥ Pi.single j (1 : ℂ) = (ob j).ofLp := by
    ext i; simp [Qu, Matrix.mulVec_single, Module.Basis.toMatrix_apply]
  have hVQu (a : Fin k) : (V a).val * Qu.val = Qu.val * Matrix.diagonal (lam a) := by
    ext i j
    have h1 := congrArg (fun v : Fin N → ℂ => v i) (by
      calc
        ((V a).val * Qu.val) *ᵥ Pi.single j (1 : ℂ) = (V a).val *ᵥ (Qu.val *ᵥ Pi.single j 1) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        _ = (V a).val *ᵥ (ob j).ofLp := by rw [hQu_col j]
        _ = lam a j • (ob j).ofLp := hV_eig a j
        _ = lam a j • (Qu.val *ᵥ Pi.single j 1) := by rw [hQu_col j]
        _ = Qu.val *ᵥ (lam a j • Pi.single j 1) := (Matrix.mulVec_smul _ _ _).symm
        _ = Qu.val *ᵥ (Matrix.diagonal (lam a) *ᵥ Pi.single j 1) := by
          congr 1; ext m; by_cases hm : m = j <;> simp [Matrix.mulVec_diagonal, hm]
        _ = (Qu.val * Matrix.diagonal (lam a)) *ᵥ Pi.single j 1 := Matrix.mulVec_mulVec _ _ _)
    simpa [Matrix.mulVec_single] using h1
  have hdiag (a : Fin k) : (V a).val = Q.val * Matrix.diagonal (lam a) * Q.valᴴ := by
    have hQu1 : Qu.val * Qu.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp Qu.property
    have h1 : (V a).val = Qu.val * Matrix.diagonal (lam a) * Qu.valᴴ := by
      calc (V a).val = (V a).val * (Qu.val * Qu.valᴴ) := by rw [hQu1, mul_one]
        _ = ((V a).val * Qu.val) * Qu.valᴴ := (mul_assoc _ _ _).symm
        _ = Qu.val * Matrix.diagonal (lam a) * Qu.valᴴ := by rw [hVQu a]
    rw [h1]
    change Qu.val * Matrix.diagonal (lam a) * Qu.valᴴ =
      (ω • Qu.val) * Matrix.diagonal (lam a) * (ω • Qu.val)ᴴ
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, Complex.star_def, mul_comm, Complex.mul_conj', hω_norm, Complex.ofReal_one,
      one_pow, one_smul]
  refine ⟨Q, lam, ?_, ?_, hdiag⟩
  · intro a j
    have hU : (Matrix.diagonal (lam a)) * (Matrix.diagonal (lam a))ᴴ = 1 := by
      have hQ1 : Q.val * Q.valᴴ = 1 := unitary_eq Q
      have hQ2 : Q.valᴴ * Q.val = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.property.1
      have hVa : (V a).val * (V a).valᴴ = 1 := unitary_eq (V a)
      calc
        Matrix.diagonal (lam a) * (Matrix.diagonal (lam a))ᴴ
            = Q.valᴴ * (Q.val * Matrix.diagonal (lam a) * Q.valᴴ) *
              (Q.val * (Matrix.diagonal (lam a))ᴴ * Q.valᴴ) * Q.val := by
          simp only [mul_assoc]
          rw [← mul_assoc Q.valᴴ Q.val, hQ2, one_mul, ← mul_assoc Q.valᴴ Q.val, hQ2, one_mul,
            mul_one]
        _ = Q.valᴴ * ((V a).val * (V a).valᴴ) * Q.val := by
          rw [hdiag a, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]; simp only [mul_assoc]
        _ = 1 := by rw [hVa, mul_one, hQ2]
    have hjj := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (M j j).re) hU
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, Pi.star_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.one_re] at hjj
    nlinarith [norm_nonneg (lam a j)]
  · intro a
    have hdet := determinant_eq (V a)
    rw [hdiag a, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_conjTranspose, determinant_eq Q, star_one, one_mul, mul_one] at hdet
    exact hdet

theorem periodic_orbit_covering_count (N : ℕ) (hN : 2 ≤ N)
    (g h C_T C_B C_Y : ℝ) (hg0 : 0 < g) (_hg1 : g ≤ 1) (hh0 : 0 < h)
    (hCT : 0 ≤ C_T) (hCB : 0 ≤ C_B) (_hCY : 0 ≤ C_Y)
    (nT nB nY : ℕ)
    (hnT : (nT : ℝ) ≤ C_T * g ^ (-(3 * (N - 1) : ℝ) / 2))
    (hnB : (nB : ℝ) ≤ C_B * (1 / (Real.sqrt g * h)) ^ (3 * (N ^ 2 - 1)))
    (hnY : (nY : ℝ) ≤ C_Y) :
    let d : ℕ := N ^ 2 - 1
    let r : ℕ := N - 1
    ((nT * nB * nY : ℕ) : ℝ) ≤
      (C_T * C_B * C_Y * h ^ (-(3 * (d : ℝ)))) * g ^ (-(3 * ((d + r : ℕ) : ℝ) / 2)) := by
  intro d r
  have hr_cast : (r : ℝ) = (N : ℝ) - 1 := by
    dsimp [r]; rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hnT' : (nT : ℝ) ≤ C_T * g ^ (-(3 * (r : ℝ)) / 2) := by
    simpa only [hr_cast] using hnT
  have hg_rpow : (1 / (Real.sqrt g * h)) ^ (3 * d) =
      h ^ (-(3 * (d : ℝ))) * g ^ (-(3 * (d : ℝ) / 2)) := by
    have h1 : (1 / (Real.sqrt g * h)) ^ (3 * d) =
        (Real.sqrt g)⁻¹ ^ (3 * d) * h⁻¹ ^ (3 * d) := by
      rw [one_div, mul_inv, mul_pow]
    rw [h1]
    have hsq : (Real.sqrt g)⁻¹ ^ (3 * d) = g ^ (-(3 * (d : ℝ) / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hg0.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hg0.le]
      congr 1; push_cast; ring
    have hh : h⁻¹ ^ (3 * d) = h ^ (-(3 * (d : ℝ))) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hh0.le]
      congr 1; push_cast; ring
    rw [hsq, hh, mul_comm]
  have hprod : ((nT * nB * nY : ℕ) : ℝ) ≤
      (C_T * g ^ (-(3 * (r : ℝ)) / 2)) *
      (C_B * (h ^ (-(3 * (d : ℝ))) * g ^ (-(3 * (d : ℝ) / 2)))) * C_Y := by
    push_cast
    rw [hg_rpow] at hnB
    have h1 : 0 ≤ C_T * g ^ (-(3 * (r : ℝ)) / 2) := by positivity
    have h2 : 0 ≤ C_B * (h ^ (-(3 * (d : ℝ))) * g ^ (-(3 * (d : ℝ) / 2))) := by positivity
    have hmul1 : (nT : ℝ) * (nB : ℝ) ≤
        (C_T * g ^ (-(3 * (r : ℝ)) / 2)) *
        (C_B * (h ^ (-(3 * (d : ℝ))) * g ^ (-(3 * (d : ℝ) / 2)))) :=
      mul_le_mul hnT' hnB (Nat.cast_nonneg _) h1
    exact mul_le_mul hmul1 hnY (Nat.cast_nonneg _) (mul_nonneg h1 h2)
  have hexp : g ^ (-(3 * (r : ℝ)) / 2) * g ^ (-(3 * (d : ℝ) / 2)) =
      g ^ (-(3 * ((d + r : ℕ) : ℝ) / 2)) := by
    rw [← Real.rpow_add hg0]
    congr 1; push_cast; ring
  calc
    ((nT * nB * nY : ℕ) : ℝ)
        ≤ (C_T * g ^ (-(3 * (r : ℝ)) / 2)) *
          (C_B * (h ^ (-(3 * (d : ℝ))) * g ^ (-(3 * (d : ℝ) / 2)))) * C_Y := hprod
    _ = (C_T * C_B * C_Y * h ^ (-(3 * (d : ℝ)))) *
          (g ^ (-(3 * (r : ℝ)) / 2) * g ^ (-(3 * (d : ℝ) / 2))) := by ring
    _ = (C_T * C_B * C_Y * h ^ (-(3 * (d : ℝ)))) * g ^ (-(3 * ((d + r : ℕ) : ℝ) / 2)) := by
      rw [hexp]

theorem orbit_partition_denominator_bounds {X : Type*} {J : ℕ}
    (S : X → ℝ) (active : Set X) (b : Fin J → ℝ) (ψ : Fin J → X → ℝ)
    (C_dup : ℝ) (M_ov : ℕ)
    (hC_dup : 0 ≤ C_dup)
    (hS : ∀ x, S x = ∑ j : Fin J, b j * ψ j x)
    (hb : ∀ j, 0 < b j)
    (hψ_nn : ∀ j x, 0 ≤ ψ j x)
    (hψ_ub : ∀ j x, b j * ψ j x ≤ C_dup)
    (hov : ∀ x, (Finset.univ.filter fun j : Fin J => ψ j x ≠ 0).card ≤ M_ov)
    (hcov : ∀ x ∈ active, ∃ j : Fin J, 1 ≤ b j * ψ j x) :
    (∀ x, 0 ≤ S x) ∧
    (∀ x, S x ≤ (M_ov : ℝ) * C_dup) ∧
    (∀ x ∈ active, 1 ≤ S x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hS x]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hb j).le (hψ_nn j x)
  · intro x
    rw [hS x]
    let supp := Finset.univ.filter fun j : Fin J => ψ j x ≠ 0
    have hfilt : ∑ j : Fin J, b j * ψ j x = ∑ j ∈ supp, b j * ψ j x := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      have h0 : ψ j x = 0 := by
        by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [h0, mul_zero]
    rw [hfilt]
    calc
      ∑ j ∈ supp, b j * ψ j x ≤ ∑ _j ∈ supp, C_dup := Finset.sum_le_sum fun j _ => hψ_ub j x
      _ = (supp.card : ℝ) * C_dup := by simp
      _ ≤ (M_ov : ℝ) * C_dup := mul_le_mul_of_nonneg_right (by exact_mod_cast hov x) hC_dup
  · intro x hx
    obtain ⟨j, hj⟩ := hcov x hx
    rw [hS x]
    exact hj.trans (Finset.single_le_sum
      (fun k _ => mul_nonneg (hb k).le (hψ_nn k x)) (Finset.mem_univ j))

theorem orbit_weighted_form_approx {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {J : ℕ} (f : α → ℝ) (p : Fin J → α → ℝ) (θ : Fin J → α → ℝ)
    (hθ_nn : ∀ j x, 0 ≤ θ j x)
    (hθ_sum : ∀ x, f x ≠ 0 → ∑ j : Fin J, θ j x = 1)
    (hθ_le : ∀ x, ∑ j : Fin J, θ j x ≤ 1)
    (hInt : ∀ j, Integrable (fun x => θ j x * (f x - p j x) ^ 2) μ)
    (hInt_err : Integrable (fun x => (f x - ∑ j : Fin J, θ j x * p j x) ^ 2) μ) :
    ∫ x, (f x - ∑ j : Fin J, θ j x * p j x) ^ 2 ∂μ ≤
      ∑ j : Fin J, ∫ x, θ j x * (f x - p j x) ^ 2 ∂μ := by
  have hpt (x : α) :
      (f x - ∑ j : Fin J, θ j x * p j x) ^ 2 ≤ ∑ j : Fin J, θ j x * (f x - p j x) ^ 2 := by
    by_cases hfx : f x = 0
    · rw [hfx, zero_sub, neg_sq]
      simp only [zero_sub, neg_sq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin J))
        (fun j => Real.sqrt (θ j x)) (fun j => Real.sqrt (θ j x) * p j x)
      have hlhs : ∑ j : Fin J, Real.sqrt (θ j x) * (Real.sqrt (θ j x) * p j x) =
          ∑ j : Fin J, θ j x * p j x := by
        apply Finset.sum_congr rfl; intro j _
        rw [← mul_assoc, Real.mul_self_sqrt (hθ_nn j x)]
      have hr1 : ∑ j : Fin J, Real.sqrt (θ j x) ^ 2 = ∑ j : Fin J, θ j x :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hθ_nn j x)
      have hr2 : ∑ j : Fin J, (Real.sqrt (θ j x) * p j x) ^ 2 = ∑ j : Fin J, θ j x * p j x ^ 2 := by
        apply Finset.sum_congr rfl; intro j _
        rw [mul_pow, Real.sq_sqrt (hθ_nn j x)]
      rw [hlhs, hr1, hr2] at hcs
      exact hcs.trans (mul_le_of_le_one_left
        (Finset.sum_nonneg fun j _ => mul_nonneg (hθ_nn j x) (sq_nonneg _)) (hθ_le x))
    · have hsum1 := hθ_sum x hfx
      have hrew : f x - ∑ j : Fin J, θ j x * p j x = ∑ j : Fin J, θ j x * (f x - p j x) := by
        calc
          f x - ∑ j : Fin J, θ j x * p j x = (∑ j : Fin J, θ j x) * f x - ∑ j : Fin J, θ j x * p j x := by
            rw [hsum1, one_mul]
          _ = ∑ j : Fin J, θ j x * f x - ∑ j : Fin J, θ j x * p j x := by rw [Finset.sum_mul]
          _ = ∑ j : Fin J, (θ j x * f x - θ j x * p j x) := (Finset.sum_sub_distrib _ _).symm
          _ = ∑ j : Fin J, θ j x * (f x - p j x) := by
            apply Finset.sum_congr rfl; intro j _; ring
      rw [hrew]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin J))
        (fun j => Real.sqrt (θ j x)) (fun j => Real.sqrt (θ j x) * (f x - p j x))
      have hlhs : ∑ j : Fin J, Real.sqrt (θ j x) * (Real.sqrt (θ j x) * (f x - p j x)) =
          ∑ j : Fin J, θ j x * (f x - p j x) := by
        apply Finset.sum_congr rfl; intro j _
        rw [← mul_assoc, Real.mul_self_sqrt (hθ_nn j x)]
      have hr1 : ∑ j : Fin J, Real.sqrt (θ j x) ^ 2 = ∑ j : Fin J, θ j x :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hθ_nn j x)
      have hr2 : ∑ j : Fin J, (Real.sqrt (θ j x) * (f x - p j x)) ^ 2 =
          ∑ j : Fin J, θ j x * (f x - p j x) ^ 2 := by
        apply Finset.sum_congr rfl; intro j _
        rw [mul_pow, Real.sq_sqrt (hθ_nn j x)]
      rw [hlhs, hr1, hr2, hsum1, one_mul] at hcs
      exact hcs
  rw [← integral_finset_sum _ fun j _ => hInt j]
  exact integral_mono hInt_err (integrable_finset_sum _ fun j _ => hInt j) hpt

end PeriodicCoveringAndPartition

section PeriodicRankObstruction

theorem quartic_region_commutator_bound {N : ℕ}
    (X Y : sunLieAlgebra N) (g B : ℝ) (hg : 0 < g) (hB : 0 ≤ B)
    (hX : ‖X.val‖ ≤ B) (hY : ‖Y.val‖ ≤ B) (hsmall : Real.sqrt g * B ≤ 1) :
    let q1 : SUN N := lieFlow X (Real.sqrt g)
    let q2 : SUN N := lieFlow Y (Real.sqrt g)
    ‖q1.val * q2.val - q2.val * q1.val‖ ≤ 32 * B ^ 2 * g := by
  intro q1 q2
  have h1 : ∀ Z : sunLieAlgebra N, ‖Z.val‖ ≤ B →
      ‖(lieFlow Z (Real.sqrt g)).val - (1 + Real.sqrt g • Z.val)‖ ≤ 3 * B ^ 2 * g := by
    intro Z hZ
    have hZ_norm : ‖Real.sqrt g • Z.val‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hZ (Real.sqrt_nonneg _)).trans hsmall
    have hrem : ‖NormedSpace.exp (Real.sqrt g • Z.val) - (1 + Real.sqrt g • Z.val)‖ ≤
        Real.exp 1 * ‖Real.sqrt g • Z.val‖ ^ 2 := by
      have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (Real.sqrt g • Z.val) ^ n)
          (NormedSpace.exp (Real.sqrt g • Z.val)) :=
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Real.sqrt g • Z.val)
      have hshift : HasSum (fun n : ℕ => (((n + 2).factorial : ℝ)⁻¹) • (Real.sqrt g • Z.val) ^ (n + 2))
          (NormedSpace.exp (Real.sqrt g • Z.val) - (1 + Real.sqrt g • Z.val)) := by
        have h2 := (hasSum_nat_add_iff' 2).mpr hsum
        simpa [Finset.sum_range_succ, pow_zero, pow_one, Nat.factorial, add_comm, add_left_comm] using h2
      have hnorm_sum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * ‖Real.sqrt g • Z.val‖ ^ 2)
          (Real.exp 1 * ‖Real.sqrt g • Z.val‖ ^ 2) := by
        have hexp1 : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹) (Real.exp 1) := by
          simpa [Real.exp_eq_exp_ℝ, smul_eq_mul, one_pow] using
            NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (1 : ℝ)
        exact hexp1.mul_right _
      have hterm (n : ℕ) : ‖(((n + 2).factorial : ℝ)⁻¹) • (Real.sqrt g • Z.val) ^ (n + 2)‖ ≤
          (n.factorial : ℝ)⁻¹ * ‖Real.sqrt g • Z.val‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hpow_le : ‖(Real.sqrt g • Z.val) ^ (n + 2)‖ ≤ ‖Real.sqrt g • Z.val‖ ^ 2 := by
          have hsub : ‖(Real.sqrt g • Z.val) ^ (n + 2)‖ ≤ ‖Real.sqrt g • Z.val‖ ^ (n + 2) :=
            norm_pow_le' _ (by omega)
          have hle1 : ‖Real.sqrt g • Z.val‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hZ_norm
          calc
            ‖(Real.sqrt g • Z.val) ^ (n + 2)‖ ≤ ‖Real.sqrt g • Z.val‖ ^ (n + 2) := hsub
            _ = ‖Real.sqrt g • Z.val‖ ^ n * ‖Real.sqrt g • Z.val‖ ^ 2 := by rw [pow_add]
            _ ≤ 1 * ‖Real.sqrt g • Z.val‖ ^ 2 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
            _ = ‖Real.sqrt g • Z.val‖ ^ 2 := one_mul _
        have hfac : ((n + 2).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (by omega : n ≤ n + 2))
        exact mul_le_mul hfac hpow_le (norm_nonneg _) (by positivity)
      exact hshift.norm_le_of_bounded hnorm_sum hterm
    have he3 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have hsq_le : ‖Real.sqrt g • Z.val‖ ^ 2 ≤ B ^ 2 * g := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hg.le]
      have h1 : ‖Z.val‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hZ 2
      nlinarith
    have hval : (lieFlow Z (Real.sqrt g)).val = NormedSpace.exp (Real.sqrt g • Z.val) := rfl
    rw [hval]
    calc
      ‖NormedSpace.exp (Real.sqrt g • Z.val) - (1 + Real.sqrt g • Z.val)‖
          ≤ Real.exp 1 * ‖Real.sqrt g • Z.val‖ ^ 2 := hrem
      _ ≤ 3 * (B ^ 2 * g) := mul_le_mul he3 hsq_le (sq_nonneg _) (by norm_num)
      _ = 3 * B ^ 2 * g := by ring
  let R1 : Mat N := q1.val - (1 + Real.sqrt g • X.val)
  let R2 : Mat N := q2.val - (1 + Real.sqrt g • Y.val)
  have hR1 : ‖R1‖ ≤ 3 * B ^ 2 * g := h1 X hX
  have hR2 : ‖R2‖ ≤ 3 * B ^ 2 * g := h1 Y hY
  have hq1 : q1.val = 1 + Real.sqrt g • X.val + R1 := by dsimp [R1]; abel
  have hq2 : q2.val = 1 + Real.sqrt g • Y.val + R2 := by dsimp [R2]; abel
  have hA1 : ‖Real.sqrt g • X.val‖ ≤ Real.sqrt g * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg _)
  have hA2 : ‖Real.sqrt g • Y.val‖ ≤ Real.sqrt g * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hY (Real.sqrt_nonneg _)
  have hfrob : ∀ A C : Mat N, ‖A * C‖ ≤ ‖A‖ * ‖C‖ := fun A C => by
    have hsq : ‖A * C‖ ^ 2 ≤ (‖A‖ * ‖C‖) ^ 2 := by
      rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
      rw [mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      calc
        ∑ i : Fin N, ∑ j : Fin N, ‖(A * C) i j‖ ^ 2
            ≤ ∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖C k j‖ ^ 2) := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          rw [Matrix.mul_apply]
          have hm : ‖∑ k : Fin N, A i k * C k j‖ ≤ ∑ k : Fin N, ‖A i k‖ * ‖C k j‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)
          exact (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans
            (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖A i k‖) (fun k => ‖C k j‖))
        _ = (∑ i : Fin N, ∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ∑ j : Fin N, ‖C k j‖ ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; congr 1; exact Finset.sum_comm
    nlinarith [norm_nonneg (A * C), mul_nonneg (norm_nonneg A) (norm_nonneg C)]
  have hBg1 : B ^ 2 * g ≤ 1 := by
    have hsq := pow_le_pow_left₀ (by positivity) hsmall 2
    rw [mul_pow, Real.sq_sqrt hg.le, one_pow] at hsq
    nlinarith
  have hcomm_exp : q1.val * q2.val - q2.val * q1.val =
      ((Real.sqrt g • X.val) * (Real.sqrt g • Y.val) - (Real.sqrt g • Y.val) * (Real.sqrt g • X.val)) +
      ((Real.sqrt g • X.val) * R2 - R2 * (Real.sqrt g • X.val)) +
      (R1 * (Real.sqrt g • Y.val) - (Real.sqrt g • Y.val) * R1) +
      (R1 * R2 - R2 * R1) := by
    rw [hq1, hq2]
    simp only [add_mul, mul_add, one_mul, mul_one]
    abel
  rw [hcomm_exp]
  have hb1 : ‖(Real.sqrt g • X.val) * (Real.sqrt g • Y.val) - (Real.sqrt g • Y.val) * (Real.sqrt g • X.val)‖ ≤
      2 * B ^ 2 * g := by
    have hxy : ‖(Real.sqrt g • X.val) * (Real.sqrt g • Y.val)‖ ≤ B ^ 2 * g :=
      (hfrob _ _).trans ((mul_le_mul hA1 hA2 (norm_nonneg _) (by positivity)).trans (by
        have hsq : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg.le
        nlinarith))
    have hyx : ‖(Real.sqrt g • Y.val) * (Real.sqrt g • X.val)‖ ≤ B ^ 2 * g :=
      (hfrob _ _).trans ((mul_le_mul hA2 hA1 (norm_nonneg _) (by positivity)).trans (by
        have hsq : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg.le
        nlinarith))
    exact (norm_sub_le _ _).trans (by linarith)
  have hb2 : ‖(Real.sqrt g • X.val) * R2 - R2 * (Real.sqrt g • X.val)‖ ≤ 6 * B ^ 2 * g := by
    have h1a : ‖(Real.sqrt g • X.val) * R2‖ ≤ 3 * B ^ 2 * g :=
      (hfrob _ _).trans ((mul_le_mul (hA1.trans hsmall) hR2 (norm_nonneg _) (by norm_num)).trans (by linarith))
    have h1b : ‖R2 * (Real.sqrt g • X.val)‖ ≤ 3 * B ^ 2 * g :=
      (hfrob _ _).trans ((mul_le_mul hR2 (hA1.trans hsmall) (norm_nonneg _) (by positivity)).trans (by linarith))
    exact (norm_sub_le _ _).trans (by linarith)
  have hb3 : ‖R1 * (Real.sqrt g • Y.val) - (Real.sqrt g • Y.val) * R1‖ ≤ 6 * B ^ 2 * g := by
    have h1a : ‖R1 * (Real.sqrt g • Y.val)‖ ≤ 3 * B ^ 2 * g :=
      (hfrob _ _).trans ((mul_le_mul hR1 (hA2.trans hsmall) (norm_nonneg _) (by positivity)).trans (by linarith))
    have h1b : ‖(Real.sqrt g • Y.val) * R1‖ ≤ 3 * B ^ 2 * g :=
      (hfrob _ _).trans ((mul_le_mul (hA2.trans hsmall) hR1 (norm_nonneg _) (by norm_num)).trans (by linarith))
    exact (norm_sub_le _ _).trans (by linarith)
  have hb4 : ‖R1 * R2 - R2 * R1‖ ≤ 18 * B ^ 2 * g := by
    have h1a : ‖R1 * R2‖ ≤ 9 * B ^ 2 * g := by
      have hm := (hfrob R1 R2).trans (mul_le_mul hR1 hR2 (norm_nonneg _) (by positivity))
      nlinarith [show 0 ≤ B ^ 2 * g by positivity]
    have h1b : ‖R2 * R1‖ ≤ 9 * B ^ 2 * g := by
      have hm := (hfrob R2 R1).trans (mul_le_mul hR2 hR1 (norm_nonneg _) (by positivity))
      nlinarith [show 0 ≤ B ^ 2 * g by positivity]
    exact (norm_sub_le _ _).trans (by linarith)
  linarith [hb1, hb2, hb3, hb4,
    norm_add_le (((Real.sqrt g • X.val) * (Real.sqrt g • Y.val) - (Real.sqrt g • Y.val) * (Real.sqrt g • X.val)) +
      ((Real.sqrt g • X.val) * R2 - R2 * (Real.sqrt g • X.val)) +
      (R1 * (Real.sqrt g • Y.val) - (Real.sqrt g • Y.val) * R1)) (R1 * R2 - R2 * R1),
    norm_add_le (((Real.sqrt g • X.val) * (Real.sqrt g • Y.val) - (Real.sqrt g • Y.val) * (Real.sqrt g • X.val)) +
      ((Real.sqrt g • X.val) * R2 - R2 * (Real.sqrt g • X.val)))
      (R1 * (Real.sqrt g • Y.val) - (Real.sqrt g • Y.val) * R1),
    norm_add_le ((Real.sqrt g • X.val) * (Real.sqrt g • Y.val) - (Real.sqrt g • Y.val) * (Real.sqrt g • X.val))
      ((Real.sqrt g • X.val) * R2 - R2 * (Real.sqrt g • X.val))]

theorem quartic_slice_grid_count (d : ℕ) (L g : ℝ) (hL : 0 < L) (hg : 0 < g)
    (hsmall : Real.sqrt g ≤ L / 2) :
    (L / 2) ^ (2 * d) * g ^ (-(d : ℝ)) ≤ ((Nat.floor (L / Real.sqrt g)) ^ (2 * d) : ℝ) := by
  have hfl : L / (2 * Real.sqrt g) ≤ (Nat.floor (L / Real.sqrt g) : ℝ) := by
    have hlt : L / Real.sqrt g - 1 < (Nat.floor (L / Real.sqrt g) : ℝ) := Nat.sub_one_lt_floor _
    have hge2 : 2 ≤ L / Real.sqrt g := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hg)]; linarith
    have hhalf : L / (2 * Real.sqrt g) ≤ L / Real.sqrt g - 1 := by
      have h1 : L / (2 * Real.sqrt g) = (L / Real.sqrt g) / 2 := by ring
      linarith
    linarith
  have hpow := pow_le_pow_left₀ (by positivity) hfl (2 * d)
  have hrew : (L / (2 * Real.sqrt g)) ^ (2 * d) = (L / 2) ^ (2 * d) * g ^ (-(d : ℝ)) := by
    rw [show L / (2 * Real.sqrt g) = (L / 2) * (Real.sqrt g)⁻¹ by ring, mul_pow]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hg.le, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]
    congr 1; push_cast; ring
  rw [hrew] at hpow
  exact hpow

theorem spectral_rank_ge_of_rayleigh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (W V : Submodule ℂ E) (hdim : Module.finrank ℂ W < Module.finrank ℂ V) :
    ∃ v : E, v ∈ V ∧ ‖v‖ = 1 ∧ ∀ w ∈ W, @inner ℂ E _ w v = 0 := by
  let b := stdOrthonormalBasis ℂ W
  let P : V →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) :=
    { toFun := fun v i => @inner ℂ E _ (b i).1 v.1
      map_add' := fun x y => by ext i; exact inner_add_right _ _ _
      map_smul' := fun c x => by ext i; exact inner_smul_right _ _ _ }
  have hker_nontriv : LinearMap.ker P ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective P := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun] at hle
    omega
  obtain ⟨⟨v, hv⟩, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv
  have hv_ne : v ≠ 0 := fun h => hne (Subtype.ext h)
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨(‖v‖⁻¹ : ℂ) • v, V.smul_mem _ hv, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm_pos,
      inv_mul_cancel₀ hnorm_pos.ne']
  · intro w hw
    have hb_orth : ∀ i, @inner ℂ E _ (b i).1 v = 0 := fun i =>
      congrFun (LinearMap.mem_ker.mp hmem) i
    have hw_eq : w = ∑ i, (@inner ℂ W _ (b i) ⟨w, hw⟩) • (b i).1 := by
      have h1 := congrArg Subtype.val (b.sum_repr' ⟨w, hw⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1.symm
    rw [inner_smul_right, hw_eq, sum_inner]
    simp [inner_smul_left, hb_orth]

theorem periodic_rank_obstruction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (H_sub W : Submodule ℂ E) (c g : ℝ) (d : ℕ)
    (hcard : c * g ^ (-(d : ℝ)) ≤ (Module.finrank ℂ H_sub : ℝ))
    (hW : (Module.finrank ℂ W : ℝ) < c * g ^ (-(d : ℝ))) :
    ∃ v : E, v ∈ H_sub ∧ ‖v‖ = 1 ∧
      ∀ w ∈ W, 1 ≤ ‖v - w‖ := by
  have hlt : Module.finrank ℂ W < Module.finrank ℂ H_sub := by
    have : (Module.finrank ℂ W : ℝ) < (Module.finrank ℂ H_sub : ℝ) := lt_of_lt_of_le hW hcard
    exact_mod_cast this
  obtain ⟨v, hv, hv1, horth⟩ := spectral_rank_ge_of_rayleigh W H_sub hlt
  refine ⟨v, hv, hv1, fun w hw => ?_⟩
  have hsq : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    have hre : RCLike.re (@inner ℂ E _ v w) = 0 := by
      rw [← inner_conj_symm, horth w hw]; simp
    have h := norm_sub_sq (𝕜 := ℂ) v w
    rw [hre, mul_zero, sub_zero] at h
    exact h
  have hge : 1 ≤ ‖v - w‖ ^ 2 := by rw [hsq, hv1, one_pow]; nlinarith [sq_nonneg ‖w‖]
  nlinarith [norm_nonneg (v - w)]

end PeriodicRankObstruction

end Digitization.GaugeCoordinates
