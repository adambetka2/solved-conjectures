module

public import MassGap.QuantumRigidity.SUNWeakForm
public import MassGap.QuantumRigidity.SUNCasimir
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Real Topology
open YMMassGap.SUNRigidity
open YMMassGap.QuantumRigidity.SUNHamiltonianForm

namespace Digitization.MultiLinkForm

theorem continuous_finset_sum {α ι M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem continuous_finset_prod {α ι M : Type*} [TopologicalSpace α] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem integrable_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem integral_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

variable {N : ℕ} [Fact (2 ≤ N)]

private theorem cint {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def diagPhase (i j : Fin N) (k : Fin N) : ℂ :=
  if k = i then Complex.I else if k = j then -Complex.I else 1

theorem diagPhase_prod (i j : Fin N) (hij : i ≠ j) :
    ∏ k : Fin N, diagPhase i j k = 1 := by
  classical
  have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hj]
  have hrest : ∏ k ∈ ((Finset.univ : Finset (Fin N)).erase i).erase j, diagPhase i j k = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [diagPhase, hki, hkj]
  rw [hrest]
  simp [diagPhase, Ne.symm hij]

def diagPhaseSUN (i j : Fin N) (hij : i ≠ j) : SUN N :=
  ⟨Matrix.diagonal (diagPhase i j), Matrix.mem_specialUnitaryGroup_iff.mpr ⟨by
    apply Matrix.diagonal_mem_unitary.mpr
    rw [Unitary.mem_iff]
    constructor <;> ext k <;> by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [diagPhase, hki, hkj, Ne.symm hij],
    by rw [Matrix.det_diagonal]; exact diagPhase_prod i j hij⟩⟩

def swapPhaseMat (i j : Fin N) : Mat N :=
  Matrix.of fun a b =>
    if a = i ∧ b = j then Complex.I
    else if a = j ∧ b = i then Complex.I
    else if a ≠ i ∧ a ≠ j ∧ a = b then 1
    else 0

theorem swapPhaseMat_mul_self_adj (i j : Fin N) (hij : i ≠ j) :
    swapPhaseMat i j * (swapPhaseMat i j)ᴴ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases ha1 : a = i
  · subst ha1
    rw [Finset.sum_eq_single j]
    · by_cases hb : a = b
      · subst hb
        simp [swapPhaseMat]
      · simp [swapPhaseMat, hb, Ne.symm hb, Ne.symm hij]
    · intro k _ hkj
      simp [swapPhaseMat, hkj, hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  · by_cases ha2 : a = j
    · subst ha2
      rw [Finset.sum_eq_single i]
      · by_cases hb : a = b
        · subst hb
          simp [swapPhaseMat, hij, Ne.symm hij]
        · simp [swapPhaseMat, hij, Ne.symm hij, hb, Ne.symm hb]
      · intro k _ hki
        simp [swapPhaseMat, Ne.symm hij, hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Finset.sum_eq_single a]
      · by_cases hb : a = b
        · subst hb
          simp [swapPhaseMat, ha1, ha2]
        · simp [swapPhaseMat, ha1, ha2, hb, Ne.symm hb]
      · intro k _ hka
        simp [swapPhaseMat, ha1, ha2, Ne.symm hka]
      · intro h; exact absurd (Finset.mem_univ a) h

theorem swapPhaseMat_eq_diag_mul_swap (i j : Fin N) (hij : i ≠ j) :
    swapPhaseMat i j = Matrix.diagonal (fun k => if k = i ∨ k = j then Complex.I else 1) *
      Matrix.swap ℂ i j := by
  ext a b
  rw [Matrix.diagonal_mul]
  by_cases ha1 : a = i
  · subst ha1
    by_cases hb : b = j
    · subst hb
      simp [swapPhaseMat, Matrix.swap, Equiv.swap_apply_left, hij]
    · simp [swapPhaseMat, Matrix.swap, Equiv.swap_apply_left, hb, Ne.symm hb, hij]
  · by_cases ha2 : a = j
    · subst ha2
      by_cases hb : b = i
      · subst hb
        simp [swapPhaseMat, Matrix.swap, Equiv.swap_apply_right, hij, Ne.symm hij]
      · simp [swapPhaseMat, Matrix.swap, Equiv.swap_apply_right, Ne.symm hij, hb, Ne.symm hb]
    · by_cases hb : a = b
      · subst hb
        simp [swapPhaseMat, Matrix.swap, Equiv.swap_apply_of_ne_of_ne ha1 ha2, ha1, ha2]
      · simp [swapPhaseMat, Matrix.swap, Equiv.swap_apply_of_ne_of_ne ha1 ha2, ha1, ha2, hb]

theorem swapPhaseMat_det (i j : Fin N) (hij : i ≠ j) : (swapPhaseMat i j).det = 1 := by
  rw [swapPhaseMat_eq_diag_mul_swap i j hij, Matrix.det_mul, Matrix.det_diagonal]
  have hswap : (Matrix.swap ℂ i j).det = -1 := by
    rw [Matrix.swap, Matrix.det_permutation, Equiv.Perm.sign_swap hij]
    norm_num
  have hdiag : ∏ k : Fin N, (if k = i ∨ k = j then (Complex.I : ℂ) else 1) = -1 := by
    classical
    have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hj]
    have hrest : ∏ k ∈ ((Finset.univ : Finset (Fin N)).erase i).erase j,
        (if k = i ∨ k = j then (Complex.I : ℂ) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      have hkj := (Finset.mem_erase.mp hk).1
      have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hki, hkj]
    rw [hrest]
    simp
  rw [hdiag, hswap]
  norm_num

def swapPhaseSUN (i j : Fin N) (hij : i ≠ j) : SUN N :=
  ⟨swapPhaseMat i j, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (swapPhaseMat_mul_self_adj i j hij),
      swapPhaseMat_det i j hij⟩⟩

def packetScalar (N : ℕ) [Fact (2 ≤ N)] (R : ℝ) : ℝ :=
  ∫ u : SUN N, shiftedPacket R 1 u ^ 2 * normTrace u ∂sunHaar N

def packetMatrix (N : ℕ) [Fact (2 ≤ N)] (R : ℝ) : Mat N :=
  Matrix.of fun i j => ∫ u : SUN N, ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * u.val i j ∂sunHaar N

theorem continuous_entry_c (i j : Fin N) : Continuous (fun u : SUN N => u.val i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    (continuous_subtypeVal : Continuous (fun u : SUN N => u.val)))

theorem shiftedPacket_one_conj (R : ℝ) (g u : SUN N) :
    shiftedPacket R 1 (g * u * g⁻¹) = shiftedPacket R 1 u := by
  unfold shiftedPacket capPacket deficit
  have h1 : g * u * g⁻¹ * (1 : SUN N)⁻¹ = g * u * g⁻¹ := by simp
  have h2 : u * (1 : SUN N)⁻¹ = u := by simp
  rw [h1, h2, normTrace_mul_comm (g * u) g⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]

theorem packetMatrix_conj (R : ℝ) (g : SUN N) :
    g.val * packetMatrix N R * g.valᴴ = packetMatrix N R := by
  ext i j
  rw [Matrix.mul_apply]
  have h1 : ∀ k : Fin N, (g.val * packetMatrix N R) i k =
      ∫ u : SUN N, ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * (g.val * u.val) i k ∂sunHaar N := by
    intro k
    rw [Matrix.mul_apply]
    simp_rw [packetMatrix, Matrix.of_apply]
    have hmul : ∀ l : Fin N, g.val i l *
        (∫ u : SUN N, ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * u.val l k ∂sunHaar N) =
        ∫ u : SUN N, ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * (g.val i l * u.val l k) ∂sunHaar N := by
      intro l
      rw [← integral_const_mul]
      congr 1; funext u; ring
    simp_rw [hmul]
    rw [← integral_finset_sum]
    · congr 1; funext u
      rw [Matrix.mul_apply, Finset.mul_sum]
    · intro l _
      exact cint ((Complex.continuous_ofReal.comp ((shiftedPacket_cont R 1).pow 2)).mul
        (continuous_const.mul (continuous_entry_c l k)))
  simp_rw [h1]
  have h2 : ∀ k : Fin N,
      (∫ u : SUN N, ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * (g.val * u.val) i k ∂sunHaar N) *
        g.valᴴ k j =
      ∫ u : SUN N, ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) *
        ((g.val * u.val) i k * g.valᴴ k j) ∂sunHaar N := by
    intro k
    rw [← integral_mul_const]
    congr 1; funext u; ring
  simp_rw [h2]
  rw [← integral_finset_sum]
  · have hsum : (fun u : SUN N => ∑ k : Fin N,
        ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * ((g.val * u.val) i k * g.valᴴ k j)) =
      fun u => ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * (g * u * g⁻¹).val i j := by
      funext u
      rw [← Finset.mul_sum]
      congr 1
    rw [hsum]
    have hinv : (fun u : SUN N => ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * (g * u * g⁻¹).val i j) =
        fun u => ((shiftedPacket R 1 (g * u * g⁻¹) ^ 2 : ℝ) : ℂ) * (g * u * g⁻¹).val i j := by
      funext u; rw [shiftedPacket_one_conj]
    rw [hinv]
    have hL := integral_mul_left_eq_self (μ := sunHaar N)
      (fun u : SUN N => ((shiftedPacket R 1 (u * g⁻¹) ^ 2 : ℝ) : ℂ) * (u * g⁻¹).val i j) g
    have hR := integral_mul_right_eq_self (μ := sunHaar N)
      (fun u : SUN N => ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * u.val i j) g⁻¹
    exact hL.trans hR
  · intro k _
    have hc : Continuous (fun u : SUN N => (g.val * u.val) i k) :=
      (continuous_apply k).comp ((continuous_apply i).comp
        (continuous_const.matrix_mul continuous_subtypeVal))
    exact cint ((Complex.continuous_ofReal.comp ((shiftedPacket_cont R 1).pow 2)).mul
      (hc.mul continuous_const))

theorem packetMatrix_offdiag (R : ℝ) (i j : Fin N) (hij : i ≠ j) :
    packetMatrix N R i j = 0 := by
  have h := congrArg (fun A : Mat N => A i j) (packetMatrix_conj R (diagPhaseSUN i j hij))
  have h1 : ((diagPhaseSUN i j hij).val * packetMatrix N R * (diagPhaseSUN i j hij).valᴴ) i j =
      -packetMatrix N R i j := by
    change (Matrix.diagonal (diagPhase i j) * packetMatrix N R *
      (Matrix.diagonal (diagPhase i j))ᴴ) i j = _
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [diagPhase, Ne.symm hij, ↓reduceIte, Pi.star_apply, Complex.star_def,
      map_neg, Complex.conj_I, neg_neg]
    calc
      Complex.I * packetMatrix N R i j * Complex.I
          = (Complex.I * Complex.I) * packetMatrix N R i j := by ring
      _ = -packetMatrix N R i j := by rw [Complex.I_mul_I, neg_one_mul]
  rw [h1] at h
  linear_combination -(1 / 2 : ℂ) * h

theorem packetMatrix_diag_eq (R : ℝ) (i j : Fin N) :
    packetMatrix N R i i = packetMatrix N R j j := by
  by_cases hij : i = j
  · subst hij; rfl
  · have h := congrArg (fun A : Mat N => A i i) (packetMatrix_conj R (swapPhaseSUN i j hij))
    have h1 : ((swapPhaseSUN i j hij).val * packetMatrix N R * (swapPhaseSUN i j hij).valᴴ) i i =
        packetMatrix N R j j := by
      change (swapPhaseMat i j * packetMatrix N R * (swapPhaseMat i j)ᴴ) i i = _
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single j]
      · rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single j]
        · simp only [swapPhaseMat, Matrix.conjTranspose_apply, Matrix.of_apply, and_self,
            ↓reduceIte, Complex.star_def, Complex.conj_I]
          ring_nf
          simp [Complex.I_sq]
        · intro k _ hkj
          simp [swapPhaseMat, hkj, hij]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      · intro k _ hkj
        simp [swapPhaseMat, hkj, hij]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [h1] at h
    exact h.symm

theorem packetMatrix_hermitian (R : ℝ) : (packetMatrix N R)ᴴ = packetMatrix N R := by
  ext i j
  change star (∫ u : SUN N, ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * u.val j i ∂sunHaar N) =
    ∫ u : SUN N, ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * u.val i j ∂sunHaar N
  rw [Complex.star_def, ← integral_conj]
  have h1 : (fun u : SUN N => starRingEnd ℂ (((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * u.val j i)) =
      fun u => ((shiftedPacket R 1 u⁻¹ ^ 2 : ℝ) : ℂ) * (u⁻¹).val i j := by
    funext u
    have hinv : shiftedPacket R 1 u⁻¹ = shiftedPacket R 1 u := by
      unfold shiftedPacket
      simp [capPacket_inv]
    rw [hinv, map_mul, Complex.conj_ofReal]
    rfl
  rw [h1]
  exact integral_inv_eq_self (μ := sunHaar N)
    (fun u : SUN N => ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * u.val i j)

theorem packetMatrix_eq_scalar (R : ℝ) :
    packetMatrix N R = ((packetScalar N R : ℝ) : ℂ) • (1 : Mat N) := by
  have hN : 0 < N := by have h : 2 ≤ N := Fact.out; omega
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have htr : (packetMatrix N R).trace.re = (N : ℝ) * packetScalar N R := by
    unfold packetScalar normTrace Matrix.trace packetMatrix
    simp only [Matrix.diag_apply, Matrix.of_apply, Complex.re_sum]
    have hre (i : Fin N) :
        (∫ u : SUN N, ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * u.val i i ∂sunHaar N).re =
        ∫ u : SUN N, shiftedPacket R 1 u ^ 2 * (u.val i i).re ∂sunHaar N := by
      have hc : Integrable (fun u : SUN N => ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * u.val i i)
          (sunHaar N) :=
        cint ((Complex.continuous_ofReal.comp ((shiftedPacket_cont R 1).pow 2)).mul
          (continuous_entry_c i i))
      change Complex.reCLM (∫ u : SUN N, ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * u.val i i ∂sunHaar N) = _
      rw [← Complex.reCLM.integral_comp_comm hc]
      congr 1; funext u
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    simp_rw [hre]
    rw [← integral_finset_sum]
    · have hsum : (fun u : SUN N => ∑ i : Fin N, shiftedPacket R 1 u ^ 2 * (u.val i i).re) =
          fun u => (N : ℝ) * (shiftedPacket R 1 u ^ 2 * ((∑ i : Fin N, (u.val i i).re) / (N : ℝ))) := by
        funext u
        rw [← Finset.mul_sum]
        field_simp
      rw [hsum, integral_const_mul]
    · intro i _
      exact cint (((shiftedPacket_cont R 1).pow 2).mul
        (Complex.continuous_re.comp (continuous_entry_c i i)))
  ext i j
  by_cases hij : i = j
  · subst j
    have hdiag_sum : (packetMatrix N R).trace.re = (N : ℝ) * (packetMatrix N R i i).re := by
      rw [Matrix.trace, Complex.re_sum]
      have heq : ∀ k : Fin N, ((packetMatrix N R).diag k).re = (packetMatrix N R i i).re := fun k =>
        congrArg Complex.re (packetMatrix_diag_eq R k i)
      simp_rw [heq]
      simp
    have hre : (packetMatrix N R i i).re = packetScalar N R := by
      have h1 : (N : ℝ) * (packetMatrix N R i i).re = (N : ℝ) * packetScalar N R :=
        hdiag_sum.symm.trans htr
      exact mul_left_cancel₀ hn h1
    have him : (packetMatrix N R i i).im = 0 := by
      have h := congrArg (fun A : Mat N => (A i i).im) (packetMatrix_hermitian (N := N) R)
      change (star (packetMatrix N R i i)).im = (packetMatrix N R i i).im at h
      rw [Complex.star_def, Complex.conj_im] at h
      linarith
    apply Complex.ext
    · simpa [Matrix.smul_apply] using hre
    · simp [Matrix.smul_apply, him]
  · rw [packetMatrix_offdiag R i j hij, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]

theorem packetMatrix_inv_eq_scalar (R : ℝ) (i j : Fin N) :
    ∫ u : SUN N, ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * (u⁻¹).val i j ∂sunHaar N =
      (((packetScalar N R : ℝ) : ℂ) • (1 : Mat N)) i j := by
  have h1 : (fun u : SUN N => ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * (u⁻¹).val i j) =
      fun u => ((shiftedPacket R 1 u⁻¹ ^ 2 : ℝ) : ℂ) * (u⁻¹).val i j := by
    funext u
    have hinv : shiftedPacket R 1 u⁻¹ = shiftedPacket R 1 u := by
      unfold shiftedPacket; simp [capPacket_inv]
    rw [hinv]
  rw [h1, integral_inv_eq_self (μ := sunHaar N)
    (fun u : SUN N => ((shiftedPacket R 1 u ^ 2 : ℝ) : ℂ) * u.val i j)]
  exact congrArg (fun A : Mat N => A i j) (packetMatrix_eq_scalar (N := N) R)

theorem abs_packetScalar_le_one {R : ℝ} (hR : 0 < R) : |packetScalar N R| ≤ 1 := by
  unfold packetScalar
  have hi : Integrable (fun u : SUN N => shiftedPacket R 1 u ^ 2 * normTrace u) (sunHaar N) :=
    cint (((shiftedPacket_cont R 1).pow 2).mul continuous_normTrace)
  have h1 := abs_integral_le_integral_abs (μ := sunHaar N)
    (f := fun u : SUN N => shiftedPacket R 1 u ^ 2 * normTrace u)
  have h2 : (∫ u : SUN N, |shiftedPacket R 1 u ^ 2 * normTrace u| ∂sunHaar N) ≤
      ∫ u : SUN N, shiftedPacket R 1 u ^ 2 ∂sunHaar N := by
    apply integral_mono hi.abs (cint ((shiftedPacket_cont R 1).pow 2))
    intro u
    dsimp only
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (normTrace_abs u)
  rw [shiftedPacket_norm R hR] at h2
  exact h1.trans h2

theorem packetScalar_ge {R : ℝ} (hR : 0 < R) :
    1 - R ^ 2 / (2 * (N : ℝ)) ≤ packetScalar N R := by
  have h := shiftedPacket_trace_bound (N := N) R hR 1 1
  simp only [mul_one, one_mul] at h
  have htr : normTrace (1 : SUN N) = 1 := by
    unfold normTrace
    have hN : (N : ℝ) ≠ 0 := by have hh : 2 ≤ N := Fact.out; exact_mod_cast (by omega : N ≠ 0)
    change (1 : Mat N).trace.re / (N : ℝ) = 1
    simp [Matrix.trace_one, hN]
  rw [htr] at h
  have heq : packetScalar N R = ∫ u : SUN N, normTrace u * shiftedPacket R 1 u ^ 2 ∂sunHaar N := by
    unfold packetScalar
    congr 1; funext u; ring
  linarith

theorem abs_one_sub_pow_le {x : ℝ} (hx : |x| ≤ 1) (s : ℕ) :
    |1 - x ^ s| ≤ (s : ℝ) * (1 - x) := by
  have hx1 : 0 ≤ 1 - x := by linarith [(abs_le.mp hx).2]
  induction s with
  | zero => simp
  | succ s ih =>
    have hrew : 1 - x ^ (s + 1) = (1 - x ^ s) + x ^ s * (1 - x) := by ring
    rw [hrew]
    calc
      |(1 - x ^ s) + x ^ s * (1 - x)| ≤ |1 - x ^ s| + |x ^ s * (1 - x)| := abs_add_le _ _
      _ ≤ (s : ℝ) * (1 - x) + |x| ^ s * (1 - x) := by
        rw [abs_mul, abs_pow, abs_of_nonneg hx1]
        linarith
      _ ≤ (s : ℝ) * (1 - x) + 1 * (1 - x) := by
        have hp : |x| ^ s ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
        nlinarith
      _ = ((s + 1 : ℕ) : ℝ) * (1 - x) := by push_cast; ring

abbrev Cfg (N M : ℕ) := Fin M → SUN N

def cfgHaar (N M : ℕ) : Measure (Cfg N M) := Measure.pi (fun _ => sunHaar N)

instance (N M : ℕ) : IsProbabilityMeasure (cfgHaar N M) := by
  unfold cfgHaar; infer_instance

def cfgRotate {M : ℕ} (e : Fin M) (i : Axis N) (t : ℝ) (x : Cfg N M) : Cfg N M :=
  Function.update x e (axisPath N i t * x e)

structure MultiLinkState (N M : ℕ) where
  wave : Cfg N M → ℝ
  grad : Fin M → Axis N → Cfg N M → ℝ
  cont : Continuous wave
  grad_cont : ∀ e i, Continuous (grad e i)
  deriv_eq : ∀ e i x, HasDerivAt (fun t : ℝ => wave (cfgRotate e i t x)) (grad e i x) 0

structure ComplexMultiState (N M : ℕ) where
  re : MultiLinkState N M
  im : MultiLinkState N M

def MultiLinkState.zero (N M : ℕ) : MultiLinkState N M where
  wave := fun _ => 0
  grad := fun _ _ _ => 0
  cont := continuous_const
  grad_cont := fun _ _ => continuous_const
  deriv_eq := fun _ _ _ => hasDerivAt_const _ _

def MultiLinkState.constant (N M : ℕ) : MultiLinkState N M where
  wave := fun _ => 1
  grad := fun _ _ _ => 0
  cont := continuous_const
  grad_cont := fun _ _ => continuous_const
  deriv_eq := fun _ _ _ => hasDerivAt_const _ _

def multiMass {M : ℕ} (f : MultiLinkState N M) : ℝ :=
  ∫ x, f.wave x ^ 2 ∂cfgHaar N M

def linkKin {M : ℕ} (e : Fin M) (f : MultiLinkState N M) : ℝ :=
  ∫ x, ∑ i : Axis N, f.grad e i x ^ 2 ∂cfgHaar N M

def subsetKin {M : ℕ} (S : Finset (Fin M)) (f : MultiLinkState N M) : ℝ :=
  ∑ e ∈ S, linkKin e f

def totalKin {M : ℕ} (f : MultiLinkState N M) : ℝ :=
  ∑ e : Fin M, linkKin e f

def wordHol {M : ℕ} (w : List (SignedLink M)) (x : Cfg N M) : SUN N :=
  w.foldr (fun s acc => s.eval x * acc) 1

theorem continuous_wordHol {M : ℕ} (w : List (SignedLink M)) :
    Continuous (wordHol (N := N) w) := by
  induction w with
  | nil => exact continuous_const
  | cons s ws ih =>
    change Continuous (fun x : Cfg N M => s.eval x * wordHol ws x)
    exact (s.continuous_eval (N := N)).mul ih

structure Plaquette (M : ℕ) where
  links : Fin 4 → SignedLink M
  distinct : Function.Injective (fun j : Fin 4 => (links j).link)

def Plaquette.word {M : ℕ} (p : Plaquette M) : List (SignedLink M) :=
  [p.links 0, p.links 1, p.links 2, p.links 3]

theorem Plaquette.word_nodup {M : ℕ} (p : Plaquette M) :
    (p.word.map (·.link)).Nodup := by
  have hne : ∀ a b : Fin 4, a ≠ b → (p.links a).link ≠ (p.links b).link :=
    fun a b hab h => hab (p.distinct h)
  simp [Plaquette.word, hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide),
    hne 1 2 (by decide), hne 1 3 (by decide), hne 2 3 (by decide)]

def Plaquette.hol {M : ℕ} (p : Plaquette M) (x : Cfg N M) : SUN N :=
  wordHol p.word x

theorem Plaquette.hol_eq {M : ℕ} (p : Plaquette M) (x : Cfg N M) :
    p.hol x = (p.links 0).eval x * (p.links 1).eval x * (p.links 2).eval x * (p.links 3).eval x := by
  simp [Plaquette.hol, Plaquette.word, wordHol, mul_assoc]

def Plaquette.deficit {M : ℕ} (p : Plaquette M) (x : Cfg N M) : ℝ :=
  1 - normTrace (p.hol x)

theorem Plaquette.continuous_deficit {M : ℕ} (p : Plaquette M) :
    Continuous (p.deficit (N := N)) :=
  continuous_const.sub (continuous_normTrace.comp (continuous_wordHol p.word))

theorem Plaquette.deficit_nonneg {M : ℕ} (p : Plaquette M) (x : Cfg N M) :
    0 ≤ p.deficit x := by
  unfold Plaquette.deficit
  linarith [(abs_le.mp (normTrace_abs (p.hol x))).2]

theorem Plaquette.deficit_one {M : ℕ} (p : Plaquette M) :
    p.deficit (fun _ => (1 : SUN N)) = 0 := by
  have hev : ∀ s : SignedLink M, s.eval (fun _ => (1 : SUN N)) = 1 := by
    intro s; unfold SignedLink.eval; split_ifs <;> simp
  have hhol : p.hol (fun _ => (1 : SUN N)) = 1 := by
    rw [Plaquette.hol_eq]; simp [hev]
  have htr : normTrace (1 : SUN N) = 1 := by
    unfold normTrace
    have hN : (N : ℝ) ≠ 0 := by have hh : 2 ≤ N := Fact.out; exact_mod_cast (by omega : N ≠ 0)
    change (1 : Mat N).trace.re / (N : ℝ) = 1
    simp [Matrix.trace_one, hN]
  simp [Plaquette.deficit, hhol, htr]

structure PlaquetteModel (N M P : ℕ) where
  plaq : Fin P → Plaquette M

def PlaquetteModel.potential {M P : ℕ} (L : PlaquetteModel N M P) (x : Cfg N M) : ℝ :=
  ∑ p : Fin P, (L.plaq p).deficit x

theorem PlaquetteModel.continuous_potential {M P : ℕ} (L : PlaquetteModel N M P) :
    Continuous L.potential :=
  continuous_finset_sum _ fun p _ => (L.plaq p).continuous_deficit

theorem PlaquetteModel.potential_nonneg {M P : ℕ} (L : PlaquetteModel N M P) (x : Cfg N M) :
    0 ≤ L.potential x :=
  Finset.sum_nonneg fun p _ => (L.plaq p).deficit_nonneg x

theorem PlaquetteModel.potential_one {M P : ℕ} (L : PlaquetteModel N M P) :
    L.potential (fun _ => (1 : SUN N)) = 0 := by
  unfold PlaquetteModel.potential
  simp [Plaquette.deficit_one]

def PlaquetteModel.linkDegree {M P : ℕ} (L : PlaquetteModel N M P) (e : Fin M) : ℕ :=
  (Finset.univ.filter (fun p : Fin P => ∃ j : Fin 4, ((L.plaq p).links j).link = e)).card

def wordHits {M : ℕ} (w : List (SignedLink M)) (S : Finset (Fin M)) : ℕ :=
  (w.filter (fun s => decide (s.link ∈ S))).length

theorem sum_wordHits_eq_sum_degree {M P : ℕ} (L : PlaquetteModel N M P) (S : Finset (Fin M)) :
    ∑ p : Fin P, wordHits (L.plaq p).word S = ∑ e ∈ S, L.linkDegree e := by
  have hplaq (p : Fin P) : wordHits (L.plaq p).word S =
      ∑ e ∈ S, if ∃ j : Fin 4, ((L.plaq p).links j).link = e then 1 else 0 := by
    have hinj := (L.plaq p).distinct
    have hcard : wordHits (L.plaq p).word S =
        (Finset.univ.filter (fun j : Fin 4 => ((L.plaq p).links j).link ∈ S)).card := by
      unfold wordHits Plaquette.word
      rw [Finset.card_filter, Fin.sum_univ_four]
      by_cases h0 : ((L.plaq p).links 0).link ∈ S <;>
      by_cases h1 : ((L.plaq p).links 1).link ∈ S <;>
      by_cases h2 : ((L.plaq p).links 2).link ∈ S <;>
      by_cases h3 : ((L.plaq p).links 3).link ∈ S <;>
      simp [h0, h1, h2, h3]
    rw [hcard]
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun e he => Classical.choose (Finset.mem_filter.mp he).2) ?_ ?_ ?_ ?_
    · intro e he
      have hex := (Finset.mem_filter.mp he).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [Classical.choose_spec hex]; exact (Finset.mem_filter.mp he).1⟩
    · intro e1 he1 e2 he2 heq
      have h1 := Classical.choose_spec (Finset.mem_filter.mp he1).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp he2).2
      rw [← h1, ← h2, heq]
    · intro j hj
      have hjS := (Finset.mem_filter.mp hj).2
      refine ⟨((L.plaq p).links j).link, Finset.mem_filter.mpr ⟨hjS, ⟨j, rfl⟩⟩, ?_⟩
      exact hinj (Classical.choose_spec (⟨j, rfl⟩ : ∃ j' : Fin 4, ((L.plaq p).links j').link = _))
    · intro _ _; rfl
  simp_rw [hplaq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  unfold PlaquetteModel.linkDegree
  rw [Finset.card_filter]

def multiEnergy {M P : ℕ} (L : PlaquetteModel N M P) (κ J : ℝ) (f : MultiLinkState N M) : ℝ :=
  κ * totalKin f + J * ∫ x, L.potential x * f.wave x ^ 2 ∂cfgHaar N M

theorem multiMass_nonneg {M : ℕ} (f : MultiLinkState N M) : 0 ≤ multiMass f :=
  integral_nonneg fun _ => sq_nonneg _

theorem linkKin_nonneg {M : ℕ} (e : Fin M) (f : MultiLinkState N M) : 0 ≤ linkKin e f :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem subsetKin_nonneg {M : ℕ} (S : Finset (Fin M)) (f : MultiLinkState N M) :
    0 ≤ subsetKin S f :=
  Finset.sum_nonneg fun e _ => linkKin_nonneg e f

theorem totalKin_nonneg {M : ℕ} (f : MultiLinkState N M) : 0 ≤ totalKin f :=
  Finset.sum_nonneg fun e _ => linkKin_nonneg e f

theorem multiEnergy_nonneg {M P : ℕ} (L : PlaquetteModel N M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) (f : MultiLinkState N M) : 0 ≤ multiEnergy L κ J f :=
  add_nonneg (mul_nonneg hκ (totalKin_nonneg f))
    (mul_nonneg hJ (integral_nonneg fun x => mul_nonneg (L.potential_nonneg x) (sq_nonneg _)))

theorem multiMass_constant (M : ℕ) : multiMass (MultiLinkState.constant N M) = 1 := by
  simp [multiMass, MultiLinkState.constant, integral_const, probReal_univ]

theorem multiMass_zero (M : ℕ) : multiMass (MultiLinkState.zero N M) = 0 := by
  simp [multiMass, MultiLinkState.zero]

theorem multiEnergy_zero {M P : ℕ} (L : PlaquetteModel N M P) (κ J : ℝ) :
    multiEnergy L κ J (MultiLinkState.zero N M) = 0 := by
  simp [multiEnergy, totalKin, linkKin, MultiLinkState.zero]

def multiRayleigh {M P : ℕ} (L : PlaquetteModel N M P) (κ J : ℝ) : Set ℝ :=
  {v | ∃ f : MultiLinkState N M, 0 < multiMass f ∧ v = multiEnergy L κ J f / multiMass f}

def multiBottom {M P : ℕ} (L : PlaquetteModel N M P) (κ J : ℝ) : ℝ :=
  sInf (multiRayleigh L κ J)

theorem multiRayleigh_nonempty {M P : ℕ} (L : PlaquetteModel N M P) (κ J : ℝ) :
    (multiRayleigh L κ J).Nonempty :=
  ⟨_, MultiLinkState.constant N M, by rw [multiMass_constant]; norm_num, rfl⟩

theorem multiRayleigh_bdd {M P : ℕ} (L : PlaquetteModel N M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) : BddBelow (multiRayleigh L κ J) := by
  use 0
  rintro v ⟨f, hf, rfl⟩
  exact div_nonneg (multiEnergy_nonneg L hκ hJ f) hf.le

theorem multiBottom_le_energy {M P : ℕ} (L : PlaquetteModel N M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) (f : MultiLinkState N M) :
    multiBottom L κ J * multiMass f ≤ multiEnergy L κ J f := by
  by_cases h : 0 < multiMass f
  · exact (le_div_iff₀ h).mp (csInf_le (multiRayleigh_bdd L hκ hJ) ⟨f, h, rfl⟩)
  · have hm : multiMass f = 0 := le_antisymm (le_of_not_gt h) (multiMass_nonneg f)
    rw [hm, mul_zero]
    exact multiEnergy_nonneg L hκ hJ f

def complexMultiMass {M : ℕ} (f : ComplexMultiState N M) : ℝ :=
  multiMass f.re + multiMass f.im

def complexSubsetKin {M : ℕ} (S : Finset (Fin M)) (f : ComplexMultiState N M) : ℝ :=
  subsetKin S f.re + subsetKin S f.im

def complexMultiEnergy {M P : ℕ} (L : PlaquetteModel N M P) (κ J : ℝ)
    (f : ComplexMultiState N M) : ℝ :=
  multiEnergy L κ J f.re + multiEnergy L κ J f.im

def complexMultiRayleigh {M P : ℕ} (L : PlaquetteModel N M P) (κ J : ℝ) : Set ℝ :=
  {v | ∃ f : ComplexMultiState N M, 0 < complexMultiMass f ∧
    v = complexMultiEnergy L κ J f / complexMultiMass f}

def complexMultiBottom {M P : ℕ} (L : PlaquetteModel N M P) (κ J : ℝ) : ℝ :=
  sInf (complexMultiRayleigh L κ J)

theorem complexMultiBottom_eq_real {M P : ℕ} (L : PlaquetteModel N M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    complexMultiBottom L κ J = multiBottom L κ J := by
  have hne : (complexMultiRayleigh L κ J).Nonempty := by
    refine ⟨_, ⟨MultiLinkState.constant N M, MultiLinkState.zero N M⟩, ?_, rfl⟩
    simp [complexMultiMass, multiMass_constant, multiMass_zero]
  have hbdd : BddBelow (complexMultiRayleigh L κ J) := by
    use 0
    rintro v ⟨f, hf, rfl⟩
    exact div_nonneg (add_nonneg (multiEnergy_nonneg L hκ hJ f.re)
      (multiEnergy_nonneg L hκ hJ f.im)) hf.le
  apply le_antisymm
  · apply le_csInf (multiRayleigh_nonempty L κ J)
    rintro v ⟨f, hf, rfl⟩
    have hu : complexMultiBottom L κ J ≤
        complexMultiEnergy L κ J ⟨f, MultiLinkState.zero N M⟩ /
          complexMultiMass ⟨f, MultiLinkState.zero N M⟩ :=
      csInf_le hbdd ⟨⟨f, MultiLinkState.zero N M⟩,
        by simpa [complexMultiMass, multiMass_zero] using hf, rfl⟩
    simpa [complexMultiEnergy, complexMultiMass, multiMass_zero, multiEnergy_zero] using hu
  · apply le_csInf hne
    rintro v ⟨f, hf, rfl⟩
    apply (le_div_iff₀ hf).2
    have h1 := multiBottom_le_energy L hκ hJ f.re
    have h2 := multiBottom_le_energy L hκ hJ f.im
    unfold complexMultiMass complexMultiEnergy
    nlinarith

abbrev SubCfg (N M : ℕ) (S : Finset (Fin M)) := {e : Fin M // e ∈ S} → SUN N
abbrev CompCfg (N M : ℕ) (S : Finset (Fin M)) := {e : Fin M // e ∉ S} → SUN N

def subHaar (N M : ℕ) (S : Finset (Fin M)) : Measure (SubCfg N M S) :=
  Measure.pi (fun _ => sunHaar N)

def compHaar (N M : ℕ) (S : Finset (Fin M)) : Measure (CompCfg N M S) :=
  Measure.pi (fun _ => sunHaar N)

instance (N M : ℕ) (S : Finset (Fin M)) : IsProbabilityMeasure (subHaar N M S) := by
  unfold subHaar; infer_instance

instance (N M : ℕ) (S : Finset (Fin M)) : IsProbabilityMeasure (compHaar N M S) := by
  unfold compHaar; infer_instance

def mergeCfg {M : ℕ} (S : Finset (Fin M)) (u : SubCfg N M S) (y : CompCfg N M S) : Cfg N M :=
  (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ : Fin M => SUN N)).symm (u, y)

theorem continuous_mergeCfg {M : ℕ} (S : Finset (Fin M)) :
    Continuous (fun p : SubCfg N M S × CompCfg N M S => mergeCfg S p.1 p.2) := by
  apply continuous_pi
  intro e
  by_cases he : e ∈ S
  · have h : (fun p : SubCfg N M S × CompCfg N M S => mergeCfg S p.1 p.2 e) =
        fun p => p.1 ⟨e, he⟩ := by
      funext p; simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, he]
    rw [h]
    exact (continuous_apply (⟨e, he⟩ : {x : Fin M // x ∈ S})).comp continuous_fst
  · have h : (fun p : SubCfg N M S × CompCfg N M S => mergeCfg S p.1 p.2 e) =
        fun p => p.2 ⟨e, he⟩ := by
      funext p; simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, he]
    rw [h]
    exact (continuous_apply (⟨e, he⟩ : {x : Fin M // x ∉ S})).comp continuous_snd

theorem integral_cfg_split {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset (Fin M)) {F : Cfg N M → E} (hF : Continuous F) :
    ∫ x, F x ∂cfgHaar N M =
      ∫ u, ∫ y, F (mergeCfg S u y) ∂compHaar N M S ∂subHaar N M S := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M => SUN N) (· ∈ S)
  have hmp : MeasurePreserving e (cfgHaar N M) ((subHaar N M S).prod (compHaar N M S)) := by
    unfold cfgHaar subHaar compHaar
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : Fin M => sunHaar N) (· ∈ S)
  have h1 : ∫ x, F x ∂cfgHaar N M =
      ∫ p, F (e.symm p) ∂((subHaar N M S).prod (compHaar N M S)) := by
    rw [← hmp.integral_comp' (g := fun p => F (e.symm p))]
    congr 1; funext x; simp
  rw [h1]
  have hint : Integrable (fun p : SubCfg N M S × CompCfg N M S => F (mergeCfg S p.1 p.2))
      ((subHaar N M S).prod (compHaar N M S)) :=
    cint (hF.comp (continuous_mergeCfg S))
  exact MeasureTheory.integral_prod _ hint

def compRotate {M : ℕ} {S : Finset (Fin M)} (e : {e : Fin M // e ∉ S}) (i : Axis N) (t : ℝ)
    (y : CompCfg N M S) : CompCfg N M S :=
  Function.update y e (axisPath N i t * y e)

theorem mergeCfg_compRotate {M : ℕ} {S : Finset (Fin M)} (u : SubCfg N M S) (y : CompCfg N M S)
    (e : {e : Fin M // e ∉ S}) (i : Axis N) (t : ℝ) :
    mergeCfg S u (compRotate e i t y) = cfgRotate e.1 i t (mergeCfg S u y) := by
  funext k
  by_cases hk : k = e.1
  · subst hk
    simp [mergeCfg, compRotate, cfgRotate, Equiv.piEquivPiSubtypeProd_symm_apply, e.2]
  · by_cases hS : k ∈ S
    · simp [mergeCfg, compRotate, cfgRotate, Equiv.piEquivPiSubtypeProd_symm_apply, hS, hk]
    · have hne : (⟨k, hS⟩ : {x : Fin M // x ∉ S}) ≠ e := fun h => hk (congrArg Subtype.val h)
      simp [mergeCfg, compRotate, cfgRotate, Equiv.piEquivPiSubtypeProd_symm_apply, hS, hk, hne]

structure CompState (N M : ℕ) (S : Finset (Fin M)) where
  wave : CompCfg N M S → ℝ
  grad : {e : Fin M // e ∉ S} → Axis N → CompCfg N M S → ℝ
  cont : Continuous wave
  grad_cont : ∀ e i, Continuous (grad e i)
  deriv_eq : ∀ e i y, HasDerivAt (fun t : ℝ => wave (compRotate e i t y)) (grad e i y) 0

def CompState.constant (N M : ℕ) (S : Finset (Fin M)) : CompState N M S where
  wave := fun _ => 1
  grad := fun _ _ _ => 0
  cont := continuous_const
  grad_cont := fun _ _ => continuous_const
  deriv_eq := fun _ _ _ => hasDerivAt_const _ _

def MultiLinkState.slice {M : ℕ} (f : MultiLinkState N M) (S : Finset (Fin M))
    (u : SubCfg N M S) : CompState N M S where
  wave := fun y => f.wave (mergeCfg S u y)
  grad := fun e i y => f.grad e.1 i (mergeCfg S u y)
  cont := f.cont.comp ((continuous_mergeCfg S).comp (continuous_const.prodMk continuous_id))
  grad_cont := fun e i =>
    (f.grad_cont e.1 i).comp ((continuous_mergeCfg S).comp (continuous_const.prodMk continuous_id))
  deriv_eq := fun e i y => by
    simpa only [mergeCfg_compRotate] using f.deriv_eq e.1 i (mergeCfg S u y)

def compMass {M : ℕ} {S : Finset (Fin M)} (φ : CompState N M S) : ℝ :=
  ∫ y, φ.wave y ^ 2 ∂compHaar N M S

def frozenCompEnergy {M P : ℕ} (L : PlaquetteModel N M P) (κ J : ℝ) (S : Finset (Fin M))
    (u : SubCfg N M S) (φ : CompState N M S) : ℝ :=
  κ * (∑ e : {e : Fin M // e ∉ S}, ∫ y, ∑ i : Axis N, φ.grad e i y ^ 2 ∂compHaar N M S) +
    J * ∫ y, L.potential (mergeCfg S u y) * φ.wave y ^ 2 ∂compHaar N M S

theorem compMass_nonneg {M : ℕ} {S : Finset (Fin M)} (φ : CompState N M S) : 0 ≤ compMass φ :=
  integral_nonneg fun _ => sq_nonneg _

theorem compMass_constant (M : ℕ) (S : Finset (Fin M)) :
    compMass (CompState.constant N M S) = 1 := by
  simp [compMass, CompState.constant, integral_const, probReal_univ]

theorem frozenCompEnergy_nonneg {M P : ℕ} (L : PlaquetteModel N M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) (S : Finset (Fin M)) (u : SubCfg N M S) (φ : CompState N M S) :
    0 ≤ frozenCompEnergy L κ J S u φ :=
  add_nonneg
    (mul_nonneg hκ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg hJ (integral_nonneg fun _ => mul_nonneg (L.potential_nonneg _) (sq_nonneg _)))

def frozenSubRayleigh {M P : ℕ} (L : PlaquetteModel N M P) (κ J : ℝ)
    (S : Finset (Fin M)) : Set ℝ :=
  {v | ∃ (u : SubCfg N M S) (φ : CompState N M S),
    0 < compMass φ ∧ v = frozenCompEnergy L κ J S u φ / compMass φ}

def frozenSubBottom {M P : ℕ} (L : PlaquetteModel N M P) (κ J : ℝ) (S : Finset (Fin M)) : ℝ :=
  sInf (frozenSubRayleigh L κ J S)

theorem frozenSubRayleigh_nonempty {M P : ℕ} (L : PlaquetteModel N M P) (κ J : ℝ)
    (S : Finset (Fin M)) : (frozenSubRayleigh L κ J S).Nonempty :=
  ⟨_, fun _ => 1, CompState.constant N M S, by rw [compMass_constant]; norm_num, rfl⟩

theorem frozenSubRayleigh_bdd {M P : ℕ} (L : PlaquetteModel N M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) (S : Finset (Fin M)) :
    BddBelow (frozenSubRayleigh L κ J S) := by
  use 0
  rintro v ⟨u, φ, hφ, rfl⟩
  exact div_nonneg (frozenCompEnergy_nonneg L hκ hJ S u φ) hφ.le

theorem frozenCompEnergy_ge_bottom {M P : ℕ} (L : PlaquetteModel N M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) (S : Finset (Fin M)) (u : SubCfg N M S) (φ : CompState N M S) :
    frozenSubBottom L κ J S * compMass φ ≤ frozenCompEnergy L κ J S u φ := by
  by_cases h : 0 < compMass φ
  · exact (le_div_iff₀ h).mp (csInf_le (frozenSubRayleigh_bdd L hκ hJ S) ⟨u, φ, h, rfl⟩)
  · have hm : compMass φ = 0 := le_antisymm (le_of_not_gt h) (compMass_nonneg φ)
    rw [hm, mul_zero]
    exact frozenCompEnergy_nonneg L hκ hJ S u φ

theorem multiEnergy_ge_frozenSub {M P : ℕ} (L : PlaquetteModel N M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) (S : Finset (Fin M)) (f : MultiLinkState N M) :
    κ * subsetKin S f + frozenSubBottom L κ J S * multiMass f ≤ multiEnergy L κ J f := by
  have hmass : multiMass f = ∫ u, compMass (f.slice S u) ∂subHaar N M S :=
    integral_cfg_split S (f.cont.pow 2)
  have hcompKin : ∑ e ∈ Sᶜ, linkKin e f =
      ∫ u, ∑ e : {e : Fin M // e ∉ S}, ∫ y, ∑ i : Axis N, (f.slice S u).grad e i y ^ 2
        ∂compHaar N M S ∂subHaar N M S := by
    have heach (e : {e : Fin M // e ∉ S}) :
        linkKin e.1 f = ∫ u, ∫ y, ∑ i : Axis N, (f.slice S u).grad e i y ^ 2
          ∂compHaar N M S ∂subHaar N M S :=
      integral_cfg_split S (continuous_finset_sum _ fun i _ => (f.grad_cont e.1 i).pow 2)
    have hsum1 : ∑ e ∈ Sᶜ, linkKin e f = ∑ e : {e : Fin M // e ∉ S}, linkKin e.1 f := by
      rw [← Finset.sum_coe_sort Sᶜ]
      refine Finset.sum_bij (fun e _ => ⟨e.1, Finset.mem_compl.mp e.2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h
        exact Subtype.ext (congrArg (Subtype.val : {x : Fin M // x ∉ S} → Fin M) h)
      · intro b _; exact ⟨⟨b.1, Finset.mem_compl.mpr b.2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hsum1]
    simp_rw [heach]
    rw [← integral_finset_sum]
    intro e _
    exact (cint (μ := (subHaar N M S).prod (compHaar N M S))
      (continuous_finset_sum _ fun i _ =>
        ((f.grad_cont e.1 i).comp (continuous_mergeCfg S)).pow 2)).integral_prod_left
  have hpot : (∫ x, L.potential x * f.wave x ^ 2 ∂cfgHaar N M) =
      ∫ u, ∫ y, L.potential (mergeCfg S u y) * (f.slice S u).wave y ^ 2
        ∂compHaar N M S ∂subHaar N M S :=
    integral_cfg_split S (L.continuous_potential.mul (f.cont.pow 2))
  have htot : totalKin f = subsetKin S f + ∑ e ∈ Sᶜ, linkKin e f := by
    unfold totalKin subsetKin
    exact (Finset.sum_add_sum_compl S (fun e => linkKin e f)).symm
  have hkin_int : Integrable (fun u : SubCfg N M S =>
      κ * ∑ e : {e : Fin M // e ∉ S}, ∫ y, ∑ i : Axis N, (f.slice S u).grad e i y ^ 2
        ∂compHaar N M S) (subHaar N M S) := by
    refine Integrable.const_mul ?_ κ
    refine integrable_finset_sum _ fun e _ => ?_
    exact (cint (μ := (subHaar N M S).prod (compHaar N M S))
      (continuous_finset_sum _ fun i _ =>
        ((f.grad_cont e.1 i).comp (continuous_mergeCfg S)).pow 2)).integral_prod_left
  have hpot_int : Integrable (fun u : SubCfg N M S =>
      J * ∫ y, L.potential (mergeCfg S u y) * (f.slice S u).wave y ^ 2
        ∂compHaar N M S) (subHaar N M S) :=
    ((cint (μ := (subHaar N M S).prod (compHaar N M S))
      ((L.continuous_potential.comp (continuous_mergeCfg S)).mul
        ((f.cont.comp (continuous_mergeCfg S)).pow 2))).integral_prod_left).const_mul J
  have hfroz_int : Integrable (fun u => frozenCompEnergy L κ J S u (f.slice S u)) (subHaar N M S) :=
    hkin_int.add hpot_int
  have hmass_int : Integrable (fun u => compMass (f.slice S u)) (subHaar N M S) :=
    (cint (μ := (subHaar N M S).prod (compHaar N M S))
      ((f.cont.comp (continuous_mergeCfg S)).pow 2)).integral_prod_left
  have hmono := integral_mono (hmass_int.const_mul (frozenSubBottom L κ J S)) hfroz_int
    (fun u => frozenCompEnergy_ge_bottom L hκ hJ S u (f.slice S u))
  rw [integral_const_mul, ← hmass] at hmono
  have hfeq : ∫ u, frozenCompEnergy L κ J S u (f.slice S u) ∂subHaar N M S =
      κ * ∑ e ∈ Sᶜ, linkKin e f + J * ∫ x, L.potential x * f.wave x ^ 2 ∂cfgHaar N M := by
    unfold frozenCompEnergy
    rw [integral_add hkin_int hpot_int, integral_const_mul, integral_const_mul, ← hcompKin, ← hpot]
  unfold multiEnergy
  rw [htot, mul_add]
  linarith

def prodPacket {M : ℕ} {S : Finset (Fin M)} (R : ℝ) (a u : SubCfg N M S) : ℝ :=
  ∏ e : {e : Fin M // e ∈ S}, shiftedPacket R (a e) (u e)

theorem continuous_prodPacket {M : ℕ} {S : Finset (Fin M)} (R : ℝ) (a : SubCfg N M S) :
    Continuous (prodPacket R a) :=
  continuous_finset_prod _ fun e _ => (shiftedPacket_cont R (a e)).comp (continuous_apply e)

theorem prodPacket_sq_eq {M : ℕ} {S : Finset (Fin M)} (R : ℝ) (a u : SubCfg N M S) :
    prodPacket R a u ^ 2 = ∏ e : {e : Fin M // e ∈ S}, shiftedPacket R (a e) (u e) ^ 2 := by
  unfold prodPacket
  rw [Finset.prod_pow]

theorem prodPacket_norm {M : ℕ} {S : Finset (Fin M)} {R : ℝ} (hR : 0 < R) (a : SubCfg N M S) :
    ∫ u, prodPacket R a u ^ 2 ∂subHaar N M S = 1 := by
  simp_rw [prodPacket_sq_eq]
  unfold subHaar
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun e v => shiftedPacket R (a e) v ^ 2)]
  apply Finset.prod_eq_one
  intro e _
  exact shiftedPacket_norm R hR (a e)

def prodPacketDeriv {M : ℕ} {S : Finset (Fin M)} (R : ℝ) (a : SubCfg N M S)
    (e : {e : Fin M // e ∈ S}) (i : Axis N) (u : SubCfg N M S) : ℝ :=
  shiftedDeriv R (a e) i (u e) *
    ∏ e' ∈ Finset.univ.erase e, shiftedPacket R (a e') (u e')

theorem continuous_prodPacketDeriv {M : ℕ} {S : Finset (Fin M)} (R : ℝ) (a : SubCfg N M S)
    (e : {e : Fin M // e ∈ S}) (i : Axis N) : Continuous (prodPacketDeriv R a e i) :=
  ((shiftedDeriv_cont R (a e) i).comp (continuous_apply e)).mul
    (continuous_finset_prod _ fun e' _ => (shiftedPacket_cont R (a e')).comp (continuous_apply e'))

theorem prodPacket_hasDeriv {M : ℕ} {S : Finset (Fin M)} {R : ℝ} (hR : 0 < R)
    (a u : SubCfg N M S) (e : {e : Fin M // e ∈ S}) (i : Axis N) :
    HasDerivAt (fun t : ℝ => prodPacket R a (Function.update u e (axisPath N i t * u e)))
      (prodPacketDeriv R a e i u) 0 := by
  have hfun : (fun t : ℝ => prodPacket R a (Function.update u e (axisPath N i t * u e))) =
      fun t => shiftedPacket R (a e) (axisPath N i t * u e) *
        ∏ e' ∈ Finset.univ.erase e, shiftedPacket R (a e') (u e') := by
    funext t
    unfold prodPacket
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro e' he'
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  rw [hfun]
  exact (shiftedPacket_hasDeriv R hR (a e) i (u e)).mul_const _

theorem prodPacket_linkKin {M : ℕ} {S : Finset (Fin M)} {R : ℝ} (hR : 0 < R) (a : SubCfg N M S)
    (e : {e : Fin M // e ∈ S}) :
    (∫ u, ∑ i : Axis N, prodPacketDeriv R a e i u ^ 2 ∂subHaar N M S) =
      capK (N := N) R / capMass (N := N) R := by
  have hfun : (fun u : SubCfg N M S => ∑ i : Axis N, prodPacketDeriv R a e i u ^ 2) =
      fun u => ∏ e' : {x : Fin M // x ∈ S},
        (if e' = e then ∑ i : Axis N, shiftedDeriv R (a e) i (u e') ^ 2
         else shiftedPacket R (a e') (u e') ^ 2) := by
    funext u
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
    simp only [ite_true]
    have hrest : ∏ x ∈ Finset.univ.erase e,
        (if x = e then ∑ i : Axis N, shiftedDeriv R (a e) i (u x) ^ 2
         else shiftedPacket R (a x) (u x) ^ 2) =
        (∏ x ∈ Finset.univ.erase e, shiftedPacket R (a x) (u x)) ^ 2 := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro x hx
      simp [Finset.ne_of_mem_erase hx]
    rw [hrest, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold prodPacketDeriv
    ring
  rw [hfun]
  unfold subHaar
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun e' v =>
    if e' = e then ∑ i : Axis N, shiftedDeriv R (a e) i v ^ 2
    else shiftedPacket R (a e') v ^ 2)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  have h1 : (∫ x : SUN N, (if e = e then ∑ i : Axis N, shiftedDeriv R (a e) i x ^ 2
      else shiftedPacket R (a e) x ^ 2) ∂sunHaar N) = capK (N := N) R / capMass (N := N) R := by
    simp only [ite_true]
    exact shiftedPacket_kinetic R hR (a e)
  have h2 : ∏ x ∈ Finset.univ.erase e,
      (∫ v : SUN N, (if x = e then ∑ i : Axis N, shiftedDeriv R (a e) i v ^ 2
        else shiftedPacket R (a x) v ^ 2) ∂sunHaar N) = 1 := by
    apply Finset.prod_eq_one
    intro x hx
    simp only [Finset.ne_of_mem_erase hx, ↓reduceIte]
    exact shiftedPacket_norm R hR (a x)
  rw [h1, h2, mul_one]

theorem integral_sub_peel {M : ℕ} {S : Finset (Fin M)} (e : {x : Fin M // x ∈ S})
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SubCfg N M S → E} (hF : Continuous F) :
    ∫ u, F u ∂subHaar N M S =
      ∫ v : SUN N, ∫ w : {x : {y : Fin M // y ∈ S} // x ≠ e} → SUN N,
        F (fun x => if h : x = e then v else w ⟨x, h⟩)
          ∂(Measure.pi fun _ => sunHaar N) ∂sunHaar N := by
  let q : {y : Fin M // y ∈ S} → Prop := fun x => x = e
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {y : Fin M // y ∈ S} => SUN N) q
  have hmp : MeasurePreserving eqv (subHaar N M S)
      ((Measure.pi fun _ : {x // q x} => sunHaar N).prod
        (Measure.pi fun _ : {x // ¬q x} => sunHaar N)) := by
    unfold subHaar
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : {y : Fin M // y ∈ S} => sunHaar N) q
  have h1 : ∫ u, F u ∂subHaar N M S =
      ∫ p, F (eqv.symm p) ∂((Measure.pi fun _ : {x // q x} => sunHaar N).prod
        (Measure.pi fun _ : {x // ¬q x} => sunHaar N)) := by
    have hh := hmp.integral_comp' (g := fun p => F (eqv.symm p))
    simpa only [MeasurableEquiv.symm_apply_apply] using hh
  rw [h1]
  have hcont : Continuous (fun p : ({x // q x} → SUN N) × ({x // ¬q x} → SUN N) =>
      F (eqv.symm p)) := by
    refine hF.comp (continuous_pi fun x => ?_)
    by_cases hx : x = e
    · have hf : (fun p : ({x // q x} → SUN N) × ({x // ¬q x} → SUN N) => eqv.symm p x) =
          fun p => p.1 ⟨x, hx⟩ := by
        funext p; simp [eqv, q, MeasurableEquiv.piEquivPiSubtypeProd,
          Equiv.piEquivPiSubtypeProd_symm_apply, hx]
      rw [hf]
      exact (continuous_apply (⟨x, hx⟩ : {z : {y : Fin M // y ∈ S} // q z})).comp continuous_fst
    · have hf : (fun p : ({x // q x} → SUN N) × ({x // ¬q x} → SUN N) => eqv.symm p x) =
          fun p => p.2 ⟨x, hx⟩ := by
        funext p; simp [eqv, q, MeasurableEquiv.piEquivPiSubtypeProd,
          Equiv.piEquivPiSubtypeProd_symm_apply, hx]
      rw [hf]
      exact (continuous_apply (⟨x, hx⟩ : {z : {y : Fin M // y ∈ S} // ¬q z})).comp continuous_snd
  rw [MeasureTheory.integral_prod _ (cint hcont)]
  let e1 : ({x : {y : Fin M // y ∈ S} // q x} → SUN N) ≃ᵐ SUN N :=
    MeasurableEquiv.piUnique (fun _ : {x // q x} => SUN N)
  have hmp1 : MeasurePreserving e1 (Measure.pi fun _ : {x // q x} => sunHaar N) (sunHaar N) :=
    MeasureTheory.measurePreserving_piUnique (fun _ : {x // q x} => sunHaar N)
  rw [← hmp1.integral_comp' (g := fun v : SUN N =>
    ∫ w : {x // ¬q x} → SUN N, F (fun x => if h : x = e then v else w ⟨x, h⟩)
      ∂(Measure.pi fun _ => sunHaar N))]
  congr 1; funext v
  congr 1; funext w
  congr 1; funext x
  by_cases hx : x = e
  · subst hx
    simp [eqv, q, e1, MeasurableEquiv.piEquivPiSubtypeProd]
    exact congrArg v (Subsingleton.elim _ _)
  · simp [eqv, q, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, hx]

theorem shiftedPacket_matrix_eval {R : ℝ} (a : SUN N) (inv : Bool) (i j : Fin N) :
    (∫ v : SUN N, ((shiftedPacket R a v ^ 2 : ℝ) : ℂ) *
        (if inv then (v⁻¹).val else v.val) i j ∂sunHaar N) =
      ((packetScalar N R : ℝ) : ℂ) * (if inv then (a⁻¹).val else a.val) i j := by
  have hshift := integral_mul_right_eq_self (μ := sunHaar N)
    (fun v : SUN N => ((shiftedPacket R a v ^ 2 : ℝ) : ℂ) *
      (if inv then (v⁻¹).val else v.val) i j) a
  rw [← hshift]
  have hsimp : ∀ v : SUN N, shiftedPacket R a (v * a) = shiftedPacket R 1 v := by
    intro v
    unfold shiftedPacket
    simp [mul_assoc]
  simp_rw [hsimp]
  cases inv
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul : (fun v : SUN N => ((shiftedPacket R 1 v ^ 2 : ℝ) : ℂ) * (v * a).val i j) =
        fun v => ∑ k : Fin N, (((shiftedPacket R 1 v ^ 2 : ℝ) : ℂ) * v.val i k) * a.val k j := by
      funext v
      change ((shiftedPacket R 1 v ^ 2 : ℝ) : ℂ) * (v.val * a.val) i j = _
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hmul, integral_finset_sum]
    · simp_rw [integral_mul_const]
      have hsc : ∀ k : Fin N,
          (∫ v : SUN N, ((shiftedPacket R 1 v ^ 2 : ℝ) : ℂ) * v.val i k ∂sunHaar N) =
            (((packetScalar N R : ℝ) : ℂ) • (1 : Mat N)) i k := fun k =>
        congrArg (fun A : Mat N => A i k) (packetMatrix_eq_scalar (N := N) R)
      simp_rw [hsc]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.smul_apply]
      · intro k _ hki
        simp [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hki)]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · intro k _
      exact cint (((Complex.continuous_ofReal.comp ((shiftedPacket_cont R 1).pow 2)).mul
        (continuous_entry_c i k)).mul continuous_const)
  · simp only [↓reduceIte]
    have hmul : (fun v : SUN N => ((shiftedPacket R 1 v ^ 2 : ℝ) : ℂ) * ((v * a)⁻¹).val i j) =
        fun v => ∑ k : Fin N, a.valᴴ i k * (((shiftedPacket R 1 v ^ 2 : ℝ) : ℂ) * (v⁻¹).val k j) := by
      funext v
      have hi : ((v * a)⁻¹).val = a.valᴴ * (v⁻¹).val := by
        rw [mul_inv_rev]; rfl
      rw [hi, Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hmul, integral_finset_sum]
    · simp_rw [integral_const_mul, packetMatrix_inv_eq_scalar]
      rw [Finset.sum_eq_single j]
      · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_comm]; rfl
      · intro k _ hkj
        simp [Matrix.smul_apply, Matrix.one_apply_ne hkj]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    · intro k _
      exact cint (continuous_const.mul ((Complex.continuous_ofReal.comp
        ((shiftedPacket_cont R 1).pow 2)).mul
        ((continuous_entry_c k j).comp continuous_inv)))

theorem wordHol_update_not_mem {M : ℕ} (w : List (SignedLink M)) (x : Cfg N M)
    (e : Fin M) (he : e ∉ w.map (·.link)) (v : SUN N) :
    wordHol w (Function.update x e v) = wordHol w x := by
  induction w with
  | nil => rfl
  | cons s ws ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at he
    have hse : s.eval (Function.update x e v) = s.eval x := by
      unfold SignedLink.eval
      rw [Function.update_of_ne (Ne.symm he.1)]
    change s.eval (Function.update x e v) * wordHol ws (Function.update x e v) =
      s.eval x * wordHol ws x
    rw [hse, ih he.2]

theorem wordHol_prodPacket_integral {M : ℕ} (S : Finset (Fin M)) {R : ℝ} (hR : 0 < R)
    (a : SubCfg N M S) (y : CompCfg N M S) :
    ∀ (w : List (SignedLink M)), (w.map (·.link)).Nodup → ∀ i j : Fin N,
      (∫ u, ((prodPacket R a u ^ 2 : ℝ) : ℂ) * (wordHol w (mergeCfg S u y)).val i j
          ∂subHaar N M S) =
        (((packetScalar N R) ^ wordHits w S : ℝ) : ℂ) * (wordHol w (mergeCfg S a y)).val i j
  | [], _, i, j => by
    have hnorm : (∫ u, ((prodPacket R a u ^ 2 : ℝ) : ℂ) ∂subHaar N M S) = 1 := by
      have hc : Integrable (fun u : SubCfg N M S => prodPacket R a u ^ 2) (subHaar N M S) :=
        cint ((continuous_prodPacket R a).pow 2)
      change ∫ u, Complex.ofRealCLM (prodPacket R a u ^ 2) ∂subHaar N M S = 1
      rw [Complex.ofRealCLM.integral_comp_comm hc]
      simp [Complex.ofRealCLM_apply, prodPacket_norm hR]
    simp only [wordHol, wordHits, List.foldr_nil, List.filter_nil, List.length_nil, pow_zero,
      Complex.ofReal_one, one_mul]
    rw [integral_mul_const, hnorm, one_mul]
  | s :: ws, hnodup, i, j => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hs_not_mem, hws_nodup⟩
    have hstep : ∀ u : SubCfg N M S,
        (wordHol (s :: ws) (mergeCfg S u y)).val i j =
          ∑ k : Fin N, (s.eval (mergeCfg S u y)).val i k *
            (wordHol ws (mergeCfg S u y)).val k j := by
      intro u
      change ((s.eval (mergeCfg S u y)).val * (wordHol ws (mergeCfg S u y)).val) i j = _
      rw [Matrix.mul_apply]
    by_cases hsS : s.link ∈ S
    · let e : {x : Fin M // x ∈ S} := ⟨s.link, hsS⟩
      have hhits : wordHits (s :: ws) S = wordHits ws S + 1 := by
        simp [wordHits, hsS]
      have hcont : Continuous (fun u : SubCfg N M S =>
          ((prodPacket R a u ^ 2 : ℝ) : ℂ) * (wordHol (s :: ws) (mergeCfg S u y)).val i j) :=
        (Complex.continuous_ofReal.comp ((continuous_prodPacket R a).pow 2)).mul
          ((continuous_entry_c i j).comp ((continuous_wordHol (s :: ws)).comp
            ((continuous_mergeCfg S).comp (continuous_id.prodMk continuous_const))))
      rw [integral_sub_peel e hcont]
      have hsplit (v : SUN N) (w' : {x : {y : Fin M // y ∈ S} // x ≠ e} → SUN N) :
          let u : SubCfg N M S := fun x => if h : x = e then v else w' ⟨x, h⟩
          ((prodPacket R a u ^ 2 : ℝ) : ℂ) * (wordHol (s :: ws) (mergeCfg S u y)).val i j =
          ∑ k : Fin N,
            (((shiftedPacket R (a e) v ^ 2 : ℝ) : ℂ) *
              (if s.inverse then (v⁻¹).val else v.val) i k) *
            (((∏ x ∈ Finset.univ.erase e, shiftedPacket R (a x) (u x) ^ 2 : ℝ) : ℂ) *
              (wordHol ws (mergeCfg S (Function.update u e (a e)) y)).val k j) := by
        intro u
        have hpp : prodPacket R a u ^ 2 =
            shiftedPacket R (a e) v ^ 2 *
              ∏ x ∈ Finset.univ.erase e, shiftedPacket R (a x) (u x) ^ 2 := by
          rw [prodPacket_sq_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
          have hue : u e = v := by simp [u]
          rw [hue]
        have hse : (s.eval (mergeCfg S u y)).val = if s.inverse then (v⁻¹).val else v.val := by
          unfold SignedLink.eval
          have hm : mergeCfg S u y s.link = v := by
            simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hsS, u, e]
          rw [hm]; cases s.inverse <;> rfl
        have hws_eq : wordHol ws (mergeCfg S u y) =
            wordHol ws (mergeCfg S (Function.update u e (a e)) y) := by
          have hupd : mergeCfg S (Function.update u e (a e)) y =
              Function.update (mergeCfg S u y) s.link (a e) := by
            funext m
            by_cases hm : m = s.link
            · subst hm
              simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hsS, e]
            · by_cases hmS : m ∈ S
              · have hne : (⟨m, hmS⟩ : {x // x ∈ S}) ≠ e := fun h => hm (congrArg Subtype.val h)
                simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hmS, hm, hne]
              · simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hmS, hm]
          rw [hupd, wordHol_update_not_mem ws _ s.link hs_not_mem]
        rw [hstep u, hpp, hse, hws_eq, Complex.ofReal_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
      simp_rw [hsplit]
      have hfactor (v : SUN N) :
          (∫ w' : {x : {y : Fin M // y ∈ S} // x ≠ e} → SUN N,
            ∑ k : Fin N,
              (((shiftedPacket R (a e) v ^ 2 : ℝ) : ℂ) *
                (if s.inverse then (v⁻¹).val else v.val) i k) *
              (((∏ x ∈ Finset.univ.erase e,
                  shiftedPacket R (a x) (if h : x = e then v else w' ⟨x, h⟩) ^ 2 : ℝ) : ℂ) *
                (wordHol ws (mergeCfg S (Function.update
                  (fun x => if h : x = e then v else w' ⟨x, h⟩) e (a e)) y)).val k j)
              ∂(Measure.pi fun _ => sunHaar N)) =
          ∑ k : Fin N,
            (((shiftedPacket R (a e) v ^ 2 : ℝ) : ℂ) *
              (if s.inverse then (v⁻¹).val else v.val) i k) *
            (∫ u : SubCfg N M S, ((prodPacket R a u ^ 2 : ℝ) : ℂ) *
              (wordHol ws (mergeCfg S u y)).val k j ∂subHaar N M S) := by
        have hci (k : Fin N) : Continuous (fun w' : {x : {y : Fin M // y ∈ S} // x ≠ e} → SUN N =>
            (((∏ x ∈ Finset.univ.erase e,
                shiftedPacket R (a x) (if h : x = e then v else w' ⟨x, h⟩) ^ 2 : ℝ) : ℂ) *
              (wordHol ws (mergeCfg S (Function.update
                (fun x => if h : x = e then v else w' ⟨x, h⟩) e (a e)) y)).val k j)) := by
          have h1 : Continuous (fun w' : {x : {y : Fin M // y ∈ S} // x ≠ e} → SUN N =>
              ∏ x ∈ Finset.univ.erase e,
                shiftedPacket R (a x) (if h : x = e then v else w' ⟨x, h⟩) ^ 2) := by
            refine continuous_finset_prod _ fun x hx => ?_
            have hne := Finset.ne_of_mem_erase hx
            simp only [hne, ↓reduceDIte]
            exact ((shiftedPacket_cont R (a x)).comp
              (continuous_apply (⟨x, hne⟩ : {z : {y : Fin M // y ∈ S} // z ≠ e}))).pow 2
          have h2 : Continuous (fun w' : {x : {y : Fin M // y ∈ S} // x ≠ e} → SUN N =>
              Function.update (fun x => if h : x = e then v else w' ⟨x, h⟩) e (a e)) := by
            refine continuous_pi fun x => ?_
            by_cases hx : x = e
            · subst hx; simp [continuous_const]
            · simp [hx]
              exact continuous_apply (⟨x, hx⟩ : {z : {y : Fin M // y ∈ S} // z ≠ e})
          exact (Complex.continuous_ofReal.comp h1).mul
            ((continuous_entry_c k j).comp ((continuous_wordHol ws).comp
              ((continuous_mergeCfg S).comp (h2.prodMk continuous_const))))
        rw [integral_finset_sum]
        · apply Finset.sum_congr rfl
          intro k _
          rw [integral_const_mul]
          congr 1
          have hcont_ws : Continuous (fun u : SubCfg N M S =>
              ((prodPacket R a u ^ 2 : ℝ) : ℂ) * (wordHol ws (mergeCfg S u y)).val k j) :=
            (Complex.continuous_ofReal.comp ((continuous_prodPacket R a).pow 2)).mul
              ((continuous_entry_c k j).comp ((continuous_wordHol ws).comp
                ((continuous_mergeCfg S).comp (continuous_id.prodMk continuous_const))))
          rw [integral_sub_peel e hcont_ws]
          have hinner (v' : SUN N) :
              (∫ w' : {x : {y : Fin M // y ∈ S} // x ≠ e} → SUN N,
                ((prodPacket R a (fun x => if h : x = e then v' else w' ⟨x, h⟩) ^ 2 : ℝ) : ℂ) *
                  (wordHol ws (mergeCfg S (fun x => if h : x = e then v' else w' ⟨x, h⟩) y)).val k j
                ∂(Measure.pi fun _ => sunHaar N)) =
              ((shiftedPacket R (a e) v' ^ 2 : ℝ) : ℂ) *
                (∫ w' : {x : {y : Fin M // y ∈ S} // x ≠ e} → SUN N,
                  (((∏ x ∈ Finset.univ.erase e,
                      shiftedPacket R (a x) (if h : x = e then v else w' ⟨x, h⟩) ^ 2 : ℝ) : ℂ) *
                    (wordHol ws (mergeCfg S (Function.update
                      (fun x => if h : x = e then v else w' ⟨x, h⟩) e (a e)) y)).val k j)
                  ∂(Measure.pi fun _ => sunHaar N)) := by
            rw [← integral_const_mul]
            congr 1; funext w'
            have hpp : prodPacket R a (fun x => if h : x = e then v' else w' ⟨x, h⟩) ^ 2 =
                shiftedPacket R (a e) v' ^ 2 *
                  ∏ x ∈ Finset.univ.erase e,
                    shiftedPacket R (a x) (if h : x = e then v else w' ⟨x, h⟩) ^ 2 := by
              rw [prodPacket_sq_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
              simp only [↓reduceDIte]
              congr 1
              apply Finset.prod_congr rfl
              intro x hx
              simp [Finset.ne_of_mem_erase hx]
            have hws_v : wordHol ws (mergeCfg S (fun x => if h : x = e then v' else w' ⟨x, h⟩) y) =
                wordHol ws (mergeCfg S (Function.update
                  (fun x => if h : x = e then v else w' ⟨x, h⟩) e (a e)) y) := by
              have hupd : mergeCfg S (Function.update
                  (fun x => if h : x = e then v else w' ⟨x, h⟩) e (a e)) y =
                  Function.update (mergeCfg S (fun x => if h : x = e then v' else w' ⟨x, h⟩) y)
                    s.link (a e) := by
                funext m
                by_cases hm : m = s.link
                · subst hm
                  simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hsS, e]
                · by_cases hmS : m ∈ S
                  · have hne : (⟨m, hmS⟩ : {x // x ∈ S}) ≠ e :=
                      fun h => hm (congrArg Subtype.val h)
                    simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hmS, hm, hne]
                  · simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hmS, hm]
              rw [hupd, wordHol_update_not_mem ws _ s.link hs_not_mem]
            rw [hpp, hws_v, Complex.ofReal_mul, mul_assoc]
          simp_rw [hinner]
          rw [integral_mul_const]
          have hnorm1 : (∫ v' : SUN N, ((shiftedPacket R (a e) v' ^ 2 : ℝ) : ℂ) ∂sunHaar N) = 1 := by
            have hc : Integrable (fun v' : SUN N => shiftedPacket R (a e) v' ^ 2) (sunHaar N) :=
              cint ((shiftedPacket_cont R (a e)).pow 2)
            change ∫ v' : SUN N, Complex.ofRealCLM (shiftedPacket R (a e) v' ^ 2) ∂sunHaar N = 1
            rw [Complex.ofRealCLM.integral_comp_comm hc]
            simp [Complex.ofRealCLM_apply, shiftedPacket_norm R hR]
          rw [hnorm1, one_mul]
        · intro k _
          exact cint (continuous_const.mul (hci k))
      simp_rw [hfactor]
      have hih (k : Fin N) := wordHol_prodPacket_integral S hR a y ws hws_nodup k j
      simp_rw [hih]
      rw [integral_finset_sum]
      · simp_rw [integral_mul_const, shiftedPacket_matrix_eval (a e) s.inverse]
        rw [hhits, pow_succ, Complex.ofReal_mul, hstep a, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        have hse_a : (s.eval (mergeCfg S a y)).val =
            if s.inverse then ((a e)⁻¹).val else (a e).val := by
          unfold SignedLink.eval
          have hm : mergeCfg S a y s.link = a e := by
            simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hsS, e]
          rw [hm]; cases s.inverse <;> rfl
        rw [hse_a]; ring
      · intro k _
        have hinv_c : Continuous (fun v : SUN N => (if s.inverse then (v⁻¹).val else v.val) i k) := by
          cases s.inverse
          · simpa using continuous_entry_c i k
          · exact (continuous_entry_c i k).comp continuous_inv
        exact cint (((Complex.continuous_ofReal.comp ((shiftedPacket_cont R (a e)).pow 2)).mul
          hinv_c).mul continuous_const)
    · have hhits : wordHits (s :: ws) S = wordHits ws S := by
        simp [wordHits, hsS]
      have hse_const (u : SubCfg N M S) :
          s.eval (mergeCfg S u y) = s.eval (mergeCfg S a y) := by
        unfold SignedLink.eval
        have hm : mergeCfg S u y s.link = mergeCfg S a y s.link := by
          simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hsS]
        rw [hm]
      have hrew : (fun u : SubCfg N M S =>
          ((prodPacket R a u ^ 2 : ℝ) : ℂ) * (wordHol (s :: ws) (mergeCfg S u y)).val i j) =
          fun u => ∑ k : Fin N, (s.eval (mergeCfg S a y)).val i k *
            (((prodPacket R a u ^ 2 : ℝ) : ℂ) * (wordHol ws (mergeCfg S u y)).val k j) := by
        funext u
        rw [hstep u, hse_const u, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hrew, integral_finset_sum]
      · simp_rw [integral_const_mul]
        have hih (k : Fin N) := wordHol_prodPacket_integral S hR a y ws hws_nodup k j
        simp_rw [hih]
        rw [hhits, hstep a, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
      · intro k _
        exact cint (continuous_const.mul
          ((Complex.continuous_ofReal.comp ((continuous_prodPacket R a).pow 2)).mul
            ((continuous_entry_c k j).comp ((continuous_wordHol ws).comp
              ((continuous_mergeCfg S).comp (continuous_id.prodMk continuous_const))))))

theorem plaquette_prodPacket_deficit_bound {M : ℕ} (S : Finset (Fin M)) {R : ℝ} (hR : 0 < R)
    (p : Plaquette M) (a : SubCfg N M S) (y : CompCfg N M S) :
    (∫ u, p.deficit (mergeCfg S u y) * prodPacket R a u ^ 2 ∂subHaar N M S) ≤
      p.deficit (mergeCfg S a y) + (wordHits p.word S : ℝ) * (R ^ 2 / (2 * (N : ℝ))) := by
  have hN : 0 < N := by have hh : 2 ≤ N := Fact.out; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htr : (∫ u, normTrace (p.hol (mergeCfg S u y)) * prodPacket R a u ^ 2 ∂subHaar N M S) =
      (packetScalar N R) ^ wordHits p.word S * normTrace (p.hol (mergeCfg S a y)) := by
    have hdiag (i : Fin N) :
        (∫ u, prodPacket R a u ^ 2 * ((p.hol (mergeCfg S u y)).val i i).re ∂subHaar N M S) =
          (packetScalar N R) ^ wordHits p.word S * ((p.hol (mergeCfg S a y)).val i i).re := by
      have hC := wordHol_prodPacket_integral S hR a y p.word p.word_nodup i i
      have hc : Integrable (fun u : SubCfg N M S =>
          ((prodPacket R a u ^ 2 : ℝ) : ℂ) * (wordHol p.word (mergeCfg S u y)).val i i)
          (subHaar N M S) :=
        cint ((Complex.continuous_ofReal.comp ((continuous_prodPacket R a).pow 2)).mul
          ((continuous_entry_c i i).comp ((continuous_wordHol p.word).comp
            ((continuous_mergeCfg S).comp (continuous_id.prodMk (continuous_const (y := y)))))))
      have hre := congrArg Complex.re hC
      change Complex.reCLM (∫ u, ((prodPacket R a u ^ 2 : ℝ) : ℂ) *
          (wordHol p.word (mergeCfg S u y)).val i i ∂subHaar N M S) = _ at hre
      rw [← Complex.reCLM.integral_comp_comm hc] at hre
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hre
      exact hre
    unfold normTrace Matrix.trace
    simp_rw [Matrix.diag_apply, div_eq_mul_inv, Complex.re_sum]
    have hrew : (fun u : SubCfg N M S =>
        (∑ i : Fin N, ((p.hol (mergeCfg S u y)).val i i).re) * (N : ℝ)⁻¹ * prodPacket R a u ^ 2) =
        fun u => (∑ i : Fin N, prodPacket R a u ^ 2 * ((p.hol (mergeCfg S u y)).val i i).re) *
          (N : ℝ)⁻¹ := by
      funext u
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hrew, integral_mul_const, integral_finset_sum]
    · simp_rw [hdiag, ← Finset.mul_sum]; ring
    · intro i _
      exact cint (((continuous_prodPacket R a).pow 2).mul
        (Complex.continuous_re.comp ((continuous_entry_c i i).comp
          ((continuous_wordHol p.word).comp
            ((continuous_mergeCfg S).comp (continuous_id.prodMk continuous_const))))))
  have hdef : (∫ u, p.deficit (mergeCfg S u y) * prodPacket R a u ^ 2 ∂subHaar N M S) =
      1 - (packetScalar N R) ^ wordHits p.word S * normTrace (p.hol (mergeCfg S a y)) := by
    have hrew : (fun u : SubCfg N M S => p.deficit (mergeCfg S u y) * prodPacket R a u ^ 2) =
        fun u => prodPacket R a u ^ 2 -
          normTrace (p.hol (mergeCfg S u y)) * prodPacket R a u ^ 2 := by
      funext u; unfold Plaquette.deficit; ring
    have hi1 : Integrable (fun u : SubCfg N M S => prodPacket R a u ^ 2) (subHaar N M S) :=
      cint ((continuous_prodPacket R a).pow 2)
    have hi2 : Integrable (fun u : SubCfg N M S =>
        normTrace (p.hol (mergeCfg S u y)) * prodPacket R a u ^ 2) (subHaar N M S) :=
      cint ((continuous_normTrace.comp ((continuous_wordHol p.word).comp
        ((continuous_mergeCfg S).comp (continuous_id.prodMk (continuous_const (y := y)))))).mul
        ((continuous_prodPacket R a).pow 2))
    rw [hrew, integral_sub hi1 hi2, prodPacket_norm hR, htr]
  rw [hdef]
  unfold Plaquette.deficit
  have hdiff : (1 - (packetScalar N R) ^ wordHits p.word S * normTrace (p.hol (mergeCfg S a y))) -
      (1 - normTrace (p.hol (mergeCfg S a y))) =
      (1 - (packetScalar N R) ^ wordHits p.word S) * normTrace (p.hol (mergeCfg S a y)) := by ring
  have habs : |(1 - (packetScalar N R) ^ wordHits p.word S) * normTrace (p.hol (mergeCfg S a y))| ≤
      (wordHits p.word S : ℝ) * (R ^ 2 / (2 * (N : ℝ))) := by
    rw [abs_mul]
    calc
      |1 - packetScalar N R ^ wordHits p.word S| * |normTrace (p.hol (mergeCfg S a y))|
          ≤ |1 - packetScalar N R ^ wordHits p.word S| * 1 :=
        mul_le_mul_of_nonneg_left (normTrace_abs _) (abs_nonneg _)
      _ = |1 - packetScalar N R ^ wordHits p.word S| := mul_one _
      _ ≤ (wordHits p.word S : ℝ) * (1 - packetScalar N R) :=
        abs_one_sub_pow_le (abs_packetScalar_le_one hR) _
      _ ≤ (wordHits p.word S : ℝ) * (R ^ 2 / (2 * (N : ℝ))) := by
        gcongr; linarith [packetScalar_ge (N := N) hR]
  linarith [(abs_le.mp habs).2]

theorem potential_prodPacket_bound {M P k : ℕ} (L : PlaquetteModel N M P)
    (hdeg : ∀ e, L.linkDegree e ≤ k) (S : Finset (Fin M)) {R : ℝ} (hR : 0 < R)
    (a : SubCfg N M S) (y : CompCfg N M S) :
    (∫ u, L.potential (mergeCfg S u y) * prodPacket R a u ^ 2 ∂subHaar N M S) ≤
      L.potential (mergeCfg S a y) + (S.card : ℝ) * (k : ℝ) * (R ^ 2 / (2 * (N : ℝ))) := by
  have hrew : (fun u : SubCfg N M S => L.potential (mergeCfg S u y) * prodPacket R a u ^ 2) =
      fun u => ∑ p : Fin P, (L.plaq p).deficit (mergeCfg S u y) * prodPacket R a u ^ 2 := by
    funext u; unfold PlaquetteModel.potential; rw [Finset.sum_mul]
  rw [hrew, integral_finset_sum]
  · calc
      ∑ p : Fin P, ∫ u, (L.plaq p).deficit (mergeCfg S u y) * prodPacket R a u ^ 2 ∂subHaar N M S
          ≤ ∑ p : Fin P, ((L.plaq p).deficit (mergeCfg S a y) +
              (wordHits (L.plaq p).word S : ℝ) * (R ^ 2 / (2 * (N : ℝ)))) :=
        Finset.sum_le_sum fun p _ => plaquette_prodPacket_deficit_bound S hR (L.plaq p) a y
      _ = L.potential (mergeCfg S a y) +
          (∑ p : Fin P, (wordHits (L.plaq p).word S : ℝ)) * (R ^ 2 / (2 * (N : ℝ))) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
      _ = L.potential (mergeCfg S a y) +
          ((∑ e ∈ S, L.linkDegree e : ℕ) : ℝ) * (R ^ 2 / (2 * (N : ℝ))) := by
        congr 2
        rw [← Nat.cast_sum, sum_wordHits_eq_sum_degree]
      _ ≤ L.potential (mergeCfg S a y) + (S.card : ℝ) * (k : ℝ) * (R ^ 2 / (2 * (N : ℝ))) := by
        have hsum_le : (∑ e ∈ S, L.linkDegree e : ℕ) ≤ S.card * k := by
          calc
            ∑ e ∈ S, L.linkDegree e ≤ ∑ _e ∈ S, k := Finset.sum_le_sum fun e _ => hdeg e
            _ = S.card * k := by simp
        have hcast : ((∑ e ∈ S, L.linkDegree e : ℕ) : ℝ) ≤ (S.card : ℝ) * (k : ℝ) := by
          exact_mod_cast hsum_le
        have hpos : 0 ≤ R ^ 2 / (2 * (N : ℝ)) := by positivity
        nlinarith
  · intro p _
    exact cint (((L.plaq p).continuous_deficit.comp
      ((continuous_mergeCfg S).comp (continuous_id.prodMk continuous_const))).mul
      ((continuous_prodPacket R a).pow 2))

def MultiLinkState.packetSub {M : ℕ} (R : ℝ) (hR : 0 < R) (S : Finset (Fin M))
    (a : SubCfg N M S) (φ : CompState N M S) : MultiLinkState N M where
  wave := fun x => prodPacket R a (fun e => x e.1) * φ.wave (fun e => x e.1)
  grad := fun e i x =>
    if h : e ∈ S then prodPacketDeriv R a ⟨e, h⟩ i (fun k => x k.1) * φ.wave (fun k => x k.1)
    else prodPacket R a (fun k => x k.1) * φ.grad ⟨e, h⟩ i (fun k => x k.1)
  cont := ((continuous_prodPacket R a).comp (continuous_pi fun e => continuous_apply e.1)).mul
    (φ.cont.comp (continuous_pi fun e => continuous_apply e.1))
  grad_cont := fun e i => by
    split_ifs with h
    · exact ((continuous_prodPacketDeriv R a ⟨e, h⟩ i).comp
        (continuous_pi fun k => continuous_apply k.1)).mul
        (φ.cont.comp (continuous_pi fun k => continuous_apply k.1))
    · exact ((continuous_prodPacket R a).comp
        (continuous_pi fun k => continuous_apply k.1)).mul
        ((φ.grad_cont ⟨e, h⟩ i).comp (continuous_pi fun k => continuous_apply k.1))
  deriv_eq := fun e i x => by
    split_ifs with h
    · have hfun : (fun t : ℝ => prodPacket R a (fun k => cfgRotate e i t x k.1) *
          φ.wave (fun k => cfgRotate e i t x k.1)) =
        fun t => prodPacket R a (Function.update (fun k => x k.1) ⟨e, h⟩ (axisPath N i t * x e)) *
          φ.wave (fun k => x k.1) := by
        funext t
        congr 1
        · congr 1; funext k
          by_cases hk : k = ⟨e, h⟩
          · subst hk; simp [cfgRotate]
          · have hne : k.1 ≠ e := fun heq => hk (Subtype.ext heq)
            simp [cfgRotate, Function.update_of_ne hne, Function.update_of_ne hk]
        · congr 1; funext k
          have hne : k.1 ≠ e := fun heq => k.2 (heq ▸ h)
          simp [cfgRotate, Function.update_of_ne hne]
      rw [hfun]
      exact (prodPacket_hasDeriv hR a (fun k => x k.1) ⟨e, h⟩ i).mul_const _
    · have hfun : (fun t : ℝ => prodPacket R a (fun k => cfgRotate e i t x k.1) *
          φ.wave (fun k => cfgRotate e i t x k.1)) =
        fun t => prodPacket R a (fun k => x k.1) *
          φ.wave (compRotate ⟨e, h⟩ i t (fun k => x k.1)) := by
        funext t
        congr 1
        · congr 1; funext k
          have hne : k.1 ≠ e := fun heq => h (heq ▸ k.2)
          simp [cfgRotate, Function.update_of_ne hne]
        · congr 1; funext k
          by_cases hk : k = ⟨e, h⟩
          · subst hk; simp [cfgRotate, compRotate]
          · have hne : k.1 ≠ e := fun heq => hk (Subtype.ext heq)
            simp [cfgRotate, compRotate, Function.update_of_ne hne, Function.update_of_ne hk]
      rw [hfun]
      exact (φ.deriv_eq ⟨e, h⟩ i (fun k => x k.1)).const_mul _

theorem packetSub_mass {M : ℕ} (R : ℝ) (hR : 0 < R) (S : Finset (Fin M))
    (a : SubCfg N M S) (φ : CompState N M S) :
    multiMass (MultiLinkState.packetSub R hR S a φ) = compMass φ := by
  unfold multiMass
  have hcw : Continuous (fun x : Cfg N M => (MultiLinkState.packetSub R hR S a φ).wave x ^ 2) :=
    (MultiLinkState.packetSub R hR S a φ).cont.pow 2
  rw [integral_cfg_split S hcw]
  have hfun (u : SubCfg N M S) (y : CompCfg N M S) :
      (MultiLinkState.packetSub R hR S a φ).wave (mergeCfg S u y) ^ 2 =
        prodPacket R a u ^ 2 * φ.wave y ^ 2 := by
    have h1 : (fun e : {x // x ∈ S} => mergeCfg S u y e.1) = u := by
      funext e; simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, e.2]
    have h2 : (fun e : {x // x ∉ S} => mergeCfg S u y e.1) = y := by
      funext e; simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, e.2]
    simp [MultiLinkState.packetSub, h1, h2, mul_pow]
  simp_rw [hfun, integral_const_mul, integral_mul_const, prodPacket_norm hR, one_mul]
  rfl

theorem packetSub_energy_bound {M P k : ℕ} (L : PlaquetteModel N M P)
    (hdeg : ∀ e, L.linkDegree e ≤ k) {κ J : ℝ} (hJ : 0 ≤ J)
    (R : ℝ) (hR : 0 < R) (S : Finset (Fin M)) (a : SubCfg N M S) (φ : CompState N M S) :
    multiEnergy L κ J (MultiLinkState.packetSub R hR S a φ) ≤
      frozenCompEnergy L κ J S a φ +
        (S.card : ℝ) * packetCost (N := N) κ J k R * compMass φ := by
  let f := MultiLinkState.packetSub R hR S a φ
  have hm1 (u : SubCfg N M S) (y : CompCfg N M S) :
      (fun e : {x // x ∈ S} => mergeCfg S u y e.1) = u := by
    funext e; simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, e.2]
  have hm2 (u : SubCfg N M S) (y : CompCfg N M S) :
      (fun e : {x // x ∉ S} => mergeCfg S u y e.1) = y := by
    funext e; simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, e.2]
  have hsubKin : subsetKin S f = (S.card : ℝ) * (capK (N := N) R / capMass (N := N) R) * compMass φ := by
    unfold subsetKin
    have heach (e : Fin M) (he : e ∈ S) :
        linkKin e f = (capK (N := N) R / capMass (N := N) R) * compMass φ := by
      unfold linkKin
      have hcg : Continuous (fun x : Cfg N M => ∑ i : Axis N, f.grad e i x ^ 2) :=
        continuous_finset_sum _ fun i _ => (f.grad_cont e i).pow 2
      rw [integral_cfg_split S hcg]
      have hpt (u : SubCfg N M S) (y : CompCfg N M S) :
          (∑ i : Axis N, f.grad e i (mergeCfg S u y) ^ 2) =
            (∑ i : Axis N, prodPacketDeriv R a ⟨e, he⟩ i u ^ 2) * φ.wave y ^ 2 := by
        simp [f, MultiLinkState.packetSub, he, hm1, hm2, mul_pow, Finset.sum_mul]
      simp_rw [hpt, integral_const_mul, integral_mul_const, prodPacket_linkKin hR]
      rfl
    rw [Finset.sum_congr rfl heach]
    simp [mul_assoc]
  have hcompKin : ∑ e ∈ Sᶜ, linkKin e f =
      ∑ e : {e : Fin M // e ∉ S}, ∫ y, ∑ i : Axis N, φ.grad e i y ^ 2 ∂compHaar N M S := by
    have heach (e : {e : Fin M // e ∉ S}) :
        linkKin e.1 f = ∫ y, ∑ i : Axis N, φ.grad e i y ^ 2 ∂compHaar N M S := by
      unfold linkKin
      have hcg : Continuous (fun x : Cfg N M => ∑ i : Axis N, f.grad e.1 i x ^ 2) :=
        continuous_finset_sum _ fun i _ => (f.grad_cont e.1 i).pow 2
      rw [integral_cfg_split S hcg]
      have hpt (u : SubCfg N M S) (y : CompCfg N M S) :
          (∑ i : Axis N, f.grad e.1 i (mergeCfg S u y) ^ 2) =
            prodPacket R a u ^ 2 * ∑ i : Axis N, φ.grad e i y ^ 2 := by
        simp [f, MultiLinkState.packetSub, e.2, hm1, hm2, mul_pow, Finset.mul_sum]
      simp_rw [hpt, integral_const_mul, integral_mul_const, prodPacket_norm hR, one_mul]
    rw [← Finset.sum_coe_sort Sᶜ]
    refine Finset.sum_bij (fun e _ => ⟨e.1, Finset.mem_compl.mp e.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro e1 _ e2 _ h
      exact Subtype.ext (congrArg (Subtype.val : {x : Fin M // x ∉ S} → Fin M) h)
    · intro b _; exact ⟨⟨b.1, Finset.mem_compl.mpr b.2⟩, Finset.mem_univ _, rfl⟩
    · intro e _; exact heach ⟨e.1, Finset.mem_compl.mp e.2⟩
  have hpot : (∫ x, L.potential x * f.wave x ^ 2 ∂cfgHaar N M) ≤
      (∫ y, L.potential (mergeCfg S a y) * φ.wave y ^ 2 ∂compHaar N M S) +
        ((S.card : ℝ) * (k : ℝ) * (R ^ 2 / (2 * (N : ℝ)))) * compMass φ := by
    have hcp : Continuous (fun x : Cfg N M => L.potential x * f.wave x ^ 2) :=
      L.continuous_potential.mul (f.cont.pow 2)
    rw [integral_cfg_split S hcp]
    have hpt (u : SubCfg N M S) (y : CompCfg N M S) :
        L.potential (mergeCfg S u y) * f.wave (mergeCfg S u y) ^ 2 =
          (L.potential (mergeCfg S u y) * prodPacket R a u ^ 2) * φ.wave y ^ 2 := by
      simp [f, MultiLinkState.packetSub, hm1, hm2, mul_pow, mul_assoc]
    simp_rw [hpt]
    have hjoint : Integrable (fun p : SubCfg N M S × CompCfg N M S =>
        (L.potential (mergeCfg S p.1 p.2) * prodPacket R a p.1 ^ 2) * φ.wave p.2 ^ 2)
        ((subHaar N M S).prod (compHaar N M S)) :=
      cint (((L.continuous_potential.comp (continuous_mergeCfg S)).mul
        (((continuous_prodPacket R a).comp continuous_fst).pow 2)).mul
        ((φ.cont.comp continuous_snd).pow 2))
    rw [integral_integral_swap hjoint]
    simp_rw [integral_mul_const]
    have hi_lhs : Integrable (fun y : CompCfg N M S =>
        (∫ u, L.potential (mergeCfg S u y) * prodPacket R a u ^ 2 ∂subHaar N M S) * φ.wave y ^ 2)
        (compHaar N M S) := by
      have hi := hjoint.integral_prod_right
      simpa only [integral_mul_const] using hi
    have hi_rhs : Integrable (fun y : CompCfg N M S =>
        (L.potential (mergeCfg S a y) + (S.card : ℝ) * (k : ℝ) * (R ^ 2 / (2 * (N : ℝ)))) *
          φ.wave y ^ 2) (compHaar N M S) :=
      cint (((L.continuous_potential.comp ((continuous_mergeCfg S).comp
        (continuous_const.prodMk continuous_id))).add continuous_const).mul (φ.cont.pow 2))
    have hmono := integral_mono hi_lhs hi_rhs
      (fun y => mul_le_mul_of_nonneg_right (potential_prodPacket_bound L hdeg S hR a y) (sq_nonneg _))
    have hadd : (fun y : CompCfg N M S =>
        (L.potential (mergeCfg S a y) + (S.card : ℝ) * (k : ℝ) * (R ^ 2 / (2 * (N : ℝ)))) *
          φ.wave y ^ 2) =
        fun y => L.potential (mergeCfg S a y) * φ.wave y ^ 2 +
          ((S.card : ℝ) * (k : ℝ) * (R ^ 2 / (2 * (N : ℝ)))) * φ.wave y ^ 2 := by
      funext y; ring
    have hi1 : Integrable (fun y : CompCfg N M S => L.potential (mergeCfg S a y) * φ.wave y ^ 2)
        (compHaar N M S) :=
      cint ((L.continuous_potential.comp ((continuous_mergeCfg S).comp
        (continuous_const.prodMk continuous_id))).mul (φ.cont.pow 2))
    have hi2 : Integrable (fun y : CompCfg N M S =>
        ((S.card : ℝ) * (k : ℝ) * (R ^ 2 / (2 * (N : ℝ)))) * φ.wave y ^ 2) (compHaar N M S) :=
      cint (continuous_const.mul (φ.cont.pow 2))
    rw [hadd, integral_add hi1 hi2, integral_const_mul] at hmono
    exact hmono
  have htot : totalKin f = subsetKin S f + ∑ e ∈ Sᶜ, linkKin e f := by
    unfold totalKin subsetKin
    exact (Finset.sum_add_sum_compl S (fun e => linkKin e f)).symm
  unfold multiEnergy frozenCompEnergy packetCost
  rw [htot, hsubKin, hcompKin]
  have hJmul := mul_le_mul_of_nonneg_left hpot hJ
  nlinarith

theorem multiBottom_le_frozenSub {M P k : ℕ} (L : PlaquetteModel N M P)
    (hdeg : ∀ e, L.linkDegree e ≤ k) {κ J : ℝ} (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (R : ℝ) (hR : 0 < R) (S : Finset (Fin M)) :
    multiBottom L κ J ≤ frozenSubBottom L κ J S +
      (S.card : ℝ) * packetCost (N := N) κ J k R := by
  have h : multiBottom L κ J - (S.card : ℝ) * packetCost (N := N) κ J k R ≤
      frozenSubBottom L κ J S := by
    apply le_csInf (frozenSubRayleigh_nonempty L κ J S)
    rintro v ⟨a, φ, hφ, rfl⟩
    have hu : multiBottom L κ J ≤
        multiEnergy L κ J (MultiLinkState.packetSub R hR S a φ) /
          multiMass (MultiLinkState.packetSub R hR S a φ) :=
      csInf_le (multiRayleigh_bdd L hκ hJ)
        ⟨MultiLinkState.packetSub R hR S a φ, by rwa [packetSub_mass], rfl⟩
    rw [packetSub_mass] at hu
    have htrial := div_le_div_of_nonneg_right
      (packetSub_energy_bound L hdeg (κ := κ) hJ R hR S a φ) hφ.le
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hφ)] at htrial
    linarith
  linarith

theorem packetCost_uniform_bound (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (κ J : ℝ), 0 < κ → 0 ≤ J →
      ∃ R : ℝ, 0 < R ∧ packetCost (N := N) κ J k R ≤
        C * Real.sqrt (κ * (κ + J * (k : ℝ))) := by
  obtain ⟨C, hC, hK⟩ := capK_over_mass_bound N
  refine ⟨C + 1, by linarith, ?_⟩
  intro k κ J hκ hJ
  let A : ℝ := κ + J * (k : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  let q := Real.sqrt (κ / A)
  have hq : 0 < q := Real.sqrt_pos.2 (div_pos hκ hA)
  let R := Real.sqrt q
  have hR : 0 < R := Real.sqrt_pos.2 hq
  refine ⟨R, hR, ?_⟩
  have hR2 : R ^ 2 = q := Real.sq_sqrt hq.le
  have hq2 : q ^ 2 = κ / A := Real.sq_sqrt (div_nonneg hκ.le hA.le)
  have hscale : A * q = Real.sqrt (κ * A) := by
    have hh : (A * q) ^ 2 = κ * A := by rw [mul_pow, hq2]; field_simp
    rw [← hh, Real.sqrt_sq (mul_nonneg hA.le hq.le)]
  have helectric : κ / q = A * q := by
    apply (div_eq_iff (ne_of_gt hq)).2
    rw [mul_assoc, ← pow_two, hq2]; field_simp
  have hk : capK (N := N) R / capMass (N := N) R ≤ C / R ^ 2 :=
    (div_le_iff₀ (capMass_pos (N := N) hR)).2 (hK R hR)
  have hkcost : κ * (capK (N := N) R / capMass (N := N) R) ≤ C * Real.sqrt (κ * A) := by
    calc
      _ ≤ κ * (C / R ^ 2) := mul_le_mul_of_nonneg_left hk hκ.le
      _ = C * (κ / q) := by rw [hR2]; ring
      _ = _ := by rw [helectric, hscale]
  have hn : (1 : ℝ) ≤ 2 * (N : ℝ) := by
    have hh : 2 ≤ N := Fact.out
    have hhh : (2 : ℝ) ≤ N := by exact_mod_cast hh
    linarith
  have hmag : J * (k : ℝ) * (R ^ 2 / (2 * (N : ℝ))) ≤ Real.sqrt (κ * A) := by
    rw [← hscale, hR2]
    have hq' : q / (2 * (N : ℝ)) ≤ q := by
      apply (div_le_iff₀ (by linarith : 0 < 2 * (N : ℝ))).2
      nlinarith
    calc
      _ ≤ J * (k : ℝ) * q := mul_le_mul_of_nonneg_left hq' (by positivity)
      _ ≤ A * q := by gcongr; dsimp [A]; linarith
  unfold packetCost
  dsimp [A] at hkcost hmag
  nlinarith

theorem simultaneous_freezing_uniform (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M P k : ℕ} (L : PlaquetteModel N M P),
      (∀ e, L.linkDegree e ≤ k) → ∀ (κ J : ℝ), 0 < κ → 0 ≤ J →
      ∀ (S : Finset (Fin M)) (f : MultiLinkState N M),
        κ * subsetKin S f ≤ multiEnergy L κ J f - multiBottom L κ J * multiMass f +
          C * (S.card : ℝ) * Real.sqrt (κ * (κ + J * (k : ℝ))) * multiMass f := by
  obtain ⟨C, hC, hcost⟩ := packetCost_uniform_bound N
  refine ⟨C, hC, ?_⟩
  intro M P k L hdeg κ J hκ hJ S f
  obtain ⟨R, hR, hRcost⟩ := hcost k κ J hκ hJ
  have h1 := multiEnergy_ge_frozenSub L hκ.le hJ S f
  have h2 := multiBottom_le_frozenSub L hdeg hκ.le hJ R hR S
  have h3 : multiBottom L κ J ≤ frozenSubBottom L κ J S +
      C * (S.card : ℝ) * Real.sqrt (κ * (κ + J * (k : ℝ))) := by
    have hSc : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 (multiMass_nonneg f)
  nlinarith

theorem complex_simultaneous_freezing_uniform (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M P k : ℕ} (L : PlaquetteModel N M P),
      (∀ e, L.linkDegree e ≤ k) → ∀ (κ J : ℝ), 0 < κ → 0 ≤ J →
      ∀ (S : Finset (Fin M)) (f : ComplexMultiState N M),
        κ * complexSubsetKin S f ≤
          complexMultiEnergy L κ J f - complexMultiBottom L κ J * complexMultiMass f +
          C * (S.card : ℝ) * Real.sqrt (κ * (κ + J * (k : ℝ))) * complexMultiMass f := by
  obtain ⟨C, hC, h⟩ := simultaneous_freezing_uniform N
  refine ⟨C, hC, ?_⟩
  intro M P k L hdeg κ J hκ hJ S f
  have h1 := h L hdeg κ J hκ hJ S f.re
  have h2 := h L hdeg κ J hκ hJ S f.im
  rw [complexMultiBottom_eq_real L hκ.le hJ]
  unfold complexSubsetKin complexMultiEnergy complexMultiMass
  nlinarith

theorem weak_coupling_simultaneous_freezing (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M P k : ℕ} (L : PlaquetteModel N M P),
      (∀ e, L.linkDegree e ≤ k) → ∀ (g : ℝ), 0 < g → g ≤ 1 →
      ∀ (S : Finset (Fin M)) (f : ComplexMultiState N M),
        g ^ 2 * complexSubsetKin S f ≤
          complexMultiEnergy L (g ^ 2) (g ^ 2)⁻¹ f -
            complexMultiBottom L (g ^ 2) (g ^ 2)⁻¹ * complexMultiMass f +
          C * (S.card : ℝ) * Real.sqrt (1 + (k : ℝ)) * complexMultiMass f := by
  obtain ⟨C, hC, h⟩ := complex_simultaneous_freezing_uniform N
  refine ⟨C, hC, ?_⟩
  intro M P k L hdeg g hg0 hg1 S f
  have hκ : 0 < g ^ 2 := by positivity
  have hJ : 0 ≤ (g ^ 2)⁻¹ := by positivity
  have hmain := h L hdeg (g ^ 2) (g ^ 2)⁻¹ hκ hJ S f
  have hsqrt : Real.sqrt (g ^ 2 * (g ^ 2 + (g ^ 2)⁻¹ * (k : ℝ))) ≤ Real.sqrt (1 + (k : ℝ)) := by
    apply Real.sqrt_le_sqrt
    have hmul : g ^ 2 * (g ^ 2 + (g ^ 2)⁻¹ * (k : ℝ)) = g ^ 4 + (k : ℝ) := by
      have hgne : g ^ 2 ≠ 0 := hκ.ne'
      field_simp
    rw [hmul]
    have hg4 : g ^ 4 ≤ 1 := by
      have h1 : g ^ 2 ≤ 1 := by nlinarith
      nlinarith
    linarith
  have hnn : 0 ≤ C * (S.card : ℝ) * complexMultiMass f := by
    have hm : 0 ≤ complexMultiMass f :=
      add_nonneg (multiMass_nonneg f.re) (multiMass_nonneg f.im)
    positivity
  have hle : C * (S.card : ℝ) * Real.sqrt (g ^ 2 * (g ^ 2 + (g ^ 2)⁻¹ * (k : ℝ))) *
      complexMultiMass f ≤ C * (S.card : ℝ) * Real.sqrt (1 + (k : ℝ)) * complexMultiMass f := by
    have := mul_le_mul_of_nonneg_left hsqrt hnn
    linarith
  linarith

theorem ground_energy_linear_volume (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M P k : ℕ} (L : PlaquetteModel N M P),
      (∀ e, L.linkDegree e ≤ k) → ∀ (κ J : ℝ), 0 < κ → 0 ≤ J →
        multiBottom L κ J ≤ C * (M : ℝ) * Real.sqrt (κ * (κ + J * (k : ℝ))) := by
  obtain ⟨C, hC, hcost⟩ := packetCost_uniform_bound N
  refine ⟨C, hC, ?_⟩
  intro M P k L hdeg κ J hκ hJ
  obtain ⟨R, hR, hRcost⟩ := hcost k κ J hκ hJ
  let S : Finset (Fin M) := Finset.univ
  let a : SubCfg N M S := fun _ => 1
  let φ : CompState N M S := CompState.constant N M S
  have htrial := packetSub_energy_bound L hdeg (κ := κ) hJ R hR S a φ
  have hmass : multiMass (MultiLinkState.packetSub R hR S a φ) = 1 := by
    rw [packetSub_mass, compMass_constant]
  have hfroz : frozenCompEnergy L κ J S a φ = 0 := by
    unfold frozenCompEnergy
    have hcomp_empty : IsEmpty {e : Fin M // e ∉ S} := ⟨fun e => e.2 (Finset.mem_univ e.1)⟩
    have hkin : ∑ e : {e : Fin M // e ∉ S}, ∫ y, ∑ i : Axis N, φ.grad e i y ^ 2 ∂compHaar N M S = 0 :=
      Finset.sum_eq_zero fun e _ => (hcomp_empty.false e).elim
    have hpot : ∀ y : CompCfg N M S, L.potential (mergeCfg S a y) = 0 := by
      intro y
      have heq : mergeCfg S a y = fun _ => (1 : SUN N) := by
        funext e; simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, S, a]
      rw [heq, L.potential_one]
    simp [hpot]
  have hbot : multiBottom L κ J ≤ multiEnergy L κ J (MultiLinkState.packetSub R hR S a φ) /
      multiMass (MultiLinkState.packetSub R hR S a φ) :=
    csInf_le (multiRayleigh_bdd L hκ.le hJ) ⟨MultiLinkState.packetSub R hR S a φ,
      by rw [hmass]; norm_num, rfl⟩
  rw [hmass, div_one] at hbot
  rw [hfroz, zero_add, compMass_constant, mul_one] at htrial
  have hSc : (S.card : ℝ) = (M : ℝ) := by simp [S]
  rw [hSc] at htrial
  have hM : (0 : ℝ) ≤ (M : ℝ) := by positivity
  calc
    multiBottom L κ J ≤ (M : ℝ) * packetCost (N := N) κ J k R := hbot.trans htrial
    _ ≤ (M : ℝ) * (C * Real.sqrt (κ * (κ + J * (k : ℝ)))) :=
      mul_le_mul_of_nonneg_left hRcost hM
    _ = C * (M : ℝ) * Real.sqrt (κ * (κ + J * (k : ℝ))) := by ring

end Digitization.MultiLinkForm
