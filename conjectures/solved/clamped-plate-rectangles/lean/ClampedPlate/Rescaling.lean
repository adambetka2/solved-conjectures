module

public import ClampedPlate.Statement
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff

namespace ClampedPlate

def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  openBox (fun _ : Fin d => (1 : ℝ))

lemma mem_openBox_iff {d : ℕ} {a : Fin d → ℝ} {x : Fin d → ℝ} :
    x ∈ openBox a ↔ ∀ i : Fin d, -(a i / 2) < x i ∧ x i < a i / 2 := by
  simp [openBox, Set.mem_Ioo]

lemma isOpen_openBox {d : ℕ} (a : Fin d → ℝ) : IsOpen (openBox a) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

lemma measurableSet_openBox {d : ℕ} (a : Fin d → ℝ) : MeasurableSet (openBox a) :=
  (isOpen_openBox a).measurableSet

lemma contDiff_partialDeriv {d : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin d) :
    ContDiff ℝ ∞ (partialDeriv i u) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (m := ∞) (by simp)
  change ContDiff ℝ ∞ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) ∘ fderiv ℝ u)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp hfd

lemma partialDeriv_zero {d : ℕ} (i : Fin d) :
    partialDeriv i (0 : (Fin d → ℝ) → ℝ) = 0 := by
  ext x
  simp [partialDeriv]

lemma secondPartial_zero {d : ℕ} (i j : Fin d) :
    secondPartial i j (0 : (Fin d → ℝ) → ℝ) = 0 := by
  ext x
  simp [secondPartial, partialDeriv_zero, partialDeriv]

lemma integral_add_three {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x + g x + h x) ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + (∫ x, h x ∂μ) := by
  have hfg : Integrable (fun x => f x + g x) μ := hf.add hg
  rw [integral_add hfg hh, integral_add hf hg]

lemma sInf_image_mul_left {c : ℝ} (hc : 0 < c) (S : Set ℝ) :
    sInf ((c * ·) '' S) = c * sInf S := by
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddBelow S
    · have hne' : ((c * ·) '' S).Nonempty := hne.image _
      have hbdd' : BddBelow ((c * ·) '' S) := by
        rcases hbdd with ⟨m, hm⟩
        exact ⟨c * m, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hm hx) (le_of_lt hc)⟩
      apply le_antisymm
      · have hinv : sInf ((c * ·) '' S) * c⁻¹ ≤ sInf S := by
          apply le_csInf hne
          intro x hx
          have h1 : sInf ((c * ·) '' S) ≤ c * x := csInf_le hbdd' ⟨x, hx, rfl⟩
          have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos.mpr hc))
          have h3 : c * x * c⁻¹ = x := by field_simp [ne_of_gt hc]
          linarith
        have h2 := mul_le_mul_of_nonneg_left hinv (le_of_lt hc)
        have h3 : c * (sInf ((c * ·) '' S) * c⁻¹) = sInf ((c * ·) '' S) := by
          field_simp [ne_of_gt hc]
        linarith
      · apply le_csInf hne'
        rintro _ ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le hbdd hx) (le_of_lt hc)
    · have hnb' : ¬ BddBelow ((c * ·) '' S) := by
        intro ⟨m, hm⟩
        apply hbdd
        refine ⟨m * c⁻¹, fun x hx => ?_⟩
        have h1 : m ≤ c * x := hm ⟨x, hx, rfl⟩
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos.mpr hc))
        have h3 : c * x * c⁻¹ = x := by field_simp [ne_of_gt hc]
        linarith
      rw [Real.sInf_of_not_bddBelow hnb', Real.sInf_of_not_bddBelow hbdd, mul_zero]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.image_empty, Real.sInf_empty, mul_zero]

lemma IsTestFun.contDiff {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) : ContDiff ℝ ∞ u := hu.1

lemma IsTestFun.hasCompactSupport {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) : HasCompactSupport u := hu.2.1

lemma IsTestFun.tsupport_subset {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) : tsupport u ⊆ Ω := hu.2.2

lemma IsTestFun.continuous {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) : Continuous u := hu.contDiff.continuous

lemma IsTestFun.differentiable {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) : Differentiable ℝ u := hu.contDiff.differentiable (by simp)

lemma IsTestFun.eq_zero_of_notMem {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) {x : Fin d → ℝ} (hx : x ∉ Ω) : u x = 0 := by
  by_contra hne
  exact hx (hu.tsupport_subset (subset_tsupport u hne))

lemma IsTestFun.zero {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    IsTestFun Ω (fun _ : Fin d → ℝ => (0 : ℝ)) := by
  refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
  simp [tsupport]

lemma IsTestFun.add {d : ℕ} {Ω : Set (Fin d → ℝ)} {u v : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) (hv : IsTestFun Ω v) : IsTestFun Ω (fun x => u x + v x) := by
  refine ⟨hu.contDiff.add hv.contDiff, hu.hasCompactSupport.add hv.hasCompactSupport, ?_⟩
  exact (tsupport_add (f := u) (g := v)).trans (Set.union_subset hu.tsupport_subset hv.tsupport_subset)

lemma IsTestFun.smul {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (c : ℝ) (hu : IsTestFun Ω u) : IsTestFun Ω (fun x => c * u x) := by
  refine ⟨contDiff_const.mul hu.contDiff, hu.hasCompactSupport.mul_left, ?_⟩
  exact (tsupport_mul_subset_right (f := fun _ => c) (g := u)).trans hu.tsupport_subset

lemma IsTestFun.sub {d : ℕ} {Ω : Set (Fin d → ℝ)} {u v : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) (hv : IsTestFun Ω v) : IsTestFun Ω (fun x => u x - v x) := by
  simpa [sub_eq_add_neg] using hu.add (hv.smul (-1))

lemma IsTestFun.finset_sum {d : ℕ} {ι : Type*} {Ω : Set (Fin d → ℝ)}
    (s : Finset ι) (f : ι → (Fin d → ℝ) → ℝ) (hf : ∀ k ∈ s, IsTestFun Ω (f k)) :
    IsTestFun Ω (fun x => ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsTestFun.zero Ω
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
      simpa [Finset.sum_insert ha] using h1.add h2

lemma tsupport_partialDeriv_subset {d : ℕ} (i : Fin d) (u : (Fin d → ℝ) → ℝ) :
    tsupport (partialDeriv i u) ⊆ tsupport u := by
  have hsub : Function.support (partialDeriv i u) ⊆ tsupport u := by
    intro x hx
    by_contra hnot
    have hopen : IsOpen (tsupport u)ᶜ := (isClosed_tsupport u).isOpen_compl
    have hev : u =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hf : fderiv ℝ u x = 0 := by
      rw [hev.fderiv_eq]
      simp
    exact hx (by simp [partialDeriv, hf])
  exact closure_minimal hsub (isClosed_tsupport u)

lemma IsTestFun.partialDeriv {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) (i : Fin d) : IsTestFun Ω (ClampedPlate.partialDeriv i u) := by
  refine ⟨contDiff_partialDeriv hu.contDiff i, ?_,
    (tsupport_partialDeriv_subset i u).trans hu.tsupport_subset⟩
  exact HasCompactSupport.of_support_subset_isCompact hu.hasCompactSupport
    (subset_closure.trans (tsupport_partialDeriv_subset i u))

lemma IsTestFun.secondPartial {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) (i j : Fin d) : IsTestFun Ω (ClampedPlate.secondPartial i j u) :=
  (hu.partialDeriv j).partialDeriv i

lemma IsTestFun.laplacian {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) : IsTestFun Ω (ClampedPlate.laplacian u) :=
  IsTestFun.finset_sum Finset.univ (fun i => ClampedPlate.secondPartial i i u)
    fun i _ => hu.secondPartial i i

lemma IsTestFun.integrable {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) : Integrable u :=
  hu.continuous.integrable_of_hasCompactSupport hu.hasCompactSupport

lemma IsTestFun.integrable_mul {d : ℕ} {Ω : Set (Fin d → ℝ)} {u v : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) (hv : IsTestFun Ω v) : Integrable (fun x => u x * v x) :=
  (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hu.hasCompactSupport.mul_right

lemma IsTestFun.integrable_sq {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) : Integrable (fun x => (u x) ^ 2) := by
  simpa [sq] using hu.integrable_mul hu

lemma IsTestFun.integrable_gradSq {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) : Integrable (gradSq u) :=
  integrable_finsetSum Finset.univ fun i _ => (hu.partialDeriv i).integrable_sq

lemma integral_on_eq_integral_of_tsupport_subset {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℝ} (hΩ : MeasurableSet Ω) (hsub : tsupport f ⊆ Ω) :
    ∫ x in Ω, f x = ∫ x, f x := by
  rw [← integral_indicator hΩ]
  congr 1
  ext x
  by_cases hx : x ∈ Ω
  · simp [hx]
  · simp only [Set.indicator_of_notMem hx]
    symm
    exact image_eq_zero_of_notMem_tsupport fun hmem => hx (hsub hmem)

lemma IsTestFun.integral_sq_on_eq {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hΩ : MeasurableSet Ω) (hu : IsTestFun Ω u) :
    ∫ x in Ω, (u x) ^ 2 = ∫ x, (u x) ^ 2 := by
  apply integral_on_eq_integral_of_tsupport_subset hΩ
  have hsub : Function.support (fun x => (u x) ^ 2) ⊆ tsupport u := by
    intro x hx
    exact subset_tsupport u (by intro h0; apply hx; simp [h0])
  exact (closure_minimal hsub (isClosed_tsupport u)).trans hu.tsupport_subset

lemma IsTestFun.integral_laplacian_sq_on_eq {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hΩ : MeasurableSet Ω) (hu : IsTestFun Ω u) :
    ∫ x in Ω, (ClampedPlate.laplacian u x) ^ 2 = ∫ x, (ClampedPlate.laplacian u x) ^ 2 :=
  hu.laplacian.integral_sq_on_eq hΩ

lemma IsTestFun.integral_gradSq_on_eq {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hΩ : MeasurableSet Ω) (hu : IsTestFun Ω u) :
    ∫ x in Ω, gradSq u x = ∫ x, gradSq u x := by
  simp only [gradSq]
  rw [integral_finsetSum _ (fun i _ => (hu.partialDeriv i).integrable_sq.integrableOn),
    integral_finsetSum _ (fun i _ => (hu.partialDeriv i).integrable_sq)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (hu.partialDeriv i).integral_sq_on_eq hΩ

lemma partialDeriv_add {d : ℕ} (i : Fin d) {u v : (Fin d → ℝ) → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (x : Fin d → ℝ) :
    partialDeriv i (fun y => u y + v y) x = partialDeriv i u x + partialDeriv i v x := by
  simp only [partialDeriv]
  rw [show (fun y => u y + v y) = u + v from rfl, fderiv_add (hu x) (hv x)]
  simp

lemma partialDeriv_smul {d : ℕ} (i : Fin d) (c : ℝ) {u : (Fin d → ℝ) → ℝ}
    (hu : Differentiable ℝ u) (x : Fin d → ℝ) :
    partialDeriv i (fun y => c * u y) x = c * partialDeriv i u x := by
  simp only [partialDeriv]
  rw [show (fun y => c * u y) = c • u from rfl, fderiv_const_smul (hu x) c]
  simp

lemma partialDeriv_sub {d : ℕ} (i : Fin d) {u v : (Fin d → ℝ) → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (x : Fin d → ℝ) :
    partialDeriv i (fun y => u y - v y) x = partialDeriv i u x - partialDeriv i v x := by
  simp only [partialDeriv]
  rw [show (fun y => u y - v y) = u - v from rfl, fderiv_sub (hu x) (hv x)]
  simp

lemma secondPartial_add {d : ℕ} (i j : Fin d) {u v : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : Fin d → ℝ) :
    secondPartial i j (fun y => u y + v y) x = secondPartial i j u x + secondPartial i j v x := by
  have h1 : partialDeriv j (fun y => u y + v y) = fun y => partialDeriv j u y + partialDeriv j v y :=
    funext fun y => partialDeriv_add j (hu.differentiable (by simp)) (hv.differentiable (by simp)) y
  have hdu : Differentiable ℝ (partialDeriv j u) := (contDiff_partialDeriv hu j).differentiable (by simp)
  have hdv : Differentiable ℝ (partialDeriv j v) := (contDiff_partialDeriv hv j).differentiable (by simp)
  simp only [secondPartial, h1]
  exact partialDeriv_add i hdu hdv x

lemma secondPartial_smul {d : ℕ} (i j : Fin d) (c : ℝ) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (x : Fin d → ℝ) :
    secondPartial i j (fun y => c * u y) x = c * secondPartial i j u x := by
  have h1 : partialDeriv j (fun y => c * u y) = fun y => c * partialDeriv j u y :=
    funext fun y => partialDeriv_smul j c (hu.differentiable (by simp)) y
  have hdu : Differentiable ℝ (partialDeriv j u) := (contDiff_partialDeriv hu j).differentiable (by simp)
  simp only [secondPartial, h1]
  exact partialDeriv_smul i c hdu x

lemma secondPartial_sub {d : ℕ} (i j : Fin d) {u v : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : Fin d → ℝ) :
    secondPartial i j (fun y => u y - v y) x = secondPartial i j u x - secondPartial i j v x := by
  have h1 : partialDeriv j (fun y => u y - v y) = fun y => partialDeriv j u y - partialDeriv j v y :=
    funext fun y => partialDeriv_sub j (hu.differentiable (by simp)) (hv.differentiable (by simp)) y
  have hdu : Differentiable ℝ (partialDeriv j u) := (contDiff_partialDeriv hu j).differentiable (by simp)
  have hdv : Differentiable ℝ (partialDeriv j v) := (contDiff_partialDeriv hv j).differentiable (by simp)
  simp only [secondPartial, h1]
  exact partialDeriv_sub i hdu hdv x

lemma hasDerivAt_update {d : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : Differentiable ℝ u)
    (x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (Function.update x i s))
      (partialDeriv i u (Function.update x i t)) t := by
  have hline : HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i (1 : ℝ)) t := by
    rw [hasDerivAt_pi]
    intro k
    by_cases hk : k = i
    · subst hk
      simpa using hasDerivAt_id' t
    · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using hasDerivAt_const t (x k)
  exact (hu (Function.update x i t)).hasFDerivAt.comp_hasDerivAt t hline

lemma hasDerivAt_insertNth {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ} (hu : Differentiable ℝ u)
    (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (i.insertNth (α := fun _ => ℝ) s y))
      (partialDeriv i u (i.insertNth (α := fun _ => ℝ) t y)) t := by
  have hupd : ∀ s : ℝ, i.insertNth (α := fun _ => ℝ) s y =
      Function.update (i.insertNth (α := fun _ => ℝ) t y) i s := by
    intro s; ext k
    by_cases hk : k = i
    · subst hk; simp
    · rw [Function.update_of_ne hk]
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simp
  have hfun : (fun s : ℝ => u (i.insertNth (α := fun _ => ℝ) s y)) =
      fun s : ℝ => u (Function.update (i.insertNth (α := fun _ => ℝ) t y) i s) :=
    funext fun s => congrArg u (hupd s)
  rw [hfun]
  have h := hasDerivAt_update hu (i.insertNth (α := fun _ => ℝ) t y) i t
  rwa [← hupd t] at h

lemma secondPartial_comm {d : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (i j : Fin d) (x : Fin d → ℝ) :
    secondPartial i j u x = secondPartial j i u x := by
  have hsymm := (hu.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have heq : ∀ a b : Fin d,
      secondPartial a b u x = fderiv ℝ (fderiv ℝ u) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    have hcomp :=
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))).hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    have hfun : partialDeriv b u = (ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))) ∘ (fderiv ℝ u) := rfl
    simp only [secondPartial, partialDeriv, hfun, hcomp]
    rfl
  rw [heq i j, heq j i]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

lemma integral_eq_integral_piFinSuccAbove {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin (n + 1)) (f : (Fin (n + 1) → ℝ) → E) (hf : Integrable f) :
    ∫ x, f x = ∫ y : Fin n → ℝ, ∫ t : ℝ, f (i.insertNth (α := fun _ => ℝ) t y) := by
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  rw [← hmp.integral_comp']
  have hint : Integrable (fun p : ℝ × (Fin n → ℝ) => f (i.insertNth (α := fun _ => ℝ) p.1 p.2))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have := hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.mpr hf
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Function.comp_def] using this
  have hsymm := integral_prod_symm (fun p : ℝ × (Fin n → ℝ) => f (i.insertNth (α := fun _ => ℝ) p.1 p.2)) hint
  rw [← Measure.volume_eq_prod] at hsymm
  simpa [MeasurableEquiv.piFinSuccAbove_symm_apply] using hsymm

lemma integral_mul_partialDeriv {d : ℕ} {Ω : Set (Fin d → ℝ)} {u v : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) (hv : IsTestFun Ω v) (i : Fin d) :
    ∫ x, u x * partialDeriv i v x = - ∫ x, partialDeriv i u x * v x := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
      rw [integral_eq_integral_piFinSuccAbove i _ (hu.integrable_mul (hv.partialDeriv i)),
        integral_eq_integral_piFinSuccAbove i _ ((hu.partialDeriv i).integrable_mul hv),
        ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have hcont_line : Continuous (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y) := by
        rw [continuous_pi_iff]
        intro k
        by_cases hk : k = i
        · subst hk
          have : (fun t : ℝ => k.insertNth (α := fun _ => ℝ) t y k) = id := funext fun t => by simp
          rw [this]; exact continuous_id
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          simpa using continuous_const
      have hslice_cs : ∀ {w : (Fin (n + 1) → ℝ) → ℝ}, IsTestFun Ω w →
          HasCompactSupport (fun t : ℝ => w (i.insertNth (α := fun _ => ℝ) t y)) := by
        intro w hw
        have hbound : ∃ R : ℝ, tsupport w ⊆ Metric.closedBall 0 R :=
          hw.hasCompactSupport.isBounded.subset_closedBall 0
        rcases hbound with ⟨R, hR⟩
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
        intro t ht
        have hmem : i.insertNth (α := fun _ => ℝ) t y ∈ tsupport w := subset_tsupport w ht
        have hball : ‖i.insertNth (α := fun _ => ℝ) t y‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have hle : |t| ≤ R := by
          have := norm_le_pi_norm (i.insertNth (α := fun _ => ℝ) t y) i
          simpa [Real.norm_eq_abs] using this.trans hball
        exact abs_le.mp hle
      have hslice_int : ∀ {w₁ w₂ : (Fin (n + 1) → ℝ) → ℝ}, IsTestFun Ω w₁ → IsTestFun Ω w₂ →
          Integrable (fun t : ℝ => w₁ (i.insertNth (α := fun _ => ℝ) t y) * w₂ (i.insertNth (α := fun _ => ℝ) t y)) := by
        intro w₁ w₂ hw₁ hw₂
        exact ((hw₁.continuous.comp hcont_line).mul (hw₂.continuous.comp hcont_line)).integrable_of_hasCompactSupport
          (hslice_cs hw₁).mul_right
      exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun t _ => hasDerivAt_insertNth hu.differentiable i y t)
        (fun t _ => hasDerivAt_insertNth hv.differentiable i y t)
        (hslice_int hu (hv.partialDeriv i))
        (hslice_int (hu.partialDeriv i) hv)
        (hslice_int hu hv)

lemma integral_secondPartial_diag_mul {d : ℕ} {Ω : Set (Fin d → ℝ)} {u v : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) (hv : IsTestFun Ω v) (i j : Fin d) :
    ∫ x, secondPartial i i u x * secondPartial j j v x =
      ∫ x, secondPartial i j u x * secondPartial i j v x := by
  have h1 : ∫ x, secondPartial i i u x * secondPartial j j v x =
      - ∫ x, partialDeriv i u x * partialDeriv i (secondPartial j j v) x := by
    have h := integral_mul_partialDeriv (hu.partialDeriv i) (hv.secondPartial j j) i
    have hswap : ∫ x, secondPartial i i u x * secondPartial j j v x =
        ∫ x, partialDeriv i (partialDeriv i u) x * secondPartial j j v x := rfl
    linarith [h, hswap]
  have hcomm : ∀ x, partialDeriv i (secondPartial j j v) x =
      partialDeriv j (secondPartial i j v) x := by
    intro x
    have h1' : partialDeriv i (partialDeriv j (partialDeriv j v)) x =
        secondPartial i j (partialDeriv j v) x := rfl
    have h2' : secondPartial i j (partialDeriv j v) x =
        secondPartial j i (partialDeriv j v) x :=
      secondPartial_comm (hv.partialDeriv j).contDiff i j x
    exact h1'.trans h2'
  have h2 : ∫ x, partialDeriv i u x * partialDeriv i (secondPartial j j v) x =
      - ∫ x, secondPartial j i u x * secondPartial i j v x := by
    simp_rw [hcomm]
    exact integral_mul_partialDeriv (hu.partialDeriv i) (hv.secondPartial i j) j
  rw [h1, h2, neg_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [secondPartial_comm hu.contDiff j i x]

lemma integral_laplacian_sq {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) :
    ∫ x, (laplacian u x) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x, (secondPartial i j u x) ^ 2 := by
  have hexp : ∀ x, (laplacian u x) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, secondPartial i i u x * secondPartial j j u x := by
    intro x
    simp only [laplacian, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => (hu.secondPartial i i).integrable_mul (hu.secondPartial j j)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hu.secondPartial i i).integrable_mul (hu.secondPartial j j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [sq] using integral_secondPartial_diag_mul hu hu i j

def rescaleTestFun {d : ℕ} (a : Fin d → ℝ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  u (fun i => a i * x i)

def scaleMap {d : ℕ} (a : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => a i • ContinuousLinearMap.proj i

lemma scaleMap_apply {d : ℕ} (a : Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    scaleMap a x i = a i * x i := by
  simp [scaleMap]

lemma scaleMap_comp_inv {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, a i ≠ 0) (x : Fin d → ℝ) :
    scaleMap a (scaleMap (fun i => (a i)⁻¹) x) = x := by
  ext i
  simp only [scaleMap_apply]
  exact mul_inv_cancel_left₀ (ha i) (x i)

lemma scaleMap_inv_comp {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, a i ≠ 0) (x : Fin d → ℝ) :
    scaleMap (fun i => (a i)⁻¹) (scaleMap a x) = x := by
  ext i
  simp only [scaleMap_apply]
  exact inv_mul_cancel_left₀ (ha i) (x i)

lemma IsTestFun.rescale {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (openBox a) u) : IsTestFun (unitCube d) (rescaleTestFun a u) := by
  have ha_ne : ∀ i, a i ≠ 0 := fun i => ne_of_gt (ha i)
  let hhomeo : Homeomorph (Fin d → ℝ) (Fin d → ℝ) :=
    { toFun := scaleMap a
      invFun := scaleMap (fun i => (a i)⁻¹)
      left_inv := scaleMap_inv_comp ha_ne
      right_inv := scaleMap_comp_inv ha_ne
      continuous_toFun := (scaleMap a).continuous
      continuous_invFun := (scaleMap (fun i => (a i)⁻¹)).continuous }
  refine ⟨hu.contDiff.comp (scaleMap a).contDiff, ?_, ?_⟩
  · have hcoe : rescaleTestFun a u = u ∘ hhomeo := funext fun _ => rfl
    rw [hcoe]
    exact hu.hasCompactSupport.comp_homeomorph hhomeo
  · intro x hx
    have hcont : Continuous (scaleMap a) := (scaleMap a).continuous
    have hmem : scaleMap a x ∈ tsupport u := by
      have hsub : tsupport (u ∘ scaleMap a) ⊆ (scaleMap a) ⁻¹' tsupport u :=
        closure_minimal (fun y hy => subset_tsupport u hy)
          ((isClosed_tsupport u).preimage hcont)
      exact hsub hx
    have hbox := hu.tsupport_subset hmem
    rw [unitCube, mem_openBox_iff]
    rw [mem_openBox_iff] at hbox
    intro i
    have hi := hbox i
    have hai : 0 < a i := ha i
    simp only [scaleMap_apply] at hi
    constructor
    · nlinarith
    · nlinarith

lemma IsTestFun.unscale {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) {U : (Fin d → ℝ) → ℝ}
    (hU : IsTestFun (unitCube d) U) : IsTestFun (openBox a) (rescaleTestFun (fun i => (a i)⁻¹) U) := by
  have ha_ne : ∀ i, a i ≠ 0 := fun i => ne_of_gt (ha i)
  let hhomeo : Homeomorph (Fin d → ℝ) (Fin d → ℝ) :=
    { toFun := scaleMap (fun i => (a i)⁻¹)
      invFun := scaleMap a
      left_inv := scaleMap_comp_inv ha_ne
      right_inv := scaleMap_inv_comp ha_ne
      continuous_toFun := (scaleMap (fun i => (a i)⁻¹)).continuous
      continuous_invFun := (scaleMap a).continuous }
  refine ⟨hU.contDiff.comp (scaleMap (fun i => (a i)⁻¹)).contDiff, ?_, ?_⟩
  · have hcoe : rescaleTestFun (fun i => (a i)⁻¹) U = U ∘ hhomeo := funext fun _ => rfl
    rw [hcoe]
    exact hU.hasCompactSupport.comp_homeomorph hhomeo
  · intro x hx
    have hsub : tsupport (U ∘ scaleMap (fun i => (a i)⁻¹)) ⊆
        (scaleMap (fun i => (a i)⁻¹)) ⁻¹' tsupport U :=
      closure_minimal (fun y hy => subset_tsupport U hy)
        ((isClosed_tsupport U).preimage (scaleMap (fun i => (a i)⁻¹)).continuous)
    have hbox := hU.tsupport_subset (hsub hx)
    rw [unitCube, mem_openBox_iff] at hbox
    rw [mem_openBox_iff]
    intro i
    have hi := hbox i
    have hai : 0 < a i := ha i
    simp only [scaleMap_apply] at hi
    have hmul : (a i)⁻¹ * x i * a i = x i := by field_simp [ha_ne i]
    constructor
    · nlinarith [hi.1, hmul]
    · nlinarith [hi.2, hmul]

lemma partialDeriv_rescale {d : ℕ} (a : Fin d → ℝ) {u : (Fin d → ℝ) → ℝ}
    (hu : Differentiable ℝ u) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (rescaleTestFun a u) x = a i * partialDeriv i u (fun k => a k * x k) := by
  have heq : rescaleTestFun a u = u ∘ scaleMap a := rfl
  simp only [partialDeriv, heq]
  rw [fderiv_comp x (hu (scaleMap a x)) (scaleMap a).differentiableAt]
  have hmap : fderiv ℝ (scaleMap a) x (Pi.single i (1 : ℝ)) = a i • Pi.single i (1 : ℝ) := by
    rw [(scaleMap a).fderiv]
    ext k
    by_cases hk : k = i
    · subst hk; simp [scaleMap]
    · simp [scaleMap, Pi.single_eq_of_ne hk]
  simp only [ContinuousLinearMap.comp_apply, hmap, map_smul, smul_eq_mul]
  rfl

lemma secondPartial_rescale {d : ℕ} (a : Fin d → ℝ) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (i j : Fin d) (x : Fin d → ℝ) :
    secondPartial i j (rescaleTestFun a u) x =
      a i * a j * secondPartial i j u (fun k => a k * x k) := by
  have h1 : partialDeriv j (rescaleTestFun a u) = fun y => a j * rescaleTestFun a (partialDeriv j u) y :=
    funext fun y => partialDeriv_rescale a (hu.differentiable (by simp)) j y
  have hdu : Differentiable ℝ (partialDeriv j u) := (contDiff_partialDeriv hu j).differentiable (by simp)
  have hres : Differentiable ℝ (rescaleTestFun a (partialDeriv j u)) :=
    hdu.comp (scaleMap a).differentiable
  simp only [secondPartial, h1]
  rw [partialDeriv_smul i (a j) hres x, partialDeriv_rescale a hdu i x]
  ring

lemma integral_comp_scale {d : ℕ} (a : Fin d → ℝ) (ha : ∀ i, 0 < a i)
    (f : (Fin d → ℝ) → ℝ) :
    ∫ x : Fin d → ℝ, f (fun i => a i * x i) = (∏ i : Fin d, a i)⁻¹ * ∫ y : Fin d → ℝ, f y := by
  have ha_ne : ∀ i, a i ≠ 0 := fun i => ne_of_gt (ha i)
  have hdet_val : LinearMap.det (scaleMap a : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = ∏ i : Fin d, a i := by
    have hdiag : (scaleMap a : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
        Matrix.mulVecLin (Matrix.diagonal a) := by
      ext x i
      simp [scaleMap, Matrix.mulVec_diagonal]
    rw [hdiag, Matrix.det_mulVecLin, Matrix.det_diagonal]
  have hprod_pos : 0 < ∏ i : Fin d, a i := Finset.prod_pos fun i _ => ha i
  have hdet_ne : LinearMap.det (scaleMap a : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 := by
    rw [hdet_val]; exact ne_of_gt hprod_pos
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin d → ℝ)) hdet_ne
  let hhomeo : Homeomorph (Fin d → ℝ) (Fin d → ℝ) :=
    { toFun := scaleMap a
      invFun := scaleMap (fun i => (a i)⁻¹)
      left_inv := scaleMap_inv_comp ha_ne
      right_inv := scaleMap_comp_inv ha_ne
      continuous_toFun := (scaleMap a).continuous
      continuous_invFun := (scaleMap (fun i => (a i)⁻¹)).continuous }
  have hemb : MeasurableEmbedding (⇑(scaleMap a : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) := by
    have hcoe : (⇑(scaleMap a : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) = ⇑hhomeo := funext fun _ => rfl
    rw [hcoe]
    exact hhomeo.measurableEmbedding
  have h1 := hemb.integral_map (μ := (volume : Measure (Fin d → ℝ))) (g := f)
  rw [hmap, integral_smul_measure] at h1
  have hdet_abs : |(LinearMap.det (scaleMap a : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))⁻¹| =
      (∏ i : Fin d, a i)⁻¹ := by
    rw [hdet_val, abs_of_pos (inv_pos.mpr hprod_pos)]
  rw [hdet_abs, ENNReal.toReal_ofReal (le_of_lt (inv_pos.mpr hprod_pos)), smul_eq_mul] at h1
  exact h1.symm

lemma integral_sq_unscaled {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {u : (Fin d → ℝ) → ℝ} (_hu : IsTestFun (openBox a) u) :
    ∫ x, (u x) ^ 2 = (∏ i : Fin d, a i) * ∫ x, (rescaleTestFun a u x) ^ 2 := by
  have hprod_pos : 0 < ∏ i : Fin d, a i := Finset.prod_pos fun i _ => ha i
  have h := integral_comp_scale a ha (fun y => (u y) ^ 2)
  change ∫ x, (rescaleTestFun a u x) ^ 2 = (∏ i : Fin d, a i)⁻¹ * ∫ y, (u y) ^ 2 at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hprod_pos), one_mul]

lemma integral_partialDeriv_sq_unscaled {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {u : (Fin d → ℝ) → ℝ} (hu : IsTestFun (openBox a) u) (i : Fin d) :
    ∫ x, (partialDeriv i u x) ^ 2 =
      (∏ k : Fin d, a k) * (a i ^ 2)⁻¹ * ∫ x, (partialDeriv i (rescaleTestFun a u) x) ^ 2 := by
  have hprod_pos : 0 < ∏ k : Fin d, a k := Finset.prod_pos fun k _ => ha k
  have hai_ne : a i ≠ 0 := ne_of_gt (ha i)
  have hpd : (fun x => (partialDeriv i (rescaleTestFun a u) x) ^ 2) =
      fun x => a i ^ 2 * (partialDeriv i u (fun k => a k * x k)) ^ 2 := by
    ext x
    rw [partialDeriv_rescale a hu.differentiable i x]
    ring
  rw [hpd, integral_const_mul, integral_comp_scale a ha (fun y => (partialDeriv i u y) ^ 2)]
  field_simp [ne_of_gt hprod_pos, hai_ne]

lemma integral_secondPartial_sq_unscaled {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {u : (Fin d → ℝ) → ℝ} (hu : IsTestFun (openBox a) u) (i j : Fin d) :
    ∫ x, (secondPartial i j u x) ^ 2 =
      (∏ k : Fin d, a k) * (a i ^ 2)⁻¹ * (a j ^ 2)⁻¹ *
        ∫ x, (secondPartial i j (rescaleTestFun a u) x) ^ 2 := by
  have hprod_pos : 0 < ∏ k : Fin d, a k := Finset.prod_pos fun k _ => ha k
  have hai_ne : a i ≠ 0 := ne_of_gt (ha i)
  have haj_ne : a j ≠ 0 := ne_of_gt (ha j)
  have hsp : (fun x => (secondPartial i j (rescaleTestFun a u) x) ^ 2) =
      fun x => (a i ^ 2 * a j ^ 2) * (secondPartial i j u (fun k => a k * x k)) ^ 2 := by
    ext x
    rw [secondPartial_rescale a hu.contDiff i j x]
    ring
  rw [hsp, integral_const_mul, integral_comp_scale a ha (fun y => (secondPartial i j u y) ^ 2)]
  field_simp [ne_of_gt hprod_pos, hai_ne, haj_ne]

lemma integral_laplacian_sq_unscaled {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {u : (Fin d → ℝ) → ℝ} (hu : IsTestFun (openBox a) u) :
    ∫ x, (laplacian u x) ^ 2 =
      (∏ k : Fin d, a k) *
        ∑ i : Fin d, ∑ j : Fin d,
          (a i ^ 2)⁻¹ * (a j ^ 2)⁻¹ * ∫ x, (secondPartial i j (rescaleTestFun a u) x) ^ 2 := by
  rw [integral_laplacian_sq hu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_secondPartial_sq_unscaled ha hu i j]
  ring

lemma integral_gradSq_unscaled {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {u : (Fin d → ℝ) → ℝ} (hu : IsTestFun (openBox a) u) :
    ∫ x, gradSq u x =
      (∏ k : Fin d, a k) *
        ∑ i : Fin d, (a i ^ 2)⁻¹ * ∫ x, (partialDeriv i (rescaleTestFun a u) x) ^ 2 := by
  simp only [gradSq]
  rw [integral_finsetSum _ (fun i _ => (hu.partialDeriv i).integrable_sq), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_partialDeriv_sq_unscaled ha hu i]
  ring

lemma clampedPlateEigenvalue_scale {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {c : ℝ} (hc : 0 < c) :
    clampedPlateEigenvalue (fun i => c * a i) = (c ^ 4)⁻¹ * clampedPlateEigenvalue a := by
  have hca : ∀ i, 0 < c * a i := fun i => mul_pos hc (ha i)
  have hc4_pos : 0 < c ^ 4 := pow_pos hc 4
  set S₁ : Set ℝ := { r : ℝ | ∃ u : (Fin d → ℝ) → ℝ,
    IsTestFun (openBox (fun i => c * a i)) u ∧
    (0 < ∫ x in openBox (fun i => c * a i), (u x) ^ 2) ∧
    r = (∫ x in openBox (fun i => c * a i), (laplacian u x) ^ 2) /
        (∫ x in openBox (fun i => c * a i), (u x) ^ 2) }
  set S₂ : Set ℝ := { r : ℝ | ∃ u : (Fin d → ℝ) → ℝ,
    IsTestFun (openBox a) u ∧
    (0 < ∫ x in openBox a, (u x) ^ 2) ∧
    r = (∫ x in openBox a, (laplacian u x) ^ 2) /
        (∫ x in openBox a, (u x) ^ 2) }
  change sInf S₁ = (c ^ 4)⁻¹ * sInf S₂
  have hset : S₁ = ((c ^ 4)⁻¹ * ·) '' S₂ := by
    ext r
    simp only [Set.mem_image, S₁, S₂, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, hpos, rfl⟩
      let v : (Fin d → ℝ) → ℝ := rescaleTestFun (fun _ => c) u
      have hv_test : IsTestFun (openBox a) v := by
        have hv_eq : v = rescaleTestFun (fun i => (a i)⁻¹) (rescaleTestFun (fun i => c * a i) u) := by
          ext x
          simp only [v, rescaleTestFun]
          congr 1; ext i
          have hai : a i ≠ 0 := ne_of_gt (ha i)
          field_simp [hai]
        rw [hv_eq]; exact (hu.rescale hca).unscale ha
      have hU_eq : rescaleTestFun a v = rescaleTestFun (fun i => c * a i) u := by
        ext x; simp only [v, rescaleTestFun]; congr 1; ext i; ring
      have hnum_u : ∫ x in openBox (fun i => c * a i), (laplacian u x) ^ 2 =
          (∏ k : Fin d, (c * a k)) * ∑ i : Fin d, ∑ j : Fin d,
            ((c * a i) ^ 2)⁻¹ * ((c * a j) ^ 2)⁻¹ *
              ∫ x, (secondPartial i j (rescaleTestFun (fun i => c * a i) u) x) ^ 2 := by
        rw [hu.integral_laplacian_sq_on_eq (measurableSet_openBox _),
          integral_laplacian_sq_unscaled hca hu]
      have hden_u : ∫ x in openBox (fun i => c * a i), (u x) ^ 2 =
          (∏ k : Fin d, (c * a k)) * ∫ x, (rescaleTestFun (fun i => c * a i) u x) ^ 2 := by
        rw [hu.integral_sq_on_eq (measurableSet_openBox _), integral_sq_unscaled hca hu]
      have hnum_v : ∫ x in openBox a, (laplacian v x) ^ 2 =
          (∏ k : Fin d, a k) * ∑ i : Fin d, ∑ j : Fin d,
            (a i ^ 2)⁻¹ * (a j ^ 2)⁻¹ *
              ∫ x, (secondPartial i j (rescaleTestFun (fun i => c * a i) u) x) ^ 2 := by
        rw [hv_test.integral_laplacian_sq_on_eq (measurableSet_openBox _),
          integral_laplacian_sq_unscaled ha hv_test, hU_eq]
      have hden_v : ∫ x in openBox a, (v x) ^ 2 =
          (∏ k : Fin d, a k) * ∫ x, (rescaleTestFun (fun i => c * a i) u x) ^ 2 := by
        rw [hv_test.integral_sq_on_eq (measurableSet_openBox _), integral_sq_unscaled ha hv_test, hU_eq]
      have hprod_ca : 0 < ∏ k : Fin d, (c * a k) := Finset.prod_pos fun k _ => hca k
      have hprod_a : 0 < ∏ k : Fin d, a k := Finset.prod_pos fun k _ => ha k
      have hpos_U : 0 < ∫ x, (rescaleTestFun (fun i => c * a i) u x) ^ 2 := by
        rw [hden_u] at hpos
        exact pos_of_mul_pos_right hpos (le_of_lt hprod_ca)
      have hpos_v : 0 < ∫ x in openBox a, (v x) ^ 2 := by
        rw [hden_v]; exact mul_pos hprod_a hpos_U
      refine ⟨(∫ x in openBox a, (laplacian v x) ^ 2) / (∫ x in openBox a, (v x) ^ 2),
        ⟨v, hv_test, hpos_v, rfl⟩, ?_⟩
      rw [hnum_u, hden_u, hnum_v, hden_v]
      have hsum_eq :
          ∑ i : Fin d, ∑ j : Fin d,
            ((c * a i) ^ 2)⁻¹ * ((c * a j) ^ 2)⁻¹ *
              ∫ x, (secondPartial i j (rescaleTestFun (fun i => c * a i) u) x) ^ 2 =
          (c ^ 4)⁻¹ * ∑ i : Fin d, ∑ j : Fin d,
            (a i ^ 2)⁻¹ * (a j ^ 2)⁻¹ *
              ∫ x, (secondPartial i j (rescaleTestFun (fun i => c * a i) u) x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc_ne : c ≠ 0 := ne_of_gt hc
        have hai : a i ≠ 0 := ne_of_gt (ha i)
        have haj : a j ≠ 0 := ne_of_gt (ha j)
        field_simp [hc_ne, hai, haj]
      rw [hsum_eq]
      field_simp [ne_of_gt hprod_ca, ne_of_gt hprod_a, ne_of_gt hpos_U]
    · rintro ⟨r', ⟨v, hv, hpos_v, rfl⟩, rfl⟩
      let u : (Fin d → ℝ) → ℝ := rescaleTestFun (fun _ => c⁻¹) v
      have hu_test : IsTestFun (openBox (fun i => c * a i)) u := by
        have hu_eq : u = rescaleTestFun (fun i => (c * a i)⁻¹) (rescaleTestFun a v) := by
          ext x
          simp only [u, rescaleTestFun]
          congr 1; ext i
          have hai : a i ≠ 0 := ne_of_gt (ha i)
          have hc_ne : c ≠ 0 := ne_of_gt hc
          field_simp [hai, hc_ne]
        rw [hu_eq]; exact (hv.rescale ha).unscale hca
      have hU_eq : rescaleTestFun (fun i => c * a i) u = rescaleTestFun a v := by
        ext x; simp only [u, rescaleTestFun]; congr 1; ext i
        have hc_ne : c ≠ 0 := ne_of_gt hc
        field_simp [hc_ne]
      have hnum_u : ∫ x in openBox (fun i => c * a i), (laplacian u x) ^ 2 =
          (∏ k : Fin d, (c * a k)) * ∑ i : Fin d, ∑ j : Fin d,
            ((c * a i) ^ 2)⁻¹ * ((c * a j) ^ 2)⁻¹ *
              ∫ x, (secondPartial i j (rescaleTestFun a v) x) ^ 2 := by
        rw [hu_test.integral_laplacian_sq_on_eq (measurableSet_openBox _),
          integral_laplacian_sq_unscaled hca hu_test, hU_eq]
      have hden_u : ∫ x in openBox (fun i => c * a i), (u x) ^ 2 =
          (∏ k : Fin d, (c * a k)) * ∫ x, (rescaleTestFun a v x) ^ 2 := by
        rw [hu_test.integral_sq_on_eq (measurableSet_openBox _),
          integral_sq_unscaled hca hu_test, hU_eq]
      have hnum_v : ∫ x in openBox a, (laplacian v x) ^ 2 =
          (∏ k : Fin d, a k) * ∑ i : Fin d, ∑ j : Fin d,
            (a i ^ 2)⁻¹ * (a j ^ 2)⁻¹ *
              ∫ x, (secondPartial i j (rescaleTestFun a v) x) ^ 2 := by
        rw [hv.integral_laplacian_sq_on_eq (measurableSet_openBox _),
          integral_laplacian_sq_unscaled ha hv]
      have hden_v : ∫ x in openBox a, (v x) ^ 2 =
          (∏ k : Fin d, a k) * ∫ x, (rescaleTestFun a v x) ^ 2 := by
        rw [hv.integral_sq_on_eq (measurableSet_openBox _), integral_sq_unscaled ha hv]
      have hprod_ca : 0 < ∏ k : Fin d, (c * a k) := Finset.prod_pos fun k _ => hca k
      have hprod_a : 0 < ∏ k : Fin d, a k := Finset.prod_pos fun k _ => ha k
      have hpos_U : 0 < ∫ x, (rescaleTestFun a v x) ^ 2 := by
        rw [hden_v] at hpos_v
        exact pos_of_mul_pos_right hpos_v (le_of_lt hprod_a)
      have hpos_u : 0 < ∫ x in openBox (fun i => c * a i), (u x) ^ 2 := by
        rw [hden_u]; exact mul_pos hprod_ca hpos_U
      refine ⟨u, hu_test, hpos_u, ?_⟩
      rw [hnum_u, hden_u, hnum_v, hden_v]
      have hsum_eq :
          ∑ i : Fin d, ∑ j : Fin d,
            ((c * a i) ^ 2)⁻¹ * ((c * a j) ^ 2)⁻¹ *
              ∫ x, (secondPartial i j (rescaleTestFun a v) x) ^ 2 =
          (c ^ 4)⁻¹ * ∑ i : Fin d, ∑ j : Fin d,
            (a i ^ 2)⁻¹ * (a j ^ 2)⁻¹ *
              ∫ x, (secondPartial i j (rescaleTestFun a v) x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc_ne : c ≠ 0 := ne_of_gt hc
        have hai : a i ≠ 0 := ne_of_gt (ha i)
        have haj : a j ≠ 0 := ne_of_gt (ha j)
        field_simp [hc_ne, hai, haj]
      rw [hsum_eq]
      field_simp [ne_of_gt hprod_ca, ne_of_gt hprod_a, ne_of_gt hpos_U]
  rw [hset]
  exact sInf_image_mul_left (inv_pos.mpr hc4_pos) S₂

lemma clampedBucklingEigenvalue_scale {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {c : ℝ} (hc : 0 < c) :
    clampedBucklingEigenvalue (fun i => c * a i) = (c ^ 2)⁻¹ * clampedBucklingEigenvalue a := by
  have hca : ∀ i, 0 < c * a i := fun i => mul_pos hc (ha i)
  have hc2_pos : 0 < c ^ 2 := pow_pos hc 2
  have hc2_inv_nonneg : 0 ≤ (c ^ 2)⁻¹ := le_of_lt (inv_pos.mpr hc2_pos)
  set S₁ : Set ℝ := { r : ℝ | ∃ u : (Fin d → ℝ) → ℝ,
    IsTestFun (openBox (fun i => c * a i)) u ∧
    (0 < ∫ x in openBox (fun i => c * a i), gradSq u x) ∧
    r = (∫ x in openBox (fun i => c * a i), (laplacian u x) ^ 2) /
        (∫ x in openBox (fun i => c * a i), gradSq u x) }
  set S₂ : Set ℝ := { r : ℝ | ∃ u : (Fin d → ℝ) → ℝ,
    IsTestFun (openBox a) u ∧
    (0 < ∫ x in openBox a, gradSq u x) ∧
    r = (∫ x in openBox a, (laplacian u x) ^ 2) /
        (∫ x in openBox a, gradSq u x) }
  change sInf S₁ = (c ^ 2)⁻¹ * sInf S₂
  have hset : S₁ = ((c ^ 2)⁻¹ * ·) '' S₂ := by
    ext r
    simp only [Set.mem_image, S₁, S₂, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, hpos, rfl⟩
      let v : (Fin d → ℝ) → ℝ := rescaleTestFun (fun _ => c) u
      have hv_test : IsTestFun (openBox a) v := by
        have hv_eq : v = rescaleTestFun (fun i => (a i)⁻¹) (rescaleTestFun (fun i => c * a i) u) := by
          ext x; simp only [v, rescaleTestFun]; congr 1; ext i
          have hai : a i ≠ 0 := ne_of_gt (ha i)
          field_simp [hai]
        rw [hv_eq]; exact (hu.rescale hca).unscale ha
      have hU_eq : rescaleTestFun a v = rescaleTestFun (fun i => c * a i) u := by
        ext x; simp only [v, rescaleTestFun]; congr 1; ext i; ring
      have hnum_u : ∫ x in openBox (fun i => c * a i), (laplacian u x) ^ 2 =
          (∏ k : Fin d, (c * a k)) * ∑ i : Fin d, ∑ j : Fin d,
            ((c * a i) ^ 2)⁻¹ * ((c * a j) ^ 2)⁻¹ *
              ∫ x, (secondPartial i j (rescaleTestFun (fun i => c * a i) u) x) ^ 2 := by
        rw [hu.integral_laplacian_sq_on_eq (measurableSet_openBox _),
          integral_laplacian_sq_unscaled hca hu]
      have hden_u : ∫ x in openBox (fun i => c * a i), gradSq u x =
          (∏ k : Fin d, (c * a k)) * ∑ i : Fin d, ((c * a i) ^ 2)⁻¹ *
            ∫ x, (partialDeriv i (rescaleTestFun (fun i => c * a i) u) x) ^ 2 := by
        rw [hu.integral_gradSq_on_eq (measurableSet_openBox _),
          integral_gradSq_unscaled hca hu]
      have hnum_v : ∫ x in openBox a, (laplacian v x) ^ 2 =
          (∏ k : Fin d, a k) * ∑ i : Fin d, ∑ j : Fin d,
            (a i ^ 2)⁻¹ * (a j ^ 2)⁻¹ *
              ∫ x, (secondPartial i j (rescaleTestFun (fun i => c * a i) u) x) ^ 2 := by
        rw [hv_test.integral_laplacian_sq_on_eq (measurableSet_openBox _),
          integral_laplacian_sq_unscaled ha hv_test, hU_eq]
      have hden_v : ∫ x in openBox a, gradSq v x =
          (∏ k : Fin d, a k) * ∑ i : Fin d,
            (a i ^ 2)⁻¹ * ∫ x, (partialDeriv i (rescaleTestFun (fun i => c * a i) u) x) ^ 2 := by
        rw [hv_test.integral_gradSq_on_eq (measurableSet_openBox _),
          integral_gradSq_unscaled ha hv_test, hU_eq]
      have hprod_ca : 0 < ∏ k : Fin d, (c * a k) := Finset.prod_pos fun k _ => hca k
      have hprod_a : 0 < ∏ k : Fin d, a k := Finset.prod_pos fun k _ => ha k
      have hden_sum_eq :
          ∑ i : Fin d, ((c * a i) ^ 2)⁻¹ *
            ∫ x, (partialDeriv i (rescaleTestFun (fun i => c * a i) u) x) ^ 2 =
          (c ^ 2)⁻¹ * ∑ i : Fin d, (a i ^ 2)⁻¹ *
            ∫ x, (partialDeriv i (rescaleTestFun (fun i => c * a i) u) x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hc_ne : c ≠ 0 := ne_of_gt hc
        have hai : a i ≠ 0 := ne_of_gt (ha i)
        field_simp [hc_ne, hai]
      have hnum_sum_eq :
          ∑ i : Fin d, ∑ j : Fin d, ((c * a i) ^ 2)⁻¹ * ((c * a j) ^ 2)⁻¹ *
            ∫ x, (secondPartial i j (rescaleTestFun (fun i => c * a i) u) x) ^ 2 =
          (c ^ 4)⁻¹ * ∑ i : Fin d, ∑ j : Fin d, (a i ^ 2)⁻¹ * (a j ^ 2)⁻¹ *
            ∫ x, (secondPartial i j (rescaleTestFun (fun i => c * a i) u) x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc_ne : c ≠ 0 := ne_of_gt hc
        have hai : a i ≠ 0 := ne_of_gt (ha i)
        have haj : a j ≠ 0 := ne_of_gt (ha j)
        field_simp [hc_ne, hai, haj]
      have hpos_sum : 0 < ∑ i : Fin d, (a i ^ 2)⁻¹ *
          ∫ x, (partialDeriv i (rescaleTestFun (fun i => c * a i) u) x) ^ 2 := by
        rw [hden_u, hden_sum_eq, ← mul_assoc] at hpos
        exact pos_of_mul_pos_right hpos (mul_nonneg (le_of_lt hprod_ca) hc2_inv_nonneg)
      have hpos_v : 0 < ∫ x in openBox a, gradSq v x := by
        rw [hden_v]; exact mul_pos hprod_a hpos_sum
      refine ⟨(∫ x in openBox a, (laplacian v x) ^ 2) / (∫ x in openBox a, gradSq v x),
        ⟨v, hv_test, hpos_v, rfl⟩, ?_⟩
      rw [hnum_u, hden_u, hnum_v, hden_v, hnum_sum_eq, hden_sum_eq]
      field_simp [ne_of_gt hprod_ca, ne_of_gt hprod_a, ne_of_gt hpos_sum, ne_of_gt hc]
    · rintro ⟨r', ⟨v, hv, hpos_v, rfl⟩, rfl⟩
      let u : (Fin d → ℝ) → ℝ := rescaleTestFun (fun _ => c⁻¹) v
      have hu_test : IsTestFun (openBox (fun i => c * a i)) u := by
        have hu_eq : u = rescaleTestFun (fun i => (c * a i)⁻¹) (rescaleTestFun a v) := by
          ext x; simp only [u, rescaleTestFun]; congr 1; ext i
          have hai : a i ≠ 0 := ne_of_gt (ha i)
          have hc_ne : c ≠ 0 := ne_of_gt hc
          field_simp [hai, hc_ne]
        rw [hu_eq]; exact (hv.rescale ha).unscale hca
      have hU_eq : rescaleTestFun (fun i => c * a i) u = rescaleTestFun a v := by
        ext x; simp only [u, rescaleTestFun]; congr 1; ext i
        have hc_ne : c ≠ 0 := ne_of_gt hc
        field_simp [hc_ne]
      have hnum_u : ∫ x in openBox (fun i => c * a i), (laplacian u x) ^ 2 =
          (∏ k : Fin d, (c * a k)) * ∑ i : Fin d, ∑ j : Fin d,
            ((c * a i) ^ 2)⁻¹ * ((c * a j) ^ 2)⁻¹ *
              ∫ x, (secondPartial i j (rescaleTestFun a v) x) ^ 2 := by
        rw [hu_test.integral_laplacian_sq_on_eq (measurableSet_openBox _),
          integral_laplacian_sq_unscaled hca hu_test, hU_eq]
      have hden_u : ∫ x in openBox (fun i => c * a i), gradSq u x =
          (∏ k : Fin d, (c * a k)) * ∑ i : Fin d,
            ((c * a i) ^ 2)⁻¹ * ∫ x, (partialDeriv i (rescaleTestFun a v) x) ^ 2 := by
        rw [hu_test.integral_gradSq_on_eq (measurableSet_openBox _),
          integral_gradSq_unscaled hca hu_test, hU_eq]
      have hnum_v : ∫ x in openBox a, (laplacian v x) ^ 2 =
          (∏ k : Fin d, a k) * ∑ i : Fin d, ∑ j : Fin d,
            (a i ^ 2)⁻¹ * (a j ^ 2)⁻¹ *
              ∫ x, (secondPartial i j (rescaleTestFun a v) x) ^ 2 := by
        rw [hv.integral_laplacian_sq_on_eq (measurableSet_openBox _),
          integral_laplacian_sq_unscaled ha hv]
      have hden_v : ∫ x in openBox a, gradSq v x =
          (∏ k : Fin d, a k) * ∑ i : Fin d,
            (a i ^ 2)⁻¹ * ∫ x, (partialDeriv i (rescaleTestFun a v) x) ^ 2 := by
        rw [hv.integral_gradSq_on_eq (measurableSet_openBox _),
          integral_gradSq_unscaled ha hv]
      have hprod_ca : 0 < ∏ k : Fin d, (c * a k) := Finset.prod_pos fun k _ => hca k
      have hprod_a : 0 < ∏ k : Fin d, a k := Finset.prod_pos fun k _ => ha k
      have hden_sum_eq :
          ∑ i : Fin d, ((c * a i) ^ 2)⁻¹ *
            ∫ x, (partialDeriv i (rescaleTestFun a v) x) ^ 2 =
          (c ^ 2)⁻¹ * ∑ i : Fin d, (a i ^ 2)⁻¹ *
            ∫ x, (partialDeriv i (rescaleTestFun a v) x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hc_ne : c ≠ 0 := ne_of_gt hc
        have hai : a i ≠ 0 := ne_of_gt (ha i)
        field_simp [hc_ne, hai]
      have hnum_sum_eq :
          ∑ i : Fin d, ∑ j : Fin d, ((c * a i) ^ 2)⁻¹ * ((c * a j) ^ 2)⁻¹ *
            ∫ x, (secondPartial i j (rescaleTestFun a v) x) ^ 2 =
          (c ^ 4)⁻¹ * ∑ i : Fin d, ∑ j : Fin d, (a i ^ 2)⁻¹ * (a j ^ 2)⁻¹ *
            ∫ x, (secondPartial i j (rescaleTestFun a v) x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc_ne : c ≠ 0 := ne_of_gt hc
        have hai : a i ≠ 0 := ne_of_gt (ha i)
        have haj : a j ≠ 0 := ne_of_gt (ha j)
        field_simp [hc_ne, hai, haj]
      have hpos_sum : 0 < ∑ i : Fin d, (a i ^ 2)⁻¹ *
          ∫ x, (partialDeriv i (rescaleTestFun a v) x) ^ 2 := by
        rw [hden_v] at hpos_v
        exact pos_of_mul_pos_right hpos_v (le_of_lt hprod_a)
      have hpos_u : 0 < ∫ x in openBox (fun i => c * a i), gradSq u x := by
        rw [hden_u, hden_sum_eq]
        exact mul_pos hprod_ca (mul_pos (inv_pos.mpr hc2_pos) hpos_sum)
      refine ⟨u, hu_test, hpos_u, ?_⟩
      rw [hnum_u, hden_u, hnum_v, hden_v, hnum_sum_eq, hden_sum_eq]
      field_simp [ne_of_gt hprod_ca, ne_of_gt hprod_a, ne_of_gt hpos_sum, ne_of_gt hc]
  rw [hset]
  exact sInf_image_mul_left (inv_pos.mpr hc2_pos) S₂

def reflectMap {d : ℕ} (j : Fin d) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    if i = j then (-1 : ℝ) • ContinuousLinearMap.proj i else ContinuousLinearMap.proj i

lemma reflectMap_apply {d : ℕ} (j : Fin d) (x : Fin d → ℝ) (i : Fin d) :
    reflectMap j x i = if i = j then -(x i) else x i := by
  by_cases h : i = j <;> simp [reflectMap, h]

lemma reflectMap_invol {d : ℕ} (j : Fin d) (x : Fin d → ℝ) :
    reflectMap j (reflectMap j x) = x := by
  ext i
  by_cases h : i = j <;> simp [reflectMap_apply, h]

def reflectFun {d : ℕ} (j : Fin d) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  u (reflectMap j x)

lemma IsTestFun.reflect {d : ℕ} (j : Fin d) {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) : IsTestFun (unitCube d) (reflectFun j u) := by
  let hhomeo : Homeomorph (Fin d → ℝ) (Fin d → ℝ) :=
    { toFun := reflectMap j
      invFun := reflectMap j
      left_inv := reflectMap_invol j
      right_inv := reflectMap_invol j
      continuous_toFun := (reflectMap j).continuous
      continuous_invFun := (reflectMap j).continuous }
  refine ⟨hu.contDiff.comp (reflectMap j).contDiff, ?_, ?_⟩
  · have hcoe : reflectFun j u = u ∘ hhomeo := funext fun _ => rfl
    rw [hcoe]
    exact hu.hasCompactSupport.comp_homeomorph hhomeo
  · intro x hx
    have hsub : tsupport (u ∘ reflectMap j) ⊆ (reflectMap j) ⁻¹' tsupport u :=
      closure_minimal (fun y hy => subset_tsupport u hy)
        ((isClosed_tsupport u).preimage (reflectMap j).continuous)
    have hbox := hu.tsupport_subset (hsub hx)
    rw [unitCube, mem_openBox_iff] at hbox ⊢
    intro i
    have hi := hbox i
    by_cases h : i = j
    · subst h
      simp only [reflectMap_apply, ↓reduceIte] at hi
      constructor <;> linarith
    · simp only [reflectMap_apply, h, ↓reduceIte] at hi
      exact hi

lemma partialDeriv_reflect {d : ℕ} (j : Fin d) {u : (Fin d → ℝ) → ℝ}
    (hu : Differentiable ℝ u) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (reflectFun j u) x =
      (if i = j then (-1 : ℝ) else 1) * partialDeriv i u (reflectMap j x) := by
  have heq : reflectFun j u = u ∘ reflectMap j := rfl
  simp only [partialDeriv, heq]
  rw [fderiv_comp x (hu (reflectMap j x)) (reflectMap j).differentiableAt]
  have hmap : fderiv ℝ (reflectMap j) x (Pi.single i (1 : ℝ)) =
      (if i = j then (-1 : ℝ) else 1) • Pi.single i (1 : ℝ) := by
    rw [(reflectMap j).fderiv]
    ext k
    by_cases hki : k = i
    · subst hki
      by_cases hkj : k = j <;> simp [reflectMap_apply, hkj]
    · by_cases hkj : k = j
      · subst hkj
        have hij : i ≠ k := fun h => hki h.symm
        simp [reflectMap_apply, hij]
      · simp [reflectMap_apply, hkj, Pi.single_eq_of_ne hki]
  simp only [ContinuousLinearMap.comp_apply, hmap, map_smul, smul_eq_mul]

lemma secondPartial_reflect {d : ℕ} (j : Fin d) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (i₁ i₂ : Fin d) (x : Fin d → ℝ) :
    secondPartial i₁ i₂ (reflectFun j u) x =
      (if i₁ = j then (-1 : ℝ) else 1) * (if i₂ = j then (-1 : ℝ) else 1) *
        secondPartial i₁ i₂ u (reflectMap j x) := by
  have h1 : partialDeriv i₂ (reflectFun j u) =
      fun y => (if i₂ = j then (-1 : ℝ) else 1) * reflectFun j (partialDeriv i₂ u) y :=
    funext fun y => partialDeriv_reflect j (hu.differentiable (by simp)) i₂ y
  have hdu : Differentiable ℝ (partialDeriv i₂ u) :=
    (contDiff_partialDeriv hu i₂).differentiable (by simp)
  have hres : Differentiable ℝ (reflectFun j (partialDeriv i₂ u)) :=
    hdu.comp (reflectMap j).differentiable
  simp only [secondPartial, h1]
  rw [partialDeriv_smul i₁ _ hres x, partialDeriv_reflect j hdu i₁ x]
  ring

lemma integral_comp_reflect {d : ℕ} (j : Fin d) (f : (Fin d → ℝ) → ℝ) :
    ∫ x, f (reflectMap j x) = ∫ x, f x := by
  have hdiag : (reflectMap j : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      Matrix.mulVecLin (Matrix.diagonal fun i : Fin d => if i = j then (-1 : ℝ) else 1) := by
    ext x i
    by_cases h : i = j <;> simp [reflectMap_apply, h, Matrix.mulVec_diagonal]
  have hdet_val : LinearMap.det (reflectMap j : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = -1 := by
    rw [hdiag, Matrix.det_mulVecLin, Matrix.det_diagonal]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hdet_ne : LinearMap.det (reflectMap j : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 := by
    rw [hdet_val]; norm_num
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin d → ℝ)) hdet_ne
  rw [hdet_val] at hmap
  simp only [inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul] at hmap
  let hhomeo : Homeomorph (Fin d → ℝ) (Fin d → ℝ) :=
    { toFun := reflectMap j
      invFun := reflectMap j
      left_inv := reflectMap_invol j
      right_inv := reflectMap_invol j
      continuous_toFun := (reflectMap j).continuous
      continuous_invFun := (reflectMap j).continuous }
  have hemb : MeasurableEmbedding (⇑(reflectMap j : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) := by
    have hcoe : (⇑(reflectMap j : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) = ⇑hhomeo := funext fun _ => rfl
    rw [hcoe]
    exact hhomeo.measurableEmbedding
  have h1 := hemb.integral_map (μ := (volume : Measure (Fin d → ℝ))) (g := f)
  rw [hmap] at h1
  exact h1.symm

def evenPart {d : ℕ} (j : Fin d) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u x + reflectFun j u x)

def oddPart {d : ℕ} (j : Fin d) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u x - reflectFun j u x)

lemma evenPart_add_oddPart {d : ℕ} (j : Fin d) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    evenPart j u x + oddPart j u x = u x := by
  simp only [evenPart, oddPart]; ring

lemma reflectFun_evenPart {d : ℕ} (j : Fin d) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    reflectFun j (evenPart j u) x = evenPart j u x := by
  simp only [reflectFun, evenPart, reflectMap_invol]; ring

lemma reflectFun_oddPart {d : ℕ} (j : Fin d) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    reflectFun j (oddPart j u) x = -(oddPart j u x) := by
  simp only [reflectFun, oddPart, reflectMap_invol]; ring

lemma IsTestFun.evenPart {d : ℕ} (j : Fin d) {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) : IsTestFun (unitCube d) (ClampedPlate.evenPart j u) :=
  (hu.add (hu.reflect j)).smul (1 / 2)

lemma IsTestFun.oddPart {d : ℕ} (j : Fin d) {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) : IsTestFun (unitCube d) (ClampedPlate.oddPart j u) :=
  (hu.sub (hu.reflect j)).smul (1 / 2)

lemma integral_mul_eq_zero_of_even_odd {d : ℕ} (j : Fin d) {f g : (Fin d → ℝ) → ℝ}
    (hf : ∀ x, f (reflectMap j x) = f x) (hg : ∀ x, g (reflectMap j x) = -(g x)) :
    ∫ x, f x * g x = 0 := by
  have h1 : ∫ x, f x * g x = ∫ x, f (reflectMap j x) * g (reflectMap j x) :=
    (integral_comp_reflect j (fun x => f x * g x)).symm
  have h2 : ∫ x, f (reflectMap j x) * g (reflectMap j x) = - ∫ x, f x * g x := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hf x, hg x]; ring
  linarith

lemma integral_sq_even_odd_split {d : ℕ} (j : Fin d) {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) :
    ∫ x, (u x) ^ 2 = (∫ x, (evenPart j u x) ^ 2) + (∫ x, (oddPart j u x) ^ 2) := by
  have hev := hu.evenPart j
  have hodd := hu.oddPart j
  have hexp : ∀ x, (u x) ^ 2 =
      (evenPart j u x) ^ 2 + 2 * (evenPart j u x * oddPart j u x) + (oddPart j u x) ^ 2 := by
    intro x; rw [← evenPart_add_oddPart j u x]; ring
  simp_rw [hexp]
  rw [integral_add_three hev.integrable_sq ((hev.integrable_mul hodd).const_mul 2) hodd.integrable_sq,
    integral_const_mul,
    integral_mul_eq_zero_of_even_odd j (reflectFun_evenPart j u) (reflectFun_oddPart j u)]
  ring

lemma integral_partialDeriv_sq_even_odd_split {d : ℕ} (j i : Fin d) {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) :
    ∫ x, (partialDeriv i u x) ^ 2 =
      (∫ x, (partialDeriv i (evenPart j u) x) ^ 2) +
      (∫ x, (partialDeriv i (oddPart j u) x) ^ 2) := by
  have hev := hu.evenPart j
  have hodd := hu.oddPart j
  have hpd_sum : ∀ x, partialDeriv i u x =
      partialDeriv i (evenPart j u) x + partialDeriv i (oddPart j u) x := by
    intro x
    have hfun : u = fun y => evenPart j u y + oddPart j u y :=
      funext fun y => (evenPart_add_oddPart j u y).symm
    conv_lhs => rw [hfun]
    exact partialDeriv_add i hev.differentiable hodd.differentiable x
  have hexp : ∀ x, (partialDeriv i u x) ^ 2 =
      (partialDeriv i (evenPart j u) x) ^ 2 +
      2 * (partialDeriv i (evenPart j u) x * partialDeriv i (oddPart j u) x) +
      (partialDeriv i (oddPart j u) x) ^ 2 := by
    intro x; rw [hpd_sum x]; ring
  simp_rw [hexp]
  have hcross : ∫ x, partialDeriv i (evenPart j u) x * partialDeriv i (oddPart j u) x = 0 := by
    have h1 : ∫ x, partialDeriv i (evenPart j u) x * partialDeriv i (oddPart j u) x =
        ∫ x, partialDeriv i (evenPart j u) (reflectMap j x) *
          partialDeriv i (oddPart j u) (reflectMap j x) :=
      (integral_comp_reflect j _).symm
    have hev_r : ∀ x, partialDeriv i (evenPart j u) (reflectMap j x) =
        (if i = j then (-1 : ℝ) else 1) * partialDeriv i (evenPart j u) x := by
      intro x
      have hfun : reflectFun j (evenPart j u) = evenPart j u := funext (reflectFun_evenPart j u)
      have h := partialDeriv_reflect j hev.differentiable i x
      rw [hfun] at h
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte] at h ⊢; linarith
      · simp only [hij, ↓reduceIte] at h ⊢; linarith
    have hodd_r : ∀ x, partialDeriv i (oddPart j u) (reflectMap j x) =
        -(if i = j then (-1 : ℝ) else 1) * partialDeriv i (oddPart j u) x := by
      intro x
      have hfun : reflectFun j (oddPart j u) = fun y => (-1 : ℝ) * oddPart j u y :=
        funext fun y => by simp [reflectFun_oddPart j u y]
      have h := partialDeriv_reflect j hodd.differentiable i x
      rw [hfun, partialDeriv_smul i (-1) hodd.differentiable x] at h
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte] at h ⊢; linarith
      · simp only [hij, ↓reduceIte] at h ⊢; linarith
    have h2 : ∫ x, partialDeriv i (evenPart j u) (reflectMap j x) *
        partialDeriv i (oddPart j u) (reflectMap j x) =
        - ∫ x, partialDeriv i (evenPart j u) x * partialDeriv i (oddPart j u) x := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hev_r x, hodd_r x]
      by_cases hij : i = j <;> simp [hij]
    linarith
  rw [integral_add_three (hev.partialDeriv i).integrable_sq
      (((hev.partialDeriv i).integrable_mul (hodd.partialDeriv i)).const_mul 2)
      (hodd.partialDeriv i).integrable_sq,
    integral_const_mul, hcross]
  ring

lemma integral_secondPartial_sq_even_odd_split {d : ℕ} (j i₁ i₂ : Fin d) {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) :
    ∫ x, (secondPartial i₁ i₂ u x) ^ 2 =
      (∫ x, (secondPartial i₁ i₂ (evenPart j u) x) ^ 2) +
      (∫ x, (secondPartial i₁ i₂ (oddPart j u) x) ^ 2) := by
  have hev := hu.evenPart j
  have hodd := hu.oddPart j
  have hsp_sum : ∀ x, secondPartial i₁ i₂ u x =
      secondPartial i₁ i₂ (evenPart j u) x + secondPartial i₁ i₂ (oddPart j u) x := by
    intro x
    have hfun : u = fun y => evenPart j u y + oddPart j u y :=
      funext fun y => (evenPart_add_oddPart j u y).symm
    conv_lhs => rw [hfun]
    exact secondPartial_add i₁ i₂ hev.contDiff hodd.contDiff x
  have hexp : ∀ x, (secondPartial i₁ i₂ u x) ^ 2 =
      (secondPartial i₁ i₂ (evenPart j u) x) ^ 2 +
      2 * (secondPartial i₁ i₂ (evenPart j u) x * secondPartial i₁ i₂ (oddPart j u) x) +
      (secondPartial i₁ i₂ (oddPart j u) x) ^ 2 := by
    intro x; rw [hsp_sum x]; ring
  simp_rw [hexp]
  have hcross : ∫ x, secondPartial i₁ i₂ (evenPart j u) x * secondPartial i₁ i₂ (oddPart j u) x = 0 := by
    have h1 : ∫ x, secondPartial i₁ i₂ (evenPart j u) x * secondPartial i₁ i₂ (oddPart j u) x =
        ∫ x, secondPartial i₁ i₂ (evenPart j u) (reflectMap j x) *
          secondPartial i₁ i₂ (oddPart j u) (reflectMap j x) :=
      (integral_comp_reflect j _).symm
    set sgn : ℝ := (if i₁ = j then (-1 : ℝ) else 1) * (if i₂ = j then (-1 : ℝ) else 1)
    have hsgn_sq : sgn * sgn = 1 := by
      simp only [sgn]
      by_cases h1' : i₁ = j <;> by_cases h2' : i₂ = j <;> simp [h1', h2']
    have hev_r : ∀ x, secondPartial i₁ i₂ (evenPart j u) (reflectMap j x) =
        sgn * secondPartial i₁ i₂ (evenPart j u) x := by
      intro x
      have hfun : reflectFun j (evenPart j u) = evenPart j u := funext (reflectFun_evenPart j u)
      have h := secondPartial_reflect j hev.contDiff i₁ i₂ x
      rw [hfun] at h
      have hmul : sgn * secondPartial i₁ i₂ (evenPart j u) x =
          sgn * (sgn * secondPartial i₁ i₂ (evenPart j u) (reflectMap j x)) := by
        rw [← h]
      calc secondPartial i₁ i₂ (evenPart j u) (reflectMap j x)
          = (sgn * sgn) * secondPartial i₁ i₂ (evenPart j u) (reflectMap j x) := by rw [hsgn_sq, one_mul]
        _ = sgn * (sgn * secondPartial i₁ i₂ (evenPart j u) (reflectMap j x)) := by ring
        _ = sgn * secondPartial i₁ i₂ (evenPart j u) x := hmul.symm
    have hodd_r : ∀ x, secondPartial i₁ i₂ (oddPart j u) (reflectMap j x) =
        -sgn * secondPartial i₁ i₂ (oddPart j u) x := by
      intro x
      have hfun : reflectFun j (oddPart j u) = fun y => (-1 : ℝ) * oddPart j u y :=
        funext fun y => by simp [reflectFun_oddPart j u y]
      have h := secondPartial_reflect j hodd.contDiff i₁ i₂ x
      rw [hfun, secondPartial_smul i₁ i₂ (-1) hodd.contDiff x] at h
      have h' : sgn * secondPartial i₁ i₂ (oddPart j u) (reflectMap j x) =
          -(secondPartial i₁ i₂ (oddPart j u) x) := by
        simp only [sgn]; linarith [h]
      calc secondPartial i₁ i₂ (oddPart j u) (reflectMap j x)
          = (sgn * sgn) * secondPartial i₁ i₂ (oddPart j u) (reflectMap j x) := by rw [hsgn_sq, one_mul]
        _ = sgn * (sgn * secondPartial i₁ i₂ (oddPart j u) (reflectMap j x)) := by ring
        _ = sgn * -(secondPartial i₁ i₂ (oddPart j u) x) := by rw [h']
        _ = -sgn * secondPartial i₁ i₂ (oddPart j u) x := by ring
    have h2 : ∫ x, secondPartial i₁ i₂ (evenPart j u) (reflectMap j x) *
        secondPartial i₁ i₂ (oddPart j u) (reflectMap j x) =
        - ∫ x, secondPartial i₁ i₂ (evenPart j u) x * secondPartial i₁ i₂ (oddPart j u) x := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hev_r x, hodd_r x]
      calc sgn * secondPartial i₁ i₂ (evenPart j u) x * (-sgn * secondPartial i₁ i₂ (oddPart j u) x)
          = -(sgn * sgn) * (secondPartial i₁ i₂ (evenPart j u) x * secondPartial i₁ i₂ (oddPart j u) x) := by ring
        _ = -(secondPartial i₁ i₂ (evenPart j u) x * secondPartial i₁ i₂ (oddPart j u) x) := by rw [hsgn_sq, neg_one_mul]
    linarith
  rw [integral_add_three (hev.secondPartial i₁ i₂).integrable_sq
      (((hev.secondPartial i₁ i₂).integrable_mul (hodd.secondPartial i₁ i₂)).const_mul 2)
      (hodd.secondPartial i₁ i₂).integrable_sq,
    integral_const_mul, hcross]
  ring

def permMap {d : ℕ} (σ : Equiv.Perm (Fin d)) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)

lemma permMap_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) (i : Fin d) :
    permMap σ x i = x (σ i) := rfl

lemma permMap_comp {d : ℕ} (σ τ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    permMap σ (permMap τ x) = permMap (τ * σ) x := by
  ext i; rfl

lemma permMap_symm {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    permMap σ (permMap σ⁻¹ x) = x := by
  ext i; simp [permMap_apply]

lemma permMap_symm' {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    permMap σ⁻¹ (permMap σ x) = x := by
  ext i; simp [permMap_apply]

def permFun {d : ℕ} (σ : Equiv.Perm (Fin d)) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  u (permMap σ x)

lemma IsTestFun.perm {d : ℕ} (σ : Equiv.Perm (Fin d)) {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) : IsTestFun (unitCube d) (permFun σ u) := by
  let hhomeo : Homeomorph (Fin d → ℝ) (Fin d → ℝ) :=
    { toFun := permMap σ
      invFun := permMap σ⁻¹
      left_inv := permMap_symm' σ
      right_inv := permMap_symm σ
      continuous_toFun := (permMap σ).continuous
      continuous_invFun := (permMap σ⁻¹).continuous }
  refine ⟨hu.contDiff.comp (permMap σ).contDiff, ?_, ?_⟩
  · have hcoe : permFun σ u = u ∘ hhomeo := funext fun _ => rfl
    rw [hcoe]
    exact hu.hasCompactSupport.comp_homeomorph hhomeo
  · intro x hx
    have hsub : tsupport (u ∘ permMap σ) ⊆ (permMap σ) ⁻¹' tsupport u :=
      closure_minimal (fun y hy => subset_tsupport u hy)
        ((isClosed_tsupport u).preimage (permMap σ).continuous)
    have hbox := hu.tsupport_subset (hsub hx)
    rw [unitCube, mem_openBox_iff] at hbox ⊢
    intro i
    simpa [permMap_apply] using hbox (σ⁻¹ i)

lemma partialDeriv_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) {u : (Fin d → ℝ) → ℝ}
    (hu : Differentiable ℝ u) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (permFun σ u) x = partialDeriv (σ⁻¹ i) u (permMap σ x) := by
  have heq : permFun σ u = u ∘ permMap σ := rfl
  simp only [partialDeriv, heq]
  rw [fderiv_comp x (hu (permMap σ x)) (permMap σ).differentiableAt]
  have hmap : fderiv ℝ (permMap σ) x (Pi.single i (1 : ℝ)) = Pi.single (σ⁻¹ i) (1 : ℝ) := by
    rw [(permMap σ).fderiv]
    ext k
    simp only [permMap_apply]
    by_cases h : σ k = i
    · have hk : k = σ⁻¹ i := by rw [← h]; simp
      subst hk; simp
    · have hk : k ≠ σ.symm i := by intro he; apply h; rw [he]; simp
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hk]
  simp only [ContinuousLinearMap.comp_apply, hmap]

lemma secondPartial_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (i j : Fin d) (x : Fin d → ℝ) :
    secondPartial i j (permFun σ u) x = secondPartial (σ⁻¹ i) (σ⁻¹ j) u (permMap σ x) := by
  have h1 : partialDeriv j (permFun σ u) = permFun σ (partialDeriv (σ⁻¹ j) u) :=
    funext fun y => partialDeriv_perm σ (hu.differentiable (by simp)) j y
  have hdu : Differentiable ℝ (partialDeriv (σ⁻¹ j) u) :=
    (contDiff_partialDeriv hu (σ⁻¹ j)).differentiable (by simp)
  simp only [secondPartial, h1]
  exact partialDeriv_perm σ hdu i x

lemma integral_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (f : (Fin d → ℝ) → ℝ) :
    ∫ x, f (permMap σ x) = ∫ x, f x := by
  have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) σ.symm
  have heq : (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) σ.symm : (Fin d → ℝ) → (Fin d → ℝ)) =
      permMap σ := by
    ext x i
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply (e := σ.symm) (β := fun _ : Fin d => ℝ) x (σ i)
    simpa [permMap_apply] using h1
  have h1 := hmp.integral_comp' (g := f)
  rw [heq] at h1
  exact h1

def symPart {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ((Fintype.card (Equiv.Perm (Fin d)) : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin d), permFun σ u x

def antiPart {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  u x - symPart u x

lemma symPart_add_antiPart {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    symPart u x + antiPart u x = u x := by
  simp only [antiPart]; ring

lemma IsTestFun.symPart {d : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : IsTestFun (unitCube d) u) :
    IsTestFun (unitCube d) (ClampedPlate.symPart u) :=
  (IsTestFun.finset_sum Finset.univ (fun σ => permFun σ u) fun σ _ => hu.perm σ).smul _

lemma IsTestFun.antiPart {d : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : IsTestFun (unitCube d) u) :
    IsTestFun (unitCube d) (ClampedPlate.antiPart u) :=
  hu.sub hu.symPart

lemma permFun_symPart {d : ℕ} (τ : Equiv.Perm (Fin d)) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    permFun τ (symPart u) x = symPart u x := by
  simp only [permFun, symPart]
  congr 1
  have h1 : ∀ σ : Equiv.Perm (Fin d), u (permMap σ (permMap τ x)) = u (permMap (τ * σ) x) :=
    fun σ => by rw [permMap_comp]
  simp_rw [h1]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl

lemma sum_permFun_antiPart {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ∑ τ : Equiv.Perm (Fin d), permFun τ (antiPart u) x = 0 := by
  have hcard : (Fintype.card (Equiv.Perm (Fin d)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  simp only [permFun, antiPart, Finset.sum_sub_distrib]
  have h2 : ∑ τ : Equiv.Perm (Fin d), symPart u (permMap τ x) =
      ∑ _τ : Equiv.Perm (Fin d), symPart u x :=
    Finset.sum_congr rfl fun τ _ => permFun_symPart τ u x
  rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [symPart, permFun]
  field_simp [hcard]
  ring

lemma integral_mul_eq_zero_of_sym_anti {d : ℕ} {v w : (Fin d → ℝ) → ℝ}
    (hv_int : ∀ τ : Equiv.Perm (Fin d), Integrable (fun x => v x * permFun τ w x))
    (hv : ∀ τ : Equiv.Perm (Fin d), ∀ x, permFun τ v x = v x)
    (hw : ∀ x, ∑ τ : Equiv.Perm (Fin d), permFun τ w x = 0) :
    ∫ x, v x * w x = 0 := by
  have hcard : (Fintype.card (Equiv.Perm (Fin d)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  have h1 : ∀ τ : Equiv.Perm (Fin d), ∫ x, v x * w x = ∫ x, v x * permFun τ w x := by
    intro τ
    rw [← integral_comp_perm τ (fun x => v x * w x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hτ := hv τ x
    simp only [permFun] at hτ ⊢
    rw [hτ]
  have hsum : (Fintype.card (Equiv.Perm (Fin d)) : ℝ) * ∫ x, v x * w x =
      ∑ τ : Equiv.Perm (Fin d), ∫ x, v x * permFun τ w x := by
    have : ∑ τ : Equiv.Perm (Fin d), ∫ x, v x * permFun τ w x =
        ∑ _τ : Equiv.Perm (Fin d), ∫ x, v x * w x :=
      Finset.sum_congr rfl fun τ _ => (h1 τ).symm
    rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← integral_finsetSum _ (fun τ _ => hv_int τ)] at hsum
  have hzero : ∫ x, ∑ τ : Equiv.Perm (Fin d), v x * permFun τ w x = 0 := by
    have : ∀ x, ∑ τ : Equiv.Perm (Fin d), v x * permFun τ w x = 0 := by
      intro x
      rw [← Finset.mul_sum, hw x, mul_zero]
    simp_rw [this]
    simp
  rw [hzero] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left hcard

lemma symPart_preserves_even {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (heven : ∀ j : Fin d, ∀ x, reflectFun j u x = u x) :
    ∀ j : Fin d, ∀ x, reflectFun j (symPart u) x = symPart u x := by
  intro j x
  simp only [reflectFun, symPart, permFun]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hcomm : permMap σ (reflectMap j x) = reflectMap (σ.symm j) (permMap σ x) := by
    ext k
    simp only [permMap_apply, reflectMap_apply]
    by_cases h : σ k = j
    · have hk : k = σ.symm j := by rw [← h]; simp
      simp [hk]
    · have hk : k ≠ σ.symm j := by intro he; apply h; rw [he]; simp
      simp [h, hk]
  rw [hcomm]
  exact heven (σ.symm j) (permMap σ x)

lemma antiPart_preserves_even {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (heven : ∀ j : Fin d, ∀ x, reflectFun j u x = u x) :
    ∀ j : Fin d, ∀ x, reflectFun j (antiPart u) x = antiPart u x := by
  intro j x
  simp only [reflectFun, antiPart]
  have h1 := heven j x
  have h2 := symPart_preserves_even heven j x
  simp only [reflectFun] at h1 h2
  rw [h1, h2]

lemma integral_partialDeriv_sq_sym_eq {d : ℕ} {v : (Fin d → ℝ) → ℝ}
    (hv_test : IsTestFun (unitCube d) v)
    (hvsym : ∀ τ : Equiv.Perm (Fin d), ∀ x, permFun τ v x = v x)
    (i j : Fin d) :
    ∫ x, (partialDeriv i v x) ^ 2 = ∫ x, (partialDeriv j v x) ^ 2 := by
  let σ : Equiv.Perm (Fin d) := Equiv.swap i j
  rw [← integral_comp_perm σ (fun x => (partialDeriv j v x) ^ 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hfun : permFun σ v = v := funext (hvsym σ)
  have hpd := partialDeriv_perm σ hv_test.differentiable i x
  rw [hfun] at hpd
  have hswap : σ⁻¹ i = j := by simp [σ]
  rw [hswap] at hpd
  rw [hpd]

lemma integral_secondPartial_diag_sq_sym_eq {d : ℕ} {v : (Fin d → ℝ) → ℝ}
    (hv_test : IsTestFun (unitCube d) v)
    (hvsym : ∀ τ : Equiv.Perm (Fin d), ∀ x, permFun τ v x = v x)
    (i j : Fin d) :
    ∫ x, (secondPartial i i v x) ^ 2 = ∫ x, (secondPartial j j v x) ^ 2 := by
  let σ : Equiv.Perm (Fin d) := Equiv.swap i j
  rw [← integral_comp_perm σ (fun x => (secondPartial j j v x) ^ 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hfun : permFun σ v = v := funext (hvsym σ)
  have hsp := secondPartial_perm σ hv_test.contDiff i i x
  rw [hfun] at hsp
  have hswap : σ⁻¹ i = j := by simp [σ]
  rw [hswap] at hsp
  rw [hsp]

lemma integral_secondPartial_offdiag_sq_sym_eq {d : ℕ} {v : (Fin d → ℝ) → ℝ}
    (hv_test : IsTestFun (unitCube d) v)
    (hvsym : ∀ τ : Equiv.Perm (Fin d), ∀ x, permFun τ v x = v x)
    {i₁ j₁ i₂ j₂ : Fin d} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    ∫ x, (secondPartial i₁ j₁ v x) ^ 2 = ∫ x, (secondPartial i₂ j₂ v x) ^ 2 := by
  have hex : ∃ σ : Equiv.Perm (Fin d), σ i₂ = i₁ ∧ σ j₂ = j₁ := by
    by_cases h1 : i₂ = i₁
    · subst h1
      refine ⟨Equiv.swap j₂ j₁, ?_, by simp⟩
      have hj1 : i₂ ≠ j₁ := h₁
      have hj2 : i₂ ≠ j₂ := h₂
      simp [Equiv.swap_apply_of_ne_of_ne hj2 hj1]
    · let τ₁ : Equiv.Perm (Fin d) := Equiv.swap i₂ i₁
      have hτ1_i : τ₁ i₂ = i₁ := Equiv.swap_apply_left _ _
      have hτ1_j_ne : τ₁ j₂ ≠ i₁ := by
        intro he
        have : j₂ = i₂ := τ₁.injective (he.trans hτ1_i.symm)
        exact h₂ this.symm
      let τ₂ : Equiv.Perm (Fin d) := Equiv.swap (τ₁ j₂) j₁
      refine ⟨τ₂ * τ₁, ?_, ?_⟩
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hτ1_i]
        exact Equiv.swap_apply_of_ne_of_ne hτ1_j_ne.symm h₁
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        exact Equiv.swap_apply_left _ _
  rcases hex with ⟨σ, hσi, hσj⟩
  rw [← integral_comp_perm σ (fun x => (secondPartial i₂ j₂ v x) ^ 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hfun : permFun σ v = v := funext (hvsym σ)
  have hsp := secondPartial_perm σ hv_test.contDiff i₁ j₁ x
  rw [hfun] at hsp
  have hi : σ⁻¹ i₁ = i₂ := by rw [← hσi]; simp
  have hj : σ⁻¹ j₁ = j₂ := by rw [← hσj]; simp
  rw [hi, hj] at hsp
  rw [hsp]

lemma integral_sum_partialDeriv_mul_sym_anti {d : ℕ} {v w : (Fin d → ℝ) → ℝ}
    (hv_test : IsTestFun (unitCube d) v) (hw_test : IsTestFun (unitCube d) w)
    (hvsym : ∀ τ : Equiv.Perm (Fin d), ∀ x, permFun τ v x = v x)
    (hwanti : ∀ x, ∑ τ : Equiv.Perm (Fin d), permFun τ w x = 0) :
    ∑ i : Fin d, ∫ x, partialDeriv i v x * partialDeriv i w x = 0 := by
  have hcard : (Fintype.card (Equiv.Perm (Fin d)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  have hstep : ∀ τ : Equiv.Perm (Fin d),
      ∑ i : Fin d, ∫ x, partialDeriv i v x * partialDeriv i w x =
        ∑ i : Fin d, ∫ x, partialDeriv i v x * partialDeriv i (permFun τ w) x := by
    intro τ
    rw [← Fintype.sum_equiv τ⁻¹ _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_comp_perm τ (fun x => partialDeriv (τ⁻¹ i) v x * partialDeriv (τ⁻¹ i) w x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hv' := partialDeriv_perm τ hv_test.differentiable i x
    have hw' := partialDeriv_perm τ hw_test.differentiable i x
    rw [show permFun τ v = v from funext (hvsym τ)] at hv'
    rw [hv', hw']
  have hsum :
      (Fintype.card (Equiv.Perm (Fin d)) : ℝ) *
        (∑ i : Fin d, ∫ x, partialDeriv i v x * partialDeriv i w x) =
      ∑ i : Fin d, ∫ x, partialDeriv i v x *
        partialDeriv i (fun y => ∑ τ : Equiv.Perm (Fin d), permFun τ w y) x := by
    have h1 :
        (Fintype.card (Equiv.Perm (Fin d)) : ℝ) *
          (∑ i : Fin d, ∫ x, partialDeriv i v x * partialDeriv i w x) =
        ∑ τ : Equiv.Perm (Fin d), ∑ i : Fin d,
          ∫ x, partialDeriv i v x * partialDeriv i (permFun τ w) x := by
      have : ∑ τ : Equiv.Perm (Fin d), ∑ i : Fin d,
          ∫ x, partialDeriv i v x * partialDeriv i (permFun τ w) x =
          ∑ _τ : Equiv.Perm (Fin d), ∑ i : Fin d,
            ∫ x, partialDeriv i v x * partialDeriv i w x :=
        Finset.sum_congr rfl fun τ _ => (hstep τ).symm
      rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_finsetSum _ (fun τ _ =>
      (hv_test.partialDeriv i).integrable_mul ((hw_test.perm τ).partialDeriv i))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hpd_sum :
        partialDeriv i (fun y => ∑ τ : Equiv.Perm (Fin d), permFun τ w y) x =
          ∑ τ : Equiv.Perm (Fin d), partialDeriv i (permFun τ w) x := by
      have hfd := fderiv_fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin d))))
        (A := fun τ => permFun τ w) (x := x) (fun τ _ => (hw_test.perm τ).differentiable x)
      unfold partialDeriv
      rw [hfd]
      exact map_sum (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin d → ℝ)) _ _
    rw [hpd_sum, Finset.mul_sum]
  have hzero_fn : (fun y => ∑ τ : Equiv.Perm (Fin d), permFun τ w y) = 0 := funext hwanti
  rw [hzero_fn] at hsum
  have hzero_rhs :
      ∑ i : Fin d, ∫ x, partialDeriv i v x * partialDeriv i (0 : (Fin d → ℝ) → ℝ) x = 0 := by
    simp [partialDeriv_zero]
  rw [hzero_rhs] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left hcard

lemma integral_sum_secondPartial_diag_mul_sym_anti {d : ℕ} {v w : (Fin d → ℝ) → ℝ}
    (hv_test : IsTestFun (unitCube d) v) (hw_test : IsTestFun (unitCube d) w)
    (hvsym : ∀ τ : Equiv.Perm (Fin d), ∀ x, permFun τ v x = v x)
    (hwanti : ∀ x, ∑ τ : Equiv.Perm (Fin d), permFun τ w x = 0) :
    ∑ i : Fin d, ∫ x, secondPartial i i v x * secondPartial i i w x = 0 := by
  have hcard : (Fintype.card (Equiv.Perm (Fin d)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  have hstep : ∀ τ : Equiv.Perm (Fin d),
      ∑ i : Fin d, ∫ x, secondPartial i i v x * secondPartial i i w x =
        ∑ i : Fin d, ∫ x, secondPartial i i v x * secondPartial i i (permFun τ w) x := by
    intro τ
    rw [← Fintype.sum_equiv τ⁻¹ _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_comp_perm τ (fun x => secondPartial (τ⁻¹ i) (τ⁻¹ i) v x * secondPartial (τ⁻¹ i) (τ⁻¹ i) w x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hv' := secondPartial_perm τ hv_test.contDiff i i x
    have hw' := secondPartial_perm τ hw_test.contDiff i i x
    rw [show permFun τ v = v from funext (hvsym τ)] at hv'
    rw [hv', hw']
  have hsum :
      (Fintype.card (Equiv.Perm (Fin d)) : ℝ) *
        (∑ i : Fin d, ∫ x, secondPartial i i v x * secondPartial i i w x) =
      ∑ i : Fin d, ∫ x, secondPartial i i v x *
        secondPartial i i (fun y => ∑ τ : Equiv.Perm (Fin d), permFun τ w y) x := by
    have h1 :
        (Fintype.card (Equiv.Perm (Fin d)) : ℝ) *
          (∑ i : Fin d, ∫ x, secondPartial i i v x * secondPartial i i w x) =
        ∑ τ : Equiv.Perm (Fin d), ∑ i : Fin d,
          ∫ x, secondPartial i i v x * secondPartial i i (permFun τ w) x := by
      have : ∑ τ : Equiv.Perm (Fin d), ∑ i : Fin d,
          ∫ x, secondPartial i i v x * secondPartial i i (permFun τ w) x =
          ∑ _τ : Equiv.Perm (Fin d), ∑ i : Fin d,
            ∫ x, secondPartial i i v x * secondPartial i i w x :=
        Finset.sum_congr rfl fun τ _ => (hstep τ).symm
      rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_finsetSum _ (fun τ _ =>
      (hv_test.secondPartial i i).integrable_mul ((hw_test.perm τ).secondPartial i i))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hpd1 :
        partialDeriv i (fun y => ∑ τ : Equiv.Perm (Fin d), permFun τ w y) =
          fun y => ∑ τ : Equiv.Perm (Fin d), partialDeriv i (permFun τ w) y := by
      ext y
      have hfd := fderiv_fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin d))))
        (A := fun τ => permFun τ w) (x := y) (fun τ _ => (hw_test.perm τ).differentiable y)
      unfold partialDeriv
      rw [hfd]
      exact map_sum (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin d → ℝ)) _ _
    have hsp_sum :
        secondPartial i i (fun y => ∑ τ : Equiv.Perm (Fin d), permFun τ w y) x =
          ∑ τ : Equiv.Perm (Fin d), secondPartial i i (permFun τ w) x := by
      simp only [secondPartial, hpd1]
      have hfd := fderiv_fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin d))))
        (A := fun τ => partialDeriv i (permFun τ w)) (x := x)
        (fun τ _ => ((hw_test.perm τ).partialDeriv i).differentiable x)
      change fderiv ℝ (fun y => ∑ τ : Equiv.Perm (Fin d), partialDeriv i (permFun τ w) y) x (Pi.single i 1) =
        ∑ τ : Equiv.Perm (Fin d), fderiv ℝ (partialDeriv i (permFun τ w)) x (Pi.single i 1)
      rw [hfd]
      exact map_sum (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin d → ℝ)) _ _
    rw [hsp_sum, Finset.mul_sum]
  have hzero_fn : (fun y => ∑ τ : Equiv.Perm (Fin d), permFun τ w y) = 0 := funext hwanti
  rw [hzero_fn] at hsum
  have hzero_rhs :
      ∑ i : Fin d, ∫ x, secondPartial i i v x * secondPartial i i (0 : (Fin d → ℝ) → ℝ) x = 0 := by
    simp [secondPartial_zero]
  rw [hzero_rhs] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left hcard

lemma integral_sum_secondPartial_all_mul_sym_anti {d : ℕ} {v w : (Fin d → ℝ) → ℝ}
    (hv_test : IsTestFun (unitCube d) v) (hw_test : IsTestFun (unitCube d) w)
    (hvsym : ∀ τ : Equiv.Perm (Fin d), ∀ x, permFun τ v x = v x)
    (hwanti : ∀ x, ∑ τ : Equiv.Perm (Fin d), permFun τ w x = 0) :
    ∑ i : Fin d, ∑ j : Fin d, ∫ x, secondPartial i j v x * secondPartial i j w x = 0 := by
  have hcard : (Fintype.card (Equiv.Perm (Fin d)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  have hstep : ∀ τ : Equiv.Perm (Fin d),
      ∑ i : Fin d, ∑ j : Fin d, ∫ x, secondPartial i j v x * secondPartial i j w x =
        ∑ i : Fin d, ∑ j : Fin d, ∫ x, secondPartial i j v x * secondPartial i j (permFun τ w) x := by
    intro τ
    rw [← Fintype.sum_equiv τ⁻¹ _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fintype.sum_equiv τ⁻¹ _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_comp_perm τ (fun x => secondPartial (τ⁻¹ i) (τ⁻¹ j) v x * secondPartial (τ⁻¹ i) (τ⁻¹ j) w x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hv' := secondPartial_perm τ hv_test.contDiff i j x
    have hw' := secondPartial_perm τ hw_test.contDiff i j x
    rw [show permFun τ v = v from funext (hvsym τ)] at hv'
    rw [hv', hw']
  have hsum :
      (Fintype.card (Equiv.Perm (Fin d)) : ℝ) *
        (∑ i : Fin d, ∑ j : Fin d, ∫ x, secondPartial i j v x * secondPartial i j w x) =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x, secondPartial i j v x *
        secondPartial i j (fun y => ∑ τ : Equiv.Perm (Fin d), permFun τ w y) x := by
    have h1 :
        (Fintype.card (Equiv.Perm (Fin d)) : ℝ) *
          (∑ i : Fin d, ∑ j : Fin d, ∫ x, secondPartial i j v x * secondPartial i j w x) =
        ∑ τ : Equiv.Perm (Fin d), ∑ i : Fin d, ∑ j : Fin d,
          ∫ x, secondPartial i j v x * secondPartial i j (permFun τ w) x := by
      have : ∑ τ : Equiv.Perm (Fin d), ∑ i : Fin d, ∑ j : Fin d,
          ∫ x, secondPartial i j v x * secondPartial i j (permFun τ w) x =
          ∑ _τ : Equiv.Perm (Fin d), ∑ i : Fin d, ∑ j : Fin d,
            ∫ x, secondPartial i j v x * secondPartial i j w x :=
        Finset.sum_congr rfl fun τ _ => (hstep τ).symm
      rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_finsetSum _ (fun τ _ =>
      (hv_test.secondPartial i j).integrable_mul ((hw_test.perm τ).secondPartial i j))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hpd1 :
        partialDeriv j (fun y => ∑ τ : Equiv.Perm (Fin d), permFun τ w y) =
          fun y => ∑ τ : Equiv.Perm (Fin d), partialDeriv j (permFun τ w) y := by
      ext y
      have hfd := fderiv_fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin d))))
        (A := fun τ => permFun τ w) (x := y) (fun τ _ => (hw_test.perm τ).differentiable y)
      unfold partialDeriv
      rw [hfd]
      exact map_sum (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin d → ℝ)) _ _
    have hsp_sum :
        secondPartial i j (fun y => ∑ τ : Equiv.Perm (Fin d), permFun τ w y) x =
          ∑ τ : Equiv.Perm (Fin d), secondPartial i j (permFun τ w) x := by
      simp only [secondPartial, hpd1]
      have hfd := fderiv_fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin d))))
        (A := fun τ => partialDeriv j (permFun τ w)) (x := x)
        (fun τ _ => ((hw_test.perm τ).partialDeriv j).differentiable x)
      change fderiv ℝ (fun y => ∑ τ : Equiv.Perm (Fin d), partialDeriv j (permFun τ w) y) x (Pi.single i 1) =
        ∑ τ : Equiv.Perm (Fin d), fderiv ℝ (partialDeriv j (permFun τ w)) x (Pi.single i 1)
      rw [hfd]
      exact map_sum (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin d → ℝ)) _ _
    rw [hsp_sum, Finset.mul_sum]
  have hzero_fn : (fun y => ∑ τ : Equiv.Perm (Fin d), permFun τ w y) = 0 := funext hwanti
  rw [hzero_fn] at hsum
  have hzero_rhs :
      ∑ i : Fin d, ∑ j : Fin d, ∫ x, secondPartial i j v x * secondPartial i j (0 : (Fin d → ℝ) → ℝ) x = 0 := by
    simp [secondPartial_zero]
  rw [hzero_rhs] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left hcard

lemma integral_mul_sq_le {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : Integrable (fun x => (f x) ^ 2))
    (hg : Integrable (fun x => (g x) ^ 2))
    (hfg : Integrable (fun x => f x * g x)) :
    (∫ x, f x * g x) ^ 2 ≤ (∫ x, (f x) ^ 2) * (∫ x, (g x) ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, (f x) ^ 2) + 2 * t * (∫ x, f x * g x) + (∫ x, (g x) ^ 2) := by
    intro t
    have h1 : t ^ 2 * (∫ x, (f x) ^ 2) + 2 * t * (∫ x, f x * g x) + (∫ x, (g x) ^ 2) =
        ∫ x, (t * f x + g x) ^ 2 := by
      have hexp : ∀ x, (t * f x + g x) ^ 2 = t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x) + (g x) ^ 2 :=
        fun x => by ring
      simp_rw [hexp]
      rw [integral_add_three (hf.const_mul (t ^ 2)) (hfg.const_mul (2 * t)) hg,
        integral_const_mul, integral_const_mul]
    rw [h1]
    exact integral_nonneg fun x => sq_nonneg _
  set A : ℝ := ∫ x, (f x) ^ 2
  set B : ℝ := ∫ x, f x * g x
  set C : ℝ := ∫ x, (g x) ^ 2
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  by_cases hA0 : A = 0
  · by_contra hlt
    push Not at hlt
    rw [hA0, zero_mul] at hlt
    have hB : B ≠ 0 := by intro hb; rw [hb] at hlt; norm_num at hlt
    have hq := hquad (-(C + 1) / (2 * B))
    rw [hA0, mul_zero, zero_add] at hq
    have : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by field_simp [hB]; ring
    linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hq := hquad (-B / A)
    have : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA0]; ring
    rw [this, div_nonneg_iff] at hq
    rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

end ClampedPlate
