module

public import Gromov.EqualMetrics.TameCalc

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Metric Set Topology MeasureTheory Gromov.Targets Gromov.Nash
open Gromov.EqualMetrics.SmoothOde Gromov.EqualMetrics.TameCalc

namespace Gromov.EqualMetrics.TameFlow

def mk2 (u t : ℝ) : R 2 := fun i => if i = 0 then u else t

lemma mk2_zero (u t : ℝ) : mk2 u t 0 = u := by simp [mk2]
lemma mk2_one (u t : ℝ) : mk2 u t 1 = t := by simp [mk2]
lemma mk2_eta (x : R 2) : mk2 (x 0) (x 1) = x := by
  funext i; fin_cases i <;> simp [mk2]

def partial1 (f : R 2 → ℝ) (x : R 2) : ℝ := fderiv ℝ f x (mk2 1 0)
def partial2 (f : R 2 → ℝ) (x : R 2) : ℝ := fderiv ℝ f x (mk2 0 1)

def vertScale (s : ℝ) : R 2 →L[ℝ] R 2 :=
  ContinuousLinearMap.pi fun i => if i = 0 then ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
    else s • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)

lemma vertScale_apply (s : ℝ) (x : R 2) : vertScale s x = mk2 (x 0) (s * x 1) := by
  funext i; fin_cases i <;> simp [vertScale, mk2]

lemma norm_vertScale_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ‖vertScale s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
  fin_cases i
  · simpa [vertScale] using norm_le_pi_norm x 0
  · change ‖s * x 1‖ ≤ ‖x‖
    rw [norm_mul, Real.norm_of_nonneg hs0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans (norm_le_pi_norm x 1)

lemma norm_iteratedFDeriv_vertScale_le {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : R 2) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y => f (mk2 (y 0) (s * y 1))) x‖ ≤
      ‖iteratedFDeriv ℝ i f (mk2 (x 0) (s * x 1))‖ := by
  have hfn : (fun y : R 2 => f (mk2 (y 0) (s * y 1))) = f ∘ vertScale s :=
    funext fun y => by simp [vertScale_apply]
  rw [hfn, (vertScale s).iteratedFDeriv_comp_right hf x (by simp), ← vertScale_apply s x]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _ : Fin i, ‖vertScale s‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (norm_vertScale_le hs0 hs1)
  exact mul_le_of_le_one_right (norm_nonneg _) hprod

lemma norm_iteratedFDeriv_partial_le {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : R 2) (hv : ‖v‖ ≤ 1) (x : R 2) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ f y v) x‖ ≤ ‖iteratedFDeriv ℝ (i + 1) f x‖ := by
  let ev : (R 2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hev : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    rw [one_mul]; exact (L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg L) hv)
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  change ‖iteratedFDeriv ℝ i (ev ∘ fderiv ℝ f) x‖ ≤ _
  rw [← norm_iteratedFDeriv_fderiv]
  exact (ev.norm_iteratedFDeriv_comp_left hdf.contDiffAt (by simp)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hev)

lemma norm_mk2_le_one (u t : ℝ) (hu : |u| ≤ 1) (ht : |t| ≤ 1) : ‖mk2 u t‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by fin_cases i <;> simpa [mk2]

lemma norm_iteratedFDeriv_coord_le (j : Fin 2) (x : R 2) (hx : |x j| ≤ 1) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y : R 2 => y j) x‖ ≤ 1 := by
  let L : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_le_pi_norm y j
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hx
  | succ i =>
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_one, show fderiv ℝ (fun y : R 2 => y j) x = L from L.hasFDerivAt.fderiv]
      exact hL
    | succ i =>
      rw [← norm_iteratedFDeriv_fderiv,
        show fderiv ℝ (fun y : R 2 => y j) = fun _ => L from funext fun y => L.hasFDerivAt.fderiv,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]
      simp

lemma contDiff_partial1 {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partial1 f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma contDiff_partial2 {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partial2 f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma contDiff_mk2_prod {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => mk2 (f x) (g x)) :=
  contDiff_pi.mpr fun i => by fin_cases i <;> simpa [mk2]

lemma partial2_slice_eq {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) (u t : ℝ) :
    partial2 f (mk2 u t) = deriv (fun r : ℝ => f (mk2 u r)) t := by
  let L : ℝ →L[ℝ] R 2 := ContinuousLinearMap.pi fun i => if i = 0 then 0 else ContinuousLinearMap.id ℝ ℝ
  have h1 : HasFDerivAt (fun r : ℝ => mk2 u r) L t :=
    hasFDerivAt_pi.mpr fun i => by
      fin_cases i
      · simpa [L, mk2] using hasFDerivAt_const u t
      · change HasFDerivAt (fun r : ℝ => r) (ContinuousLinearMap.id ℝ ℝ) t
        exact hasFDerivAt_id t
  have hd := (hf.differentiable (by simp) (mk2 u t)).hasFDerivAt.comp t h1
  have hhd : HasDerivAt (fun r : ℝ => f (mk2 u r)) (partial2 f (mk2 u t)) t := by
    refine hd.hasDerivAt.congr_deriv ?_
    change fderiv ℝ f (mk2 u t) (L 1) = fderiv ℝ f (mk2 u t) (mk2 0 1)
    congr 1; funext i; fin_cases i <;> simp [L, mk2]
  exact hhd.deriv.symm

lemma partial1_slice_eq {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) (u t : ℝ) :
    partial1 f (mk2 u t) = deriv (fun r : ℝ => f (mk2 r t)) u := by
  let L : ℝ →L[ℝ] R 2 := ContinuousLinearMap.pi fun i => if i = 0 then ContinuousLinearMap.id ℝ ℝ else 0
  have h1 : HasFDerivAt (fun r : ℝ => mk2 r t) L u :=
    hasFDerivAt_pi.mpr fun i => by
      fin_cases i
      · change HasFDerivAt (fun r : ℝ => r) (ContinuousLinearMap.id ℝ ℝ) u
        exact hasFDerivAt_id u
      · simpa [L, mk2] using hasFDerivAt_const t u
  have hd := (hf.differentiable (by simp) (mk2 u t)).hasFDerivAt.comp u h1
  have hhd : HasDerivAt (fun r : ℝ => f (mk2 r t)) (partial1 f (mk2 u t)) u := by
    refine hd.hasDerivAt.congr_deriv ?_
    change fderiv ℝ f (mk2 u t) (L 1) = fderiv ℝ f (mk2 u t) (mk2 1 0)
    congr 1; funext i; fin_cases i <;> simp [L, mk2]
  exact hhd.deriv.symm

private lemma iteratedFDeriv_slice_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ × E → ℝ} (hG : ContDiff ℝ ∞ G) (s : ℝ) (j : ℕ) (x : E) :
    iteratedFDeriv ℝ j (fun z => G (s, z)) x =
      (iteratedFDeriv ℝ j G (s, x)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  let inrL : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  induction j generalizing x with
  | zero => ext; simp
  | succ m ih =>
    have h1 : HasFDerivAt (fun z : E => (s, z)) inrL x :=
      (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
    have h2 : HasFDerivAt (iteratedFDeriv ℝ m G) (fderiv ℝ (iteratedFDeriv ℝ m G) (s, x)) (s, x) :=
      ((hG.iteratedFDeriv_right (by simp) : ContDiff ℝ ∞ _).differentiable (by simp) (s, x)).hasFDerivAt
    have hd := (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m => inrL)).hasFDerivAt.comp x (h2.comp x h1)
    have hfun : iteratedFDeriv ℝ m (fun z => G (s, z)) =
        (⇑(ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m => inrL)) ∘
          iteratedFDeriv ℝ m G ∘ Prod.mk s) := funext ih
    ext v
    rw [iteratedFDeriv_succ_apply_left, hfun, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMapL_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_succ_apply_left]
    rfl

private lemma iteratedFDeriv_slice_continuousOn {F : ℝ → R 2 → ℝ}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ univ)) (k : ℕ) :
    ContinuousOn (fun q : ℝ × R 2 => iteratedFDeriv ℝ k (F q.1) q.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  let inrL : R 2 →L[ℝ] ℝ × R 2 := ContinuousLinearMap.inr ℝ ℝ (R 2)
  have hOpen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (R 2))) := isOpen_Ioi.prod isOpen_univ
  have hfst : ContinuousOn (fun q : ℝ × R 2 => iteratedFDeriv ℝ k (Function.uncurry F) q) (Ioi (0 : ℝ) ×ˢ univ) := by
    have h1 := hF.continuousOn_iteratedFDerivWithin (m := k) (by simp) hOpen.uniqueDiffOn
    exact h1.congr fun q hq => (iteratedFDerivWithin_of_isOpen k hOpen hq).symm
  have hcomp_eq (q : ℝ × R 2) (hq : q ∈ Ioi (0 : ℝ) ×ˢ univ) :
      iteratedFDeriv ℝ k (F q.1) q.2 =
        (iteratedFDeriv ℝ k (Function.uncurry F) q).compContinuousLinearMap (fun _ => inrL) := by
    have hiter : ∀ m : ℕ, ∀ x : R 2,
        iteratedFDeriv ℝ m (fun y : R 2 => Function.uncurry F (q.1, y)) x =
          (iteratedFDeriv ℝ m (Function.uncurry F) (q.1, x)).compContinuousLinearMap (fun _ => inrL) := by
      intro m
      induction m with
      | zero => intro x; ext; simp [Function.uncurry]
      | succ m ih =>
        intro x
        have h1 : HasFDerivAt (fun y : R 2 => (q.1, y)) inrL x :=
          (hasFDerivAt_const q.1 x).prodMk (hasFDerivAt_id x)
        have hcd_m : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ m (Function.uncurry F)) (q.1, x) :=
          (hF.contDiffAt (hOpen.mem_nhds (show (q.1, x) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hq.1, trivial⟩))).iteratedFDeriv_right (m := ∞) (i := m) (by simp)
        have h2 : HasFDerivAt (iteratedFDeriv ℝ m (Function.uncurry F))
            (fderiv ℝ (iteratedFDeriv ℝ m (Function.uncurry F)) (q.1, x)) (q.1, x) :=
          (hcd_m.differentiableAt (by simp)).hasFDerivAt
        have hd := (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m => inrL)).hasFDerivAt.comp x (h2.comp x h1)
        have hfun : iteratedFDeriv ℝ m (fun y : R 2 => Function.uncurry F (q.1, y)) =
            (⇑(ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m => inrL)) ∘
              iteratedFDeriv ℝ m (Function.uncurry F) ∘ Prod.mk q.1) := funext ih
        ext v
        rw [iteratedFDeriv_succ_apply_left, hfun, hd.fderiv]
        simp only [ContinuousLinearMap.comp_apply,
          ContinuousMultilinearMap.compContinuousLinearMapL_apply,
          ContinuousMultilinearMap.compContinuousLinearMap_apply,
          iteratedFDeriv_succ_apply_left]
        rfl
    exact hiter k q.2
  exact ((ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => inrL)).continuous.comp_continuousOn hfst).congr
    fun q hq => hcomp_eq q hq

lemma hasFTaylor_integral_Ioc_R2 {F : ℝ → R 2 → ℝ} {m : ℕ} {x₀ : R 2}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ univ))
    {bound : ℕ → ℝ → ℝ}
    (hbound_int : ∀ j ≤ m, IntegrableOn (bound j) (Ioc (0 : ℝ) 1))
    (hbound : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ ball x₀ 1, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (F s) x‖ ≤ bound j s) :
    HasFTaylorSeriesUpToOn m
      (fun x : R 2 => ∫ s in Ioc (0 : ℝ) 1, F s x)
      (fun x j => ∫ s in Ioc (0 : ℝ) 1, iteratedFDeriv ℝ j (F s) x)
      (ball x₀ 1) := by
  have hOpen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (R 2))) := isOpen_Ioi.prod isOpen_univ
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound
    (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun x s => F s x)
    (p := fun x s j => iteratedFDeriv ℝ j (F s) x)
    (bound := bound) isOpen_ball ?_ ?_ ?_ ?_
  · intro x _ j _
    exact ((iteratedFDeriv_slice_continuousOn hF j).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s (hs : s ∈ Ioc (0 : ℝ) 1) => ⟨hs.1, trivial⟩)).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs x hx j hj
    exact hbound s hs x hx j (by exact_mod_cast hj)
  · intro j hj; exact hbound_int j (by exact_mod_cast hj)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hcd : ContDiff ℝ ∞ (F s) :=
      contDiff_iff_contDiffAt.mpr fun x =>
        (hF.contDiffAt (hOpen.mem_nhds (show (s, x) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hs.1, trivial⟩))).comp x (contDiffAt_const.prodMk contDiffAt_id)
    have h0 := ((hcd.of_le (by simp : (m : ℕ∞ω) ≤ ∞)).contDiffOn.ftaylorSeriesWithin uniqueDiffOn_univ).mono
      (subset_univ (ball x₀ 1))
    rw [ftaylorSeriesWithin_univ] at h0
    exact h0

lemma contDiff_integral_Ioc_R2 {F : ℝ → R 2 → ℝ}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ univ))
    (hbd : ∀ (x₀ : R 2) (j : ℕ), ∃ b : ℝ → ℝ, IntegrableOn b (Ioc (0 : ℝ) 1) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ ball x₀ 1, ‖iteratedFDeriv ℝ j (F s) x‖ ≤ b s) :
    ContDiff ℝ ∞ (fun x : R 2 => ∫ s in Ioc (0 : ℝ) 1, F s x) := by
  refine contDiff_infty.mpr fun m => contDiff_iff_contDiffAt.mpr fun x₀ => ?_
  choose b hb_int hb_le using fun j => hbd x₀ j
  exact (hasFTaylor_integral_Ioc_R2 hF (m := m) (x₀ := x₀) (bound := b)
    (fun j _ => hb_int j) (fun s hs x hx j _ => hb_le j s hs x hx)).contDiffOn.contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))

lemma norm_iteratedFDeriv_integral_Ioc_R2_le {F : ℝ → R 2 → ℝ} {k : ℕ} {x₀ : R 2}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ univ))
    (hbd : ∀ j ≤ k, ∃ b : ℝ → ℝ, IntegrableOn b (Ioc (0 : ℝ) 1) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ ball x₀ 1, ‖iteratedFDeriv ℝ j (F s) x‖ ≤ b s)
    {bk : ℝ → ℝ} (hbk_int : IntegrableOn bk (Ioc (0 : ℝ) 1))
    (hbk_le : ∀ s ∈ Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (F s) x₀‖ ≤ bk s) :
    ‖iteratedFDeriv ℝ k (fun x : R 2 => ∫ s in Ioc (0 : ℝ) 1, F s x) x₀‖ ≤
      ∫ s in Ioc (0 : ℝ) 1, bk s := by
  have hEx (j : ℕ) : ∃ b : ℝ → ℝ, j ≤ k → IntegrableOn b (Ioc (0 : ℝ) 1) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ ball x₀ 1, ‖iteratedFDeriv ℝ j (F s) x‖ ≤ b s := by
    by_cases h : j ≤ k
    · obtain ⟨b, h1, h2⟩ := hbd j h; exact ⟨b, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose b hb using hEx
  have htay := hasFTaylor_integral_Ioc_R2 hF (m := k) (x₀ := x₀) (bound := b)
    (fun j hj => (hb j hj).1) (fun s hs x hx j hj => (hb j hj).2 s hs x hx)
  have heq : iteratedFDeriv ℝ k (fun x : R 2 => ∫ s in Ioc (0 : ℝ) 1, F s x) x₀ =
      ∫ s in Ioc (0 : ℝ) 1, iteratedFDeriv ℝ k (F s) x₀ := by
    rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball (mem_ball_self zero_lt_one)]
    exact (htay.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl isOpen_ball.uniqueDiffOn
      (mem_ball_self zero_lt_one)).symm
  rw [heq]
  refine norm_integral_le_of_norm_le hbk_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hbk_le s hs

lemma contDiff_integral_const_Ioc_gen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {G : ℝ × E → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x : E => ∫ s in Ioc (0 : ℝ) 1, G (s, x)) := by
  let inrL : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  refine contDiff_infty.mpr fun m => contDiff_iff_contDiffAt.mpr fun x₀ => ?_
  have hEx (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ ball x₀ 1,
      ‖iteratedFDeriv ℝ j (fun z => G (s, z)) x‖ ≤ B := by
    have hc : Continuous (fun p : ℝ × E =>
        (iteratedFDeriv ℝ j G p).compContinuousLinearMap (fun _ => inrL)) :=
      (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => inrL)).continuous.comp
        (hG.iteratedFDeriv_right (m := ∞) (by simp)).continuous
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ 1)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max 0 M, le_max_left _ _, fun s hs x hx => ?_⟩
    rw [iteratedFDeriv_slice_eq hG s j x]
    exact (hM (s, x) ⟨Ioc_subset_Icc_self hs, ball_subset_closedBall hx⟩).trans (le_max_right _ _)
  choose B _ hB using hEx
  have htay : HasFTaylorSeriesUpToOn m
      (fun x : E => ∫ s in Ioc (0 : ℝ) 1, G (s, x))
      (fun x j => ∫ s in Ioc (0 : ℝ) 1, iteratedFDeriv ℝ j (fun z => G (s, z)) x) (ball x₀ 1) := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound
      (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (F := fun x s => G (s, x))
      (p := fun x s j => iteratedFDeriv ℝ j (fun z => G (s, z)) x)
      (bound := fun j _ => B j) isOpen_ball ?_ ?_ ?_ ?_
    · intro x _ j _
      rw [show (fun s => iteratedFDeriv ℝ j (fun z => G (s, z)) x) =
          fun s => (iteratedFDeriv ℝ j G (s, x)).compContinuousLinearMap (fun _ => inrL) from
        funext fun s => iteratedFDeriv_slice_eq hG s j x]
      exact ((ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => inrL)).continuous.comp
        ((hG.iteratedFDeriv_right (m := ∞) (by simp)).continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs x hx j _
      exact hB j s hs x hx
    · intro j _; exact integrableOn_const (by simp [Real.volume_Ioc])
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      have hcd : ContDiff ℝ ∞ (fun z => G (s, z)) := hG.comp (contDiff_const.prodMk contDiff_id)
      have h0 := ((hcd.of_le (by simp : (m : ℕ∞ω) ≤ ∞)).contDiffOn.ftaylorSeriesWithin uniqueDiffOn_univ).mono
        (subset_univ (ball x₀ 1))
      rw [ftaylorSeriesWithin_univ] at h0
      exact h0
  exact htay.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))

lemma norm_iteratedFDeriv_integral_const_Ioc_le {F : ℝ → R 2 → ℝ} {k : ℕ} {x₀ : R 2} {M : ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (hbd : ∀ s ∈ Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (F s) x₀‖ ≤ M) :
    ‖iteratedFDeriv ℝ k (fun x : R 2 => ∫ s in Ioc (0 : ℝ) 1, F s x) x₀‖ ≤ max 0 M := by
  let inrL : R 2 →L[ℝ] ℝ × R 2 := ContinuousLinearMap.inr ℝ ℝ (R 2)
  have hEx (j : ℕ) (_ : j ≤ k) : ∃ b : ℝ → ℝ, IntegrableOn b (Ioc (0 : ℝ) 1) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ ball x₀ 1, ‖iteratedFDeriv ℝ j (F s) x‖ ≤ b s := by
    have hc : Continuous (fun q : ℝ × R 2 =>
        (iteratedFDeriv ℝ j (Function.uncurry F) q).compContinuousLinearMap (fun _ => inrL)) :=
      (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => inrL)).continuous.comp
        (hF.iteratedFDeriv_right (m := ∞) (by simp)).continuous
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall x₀ 1)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨fun _ => max 0 B, integrableOn_const (by simp [Real.volume_Ioc]), fun s hs x hx => ?_⟩
    rw [show iteratedFDeriv ℝ j (F s) x = _ from iteratedFDeriv_slice_eq hF s j x]
    exact (hB (s, x) ⟨Ioc_subset_Icc_self hs, ball_subset_closedBall hx⟩).trans (le_max_right _ _)
  have hle := norm_iteratedFDeriv_integral_Ioc_R2_le hF.contDiffOn hEx
    (bk := fun _ => max 0 M) (integrableOn_const (by simp [Real.volume_Ioc]))
    (fun s hs => (hbd s hs).trans (le_max_right _ _))
  simpa [Real.volume_Ioc] using hle

lemma integrableOn_rpow_log (j : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ j) (Ioc (0 : ℝ) 1) := by
  have hint_half : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hint_tq : IntegrableOn (fun s : ℝ => s ^ (-(3 / 4 : ℝ))) (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  refine (hint_half.add (hint_tq.const_mul ((4 : ℝ) ^ j * (j.factorial : ℝ)))).mono'
    (((continuousOn_id.rpow_const (s := Ioc (0 : ℝ) 1) fun s hs => Or.inl hs.1.ne').mul
      ((ContinuousOn.sup continuousOn_const (Real.continuousOn_log.mono (fun s (hs : s ∈ Ioc (0 : ℝ) 1) => hs.1.ne')).abs).pow j)).aestronglyMeasurable
      measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _) (pow_nonneg (by positivity) j))]
  have hlog_nn : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs.1.le hs.2)
  have hlog_abs : |Real.log s| = -Real.log s := abs_of_nonpos (Real.log_nonpos hs.1.le hs.2)
  have hmax_le : (max 1 |Real.log s|) ^ j ≤ 1 + |Real.log s| ^ j := by
    rcases le_or_gt 1 |Real.log s| with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h.le, one_pow]; linarith [pow_nonneg (abs_nonneg (Real.log s)) j]
  have hexp := Real.pow_div_factorial_le_exp (-Real.log s / 4) (by linarith) j
  have hexp_eq : Real.exp (-Real.log s / 4) = s ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_def_of_pos hs.1]; congr 1; ring
  have hpow_le : |Real.log s| ^ j ≤ (4 : ℝ) ^ j * (j.factorial : ℝ) * s ^ (-(1 / 4 : ℝ)) := by
    rw [hexp_eq, ← hlog_abs, div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < j.factorial),
      div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ j)] at hexp
    linarith
  have hrp : s ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 4 : ℝ)) = s ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hs.1]; norm_num
  calc s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ j
      ≤ s ^ (-(1 / 2 : ℝ)) * (1 + (4 : ℝ) ^ j * (j.factorial : ℝ) * s ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hs.1.le _)
    _ = s ^ (-(1 / 2 : ℝ)) + (4 : ℝ) ^ j * (j.factorial : ℝ) * s ^ (-(3 / 4 : ℝ)) := by
        rw [mul_add, mul_one, ← mul_assoc, mul_comm (s ^ _), mul_assoc, hrp]

def psingP (β : R 2 → ℝ) (x : R 2) : ℝ :=
  x 1 * ∫ σ in Ioc (0 : ℝ) 1, ∫ τ in Ioc (0 : ℝ) 1, partial2 β (mk2 (x 0) (σ * τ * x 1))

def psingH (β G : R 2 → ℝ) (x : R 2) : ℝ :=
  ∫ τ in Ioc (0 : ℝ) 1, (1 - τ) * partial2 (partial2 (fun y => Real.exp (psingP β y) * G y)) (mk2 (x 0) (τ * x 1))

def psingU (β G : R 2 → ℝ) (x : R 2) : ℝ :=
  (x 1) ^ 2 * ∫ s in Ioc (0 : ℝ) 1, s ^ (β (mk2 (x 0) 0) + 1) * psingH β G (mk2 (x 0) (s * x 1))

def psingW (β G : R 2 → ℝ) (x : R 2) : ℝ :=
  Real.exp (-psingP β x) * psingU β G x

lemma contDiff_psingP {β : R 2 → ℝ} (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (psingP β) := by
  let p0 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hdβ := contDiff_partial2 hβ
  have hinner : ContDiff ℝ ∞ (fun q : ℝ × R 2 =>
      ∫ τ in Ioc (0 : ℝ) 1, partial2 β (mk2 (q.2 0) (q.1 * τ * q.2 1))) :=
    contDiff_integral_const_Ioc_gen (E := ℝ × R 2)
      (G := fun p => partial2 β (mk2 (p.2.2 0) (p.2.1 * p.1 * p.2.2 1)))
      (hdβ.comp (contDiff_mk2_prod
        (p0.contDiff.comp (contDiff_snd.comp contDiff_snd))
        (((contDiff_fst.comp contDiff_snd).mul contDiff_fst).mul
          (p1.contDiff.comp (contDiff_snd.comp contDiff_snd)))))
  have houter := contDiff_integral_const_Ioc_gen (E := R 2) hinner
  exact p1.contDiff.mul houter

lemma contDiff_psingH {β G : R 2 → ℝ} (hβ : ContDiff ℝ ∞ β) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (psingH β G) := by
  have hf : ContDiff ℝ ∞ (fun y => Real.exp (psingP β y) * G y) :=
    (Real.contDiff_exp.comp (contDiff_psingP hβ)).mul hG
  have hd2 := contDiff_partial2 (contDiff_partial2 hf)
  let p0 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  exact contDiff_integral_const_Ioc_gen (E := R 2)
    ((contDiff_const.sub contDiff_fst).mul
      (hd2.comp (contDiff_mk2_prod (p0.contDiff.comp contDiff_snd)
        (contDiff_fst.mul (p1.contDiff.comp contDiff_snd)))))

lemma contDiff_psingU {β G : R 2 → ℝ} (hβ : ContDiff ℝ ∞ β) (hG : ContDiff ℝ ∞ G)
    (hβ_lo : ∀ u : ℝ, -(3 / 2 : ℝ) < β (mk2 u 0))
    (hβ_hi : ∀ u : ℝ, β (mk2 u 0) < -(1 / 2 : ℝ)) :
    ContDiff ℝ ∞ (psingU β G) := by
  have hH := contDiff_psingH hβ hG
  let p0 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let β₀ : R 2 → ℝ := fun x => β (mk2 (x 0) 0)
  have hβ₀_cd : ContDiff ℝ ∞ β₀ := hβ.comp (contDiff_mk2_prod p0.contDiff contDiff_const)
  let F : ℝ → R 2 → ℝ := fun s x => s ^ (β₀ x + 1) * psingH β G (mk2 (x 0) (s * x 1))
  have hF_on : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioi (0 : ℝ) ×ˢ univ) := by
    refine ContDiffOn.mul ?_ ?_
    · have heq : EqOn (fun q : ℝ × R 2 => q.1 ^ (β₀ q.2 + 1))
          (fun q : ℝ × R 2 => Real.exp ((β₀ q.2 + 1) * Real.log q.1)) (Ioi (0 : ℝ) ×ˢ univ) :=
        fun q hq => by dsimp only; rw [Real.rpow_def_of_pos hq.1, mul_comm]
      have hlog : ContDiffOn ℝ ∞ (fun q : ℝ × R 2 => Real.log q.1) (Ioi (0 : ℝ) ×ˢ univ) :=
        fun q hq => (Real.contDiffAt_log.mpr hq.1.ne').comp_contDiffWithinAt q contDiff_fst.contDiffWithinAt
      exact (Real.contDiff_exp.comp_contDiffOn (((hβ₀_cd.comp contDiff_snd).add contDiff_const).contDiffOn.mul hlog)).congr heq
    · exact (hH.comp (contDiff_mk2_prod (p0.contDiff.comp contDiff_snd)
        (contDiff_fst.mul (p1.contDiff.comp contDiff_snd)))).contDiffOn
  have hI_cd : ContDiff ℝ ∞ (fun x : R 2 => ∫ s in Ioc (0 : ℝ) 1, F s x) := by
    refine contDiff_integral_Ioc_R2 hF_on fun x₀ j => ?_
    let Kseg : Set (R 2) := Set.pi Set.univ fun _ : Fin 2 => Icc (-(‖x₀‖ + 1)) (‖x₀‖ + 1)
    have hKseg : IsCompact Kseg := isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨Mβ, hMβ_one, hMβ⟩ := compact_control (isCompact_closedBall x₀ 1)
      (fun y _ => hβ₀_cd.contDiffAt) j
    obtain ⟨MH, _, hMH⟩ := compact_control hKseg (fun y _ => hH.contDiffAt) j
    obtain ⟨Mr, _, hMr⟩ := rpow_exp_tame_bound j 0
    have hseg_mem {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {x : R 2} (hx : x ∈ ball x₀ 1) :
        mk2 (x 0) (s * x 1) ∈ Kseg := by
      have hxn : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have := mem_ball.mp hx; rw [dist_eq_norm] at this
        have htr := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at htr; linarith
      intro i _
      fin_cases i
      · exact abs_le.mp ((by simpa using norm_le_pi_norm x 0 : |x 0| ≤ ‖x‖).trans hxn)
      · refine abs_le.mp ?_
        have h1 : |x 1| ≤ ‖x‖ := by simpa using norm_le_pi_norm x 1
        calc |s * x 1| = s * |x 1| := by rw [abs_mul, abs_of_pos hs.1]
          _ ≤ 1 * (‖x₀‖ + 1) := mul_le_mul hs.2 (h1.trans hxn) (abs_nonneg _) zero_le_one
          _ = ‖x₀‖ + 1 := one_mul _
    refine ⟨fun s => 2 ^ j * (Mr Mβ * (s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ j)) * MH,
      IntegrableOn.congr_fun ((integrableOn_rpow_log j).const_mul (2 ^ j * Mr Mβ * MH))
        (fun s _ => by ring) measurableSet_Ioc, fun s hs x hx => ?_⟩
    have hsr : ContDiff ℝ ∞ (fun y : R 2 => s ^ (β₀ y + 1)) := by
      have heq : (fun y : R 2 => s ^ (β₀ y + 1)) = fun y => Real.exp ((β₀ y + 1) * Real.log s) :=
        funext fun y => by rw [Real.rpow_def_of_pos hs.1, mul_comm]
      rw [heq]; exact Real.contDiff_exp.comp ((hβ₀_cd.add contDiff_const).mul contDiff_const)
    have hsH : ContDiff ℝ ∞ (fun y : R 2 => psingH β G (mk2 (y 0) (s * y 1))) :=
      hH.comp (contDiff_mk2_prod p0.contDiff (contDiff_const.mul p1.contDiff))
    have hb1 : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y : R 2 => s ^ (β₀ y + 1)) x‖ ≤
        Mr Mβ * (s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ j) * (1 : ℝ) ^ (i - 0) :=
      hMr hs.1 hs.2 hβ₀_cd (hβ_lo (x 0)) (hβ_hi (x 0)) le_rfl hMβ_one
        (fun i hi => by simpa using hMβ x (ball_subset_closedBall hx) i hi)
    have hb2 : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y : R 2 => psingH β G (mk2 (y 0) (s * y 1))) x‖ ≤
        MH * (1 : ℝ) ^ (i - 0) := fun i hi => by
      simpa using (norm_iteratedFDeriv_vertScale_le hH hs.1.le hs.2 x i).trans
        (hMH (mk2 (x 0) (s * x 1)) (hseg_mem hs hx) i hi)
    simpa using mul_tame_bound hsr hsH le_rfl hb1 hb2 j le_rfl
  exact (p1.contDiff.pow 2).mul hI_cd

lemma contDiff_psingW {β G : R 2 → ℝ} (hβ : ContDiff ℝ ∞ β) (hG : ContDiff ℝ ∞ G)
    (hβ_lo : ∀ u : ℝ, -(3 / 2 : ℝ) < β (mk2 u 0))
    (hβ_hi : ∀ u : ℝ, β (mk2 u 0) < -(1 / 2 : ℝ)) :
    ContDiff ℝ ∞ (psingW β G) :=
  (Real.contDiff_exp.comp (contDiff_psingP hβ).neg).mul (contDiff_psingU hβ hG hβ_lo hβ_hi)

private lemma psingP_slice {β : R 2 → ℝ} (hβ : ContDiff ℝ ∞ β) (u t : ℝ) :
    psingP β (mk2 u t) = singP (fun r => β (mk2 u r)) t := by
  dsimp only [psingP, singP]; rw [mk2_zero, mk2_one]
  congr 1; apply setIntegral_congr_fun measurableSet_Ioc; intro σ _
  apply setIntegral_congr_fun measurableSet_Ioc; intro τ _
  exact partial2_slice_eq hβ u (σ * τ * t)

private lemma psingH_slice {β G : R 2 → ℝ} (hβ : ContDiff ℝ ∞ β) (hG : ContDiff ℝ ∞ G) (u t : ℝ) :
    psingH β G (mk2 u t) = singH (fun r => β (mk2 u r)) (fun r => G (mk2 u r)) t := by
  have hf : ContDiff ℝ ∞ (fun y => Real.exp (psingP β y) * G y) :=
    (Real.contDiff_exp.comp (contDiff_psingP hβ)).mul hG
  have h1 : ∀ r : ℝ, partial2 (fun y => Real.exp (psingP β y) * G y) (mk2 u r) =
      deriv (fun s => Real.exp (singP (fun w => β (mk2 u w)) s) * G (mk2 u s)) r := fun r => by
    rw [partial2_slice_eq hf u r]; congr 1; funext s; rw [psingP_slice hβ u s]
  dsimp only [psingH, singH]; rw [mk2_zero, mk2_one]
  apply setIntegral_congr_fun measurableSet_Ioc; intro τ _
  dsimp only; congr 1
  rw [partial2_slice_eq (contDiff_partial2 hf) u (τ * t),
    show (fun r => partial2 (fun y => Real.exp (psingP β y) * G y) (mk2 u r)) =
      deriv (fun s => Real.exp (singP (fun w => β (mk2 u w)) s) * G (mk2 u s)) from funext h1]

private lemma psingW_slice {β G : R 2 → ℝ} (hβ : ContDiff ℝ ∞ β) (hG : ContDiff ℝ ∞ G) (u t : ℝ) :
    psingW β G (mk2 u t) = singW (fun r => β (mk2 u r)) (fun r => G (mk2 u r)) t := by
  dsimp only [psingW, singW, psingU, singU]; rw [mk2_zero, mk2_one, psingP_slice hβ u t]
  congr 2; apply setIntegral_congr_fun measurableSet_Ioc; intro s _
  dsimp only; rw [psingH_slice hβ hG u (s * t)]

lemma psingW_eq {β G : R 2 → ℝ} (hβ : ContDiff ℝ ∞ β) (hG : ContDiff ℝ ∞ G)
    (hβ_lo : ∀ u : ℝ, -(3 / 2 : ℝ) < β (mk2 u 0))
    (hβ_hi : ∀ u : ℝ, β (mk2 u 0) < -(1 / 2 : ℝ))
    (hG0 : ∀ u : ℝ, G (mk2 u 0) = 0)
    (hdG0 : ∀ u : ℝ, partial2 G (mk2 u 0) = 0) (x : R 2) :
    x 1 * partial2 (psingW β G) x + β x * psingW β G x = G x := by
  conv_lhs => rw [← mk2_eta x]
  conv_rhs => rw [← mk2_eta x]
  rw [mk2_one, partial2_slice_eq (contDiff_psingW hβ hG hβ_lo hβ_hi) (x 0) (x 1),
    show (fun r => psingW β G (mk2 (x 0) r)) = singW (fun r => β (mk2 (x 0) r)) (fun r => G (mk2 (x 0) r)) from
      funext fun r => psingW_slice hβ hG (x 0) r,
    psingW_slice hβ hG (x 0) (x 1)]
  have hβs : ContDiff ℝ ∞ (fun r : ℝ => β (mk2 (x 0) r)) := hβ.comp (contDiff_mk2_prod contDiff_const contDiff_id)
  have hGs : ContDiff ℝ ∞ (fun r : ℝ => G (mk2 (x 0) r)) := hG.comp (contDiff_mk2_prod contDiff_const contDiff_id)
  have hd0 : deriv (fun r : ℝ => G (mk2 (x 0) r)) 0 = 0 := by rw [← partial2_slice_eq hG (x 0) 0, hdG0 (x 0)]
  exact singW_eq hβs hGs (by linarith [hβ_lo (x 0)]) (hG0 (x 0)) hd0 (x 1)

lemma psingW_zero {β G : R 2 → ℝ} (u : ℝ) : psingW β G (mk2 u 0) = 0 := by
  simp [psingW, psingU, mk2_one]

lemma partial2_psingW_zero {β G : R 2 → ℝ} (hβ : ContDiff ℝ ∞ β) (hG : ContDiff ℝ ∞ G)
    (hβ_lo : ∀ u : ℝ, -(3 / 2 : ℝ) < β (mk2 u 0))
    (hβ_hi : ∀ u : ℝ, β (mk2 u 0) < -(1 / 2 : ℝ)) (u : ℝ) :
    partial2 (psingW β G) (mk2 u 0) = 0 := by
  rw [partial2_slice_eq (contDiff_psingW hβ hG hβ_lo hβ_hi) u 0,
    show (fun r => psingW β G (mk2 u r)) = singW (fun r => β (mk2 u r)) (fun r => G (mk2 u r)) from
      funext fun r => psingW_slice hβ hG u r]
  exact deriv_singW_zero (hβ.comp (contDiff_mk2_prod contDiff_const contDiff_id))
    (hG.comp (contDiff_mk2_prod contDiff_const contDiff_id)) (by linarith [hβ_lo u])

lemma psingW_tame_bound (m k : ℕ) :
    ∃ M : ℝ → ℝ, (∀ b, 1 ≤ b → 1 ≤ M b) ∧
      ∀ {β G : R 2 → ℝ} {x : R 2} {B E t : ℝ},
        ContDiff ℝ ∞ β → ContDiff ℝ ∞ G →
        (∀ u : ℝ, -(3 / 2 : ℝ) < β (mk2 u 0)) →
        (∀ u : ℝ, β (mk2 u 0) < -(1 / 2 : ℝ)) →
        |x 1| ≤ 1 → 1 ≤ t → 1 ≤ B → 0 ≤ E →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ i ≤ m + 3,
          ‖iteratedFDeriv ℝ i β (mk2 (x 0) (s * x 1))‖ ≤ B * t ^ (i - (k + 1))) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ i ≤ m + 2,
          ‖iteratedFDeriv ℝ i G (mk2 (x 0) (s * x 1))‖ ≤ E * t ^ i) →
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i (psingW β G) x‖ ≤ M B * E * t ^ (i + 2) := by
  obtain ⟨Me, hMe_one, hMe⟩ := exp_tame_bound (n := 2) (m + 2) k
  obtain ⟨Mr, hMr_one, hMr⟩ := rpow_exp_tame_bound m k
  let CP : ℝ → ℝ := fun b => 2 ^ (m + 2) * b
  let CE : ℝ → ℝ := fun b => 2 ^ (m + 2) * Me (CP b) * Real.exp (CP b)
  let CH : ℝ → ℝ := fun b => 2 ^ (m + 2) * CE b
  let CI : ℝ → ℝ := fun b => 2 ^ m * Mr b * (2 + (4 : ℝ) ^ (m + 1) * (m.factorial : ℝ)) * CH b
  let CU : ℝ → ℝ := fun b => 2 ^ m * (2 ^ m) * CI b
  let M : ℝ → ℝ := fun b => max 1 (2 ^ m * CE b * CU b)
  refine ⟨M, fun b _ => le_max_left _ _, fun {β G x B E t} hβ hG hβ_lo hβ_hi hx1 ht hB hE hβ_bd hG_bd i hi => ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hCP_one : 1 ≤ CP B := by dsimp [CP]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m + 2)]
  let p0 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hP_cd : ContDiff ℝ ∞ (psingP β) := contDiff_psingP hβ
  have hH_cd : ContDiff ℝ ∞ (psingH β G) := contDiff_psingH hβ hG
  have hU_cd : ContDiff ℝ ∞ (psingU β G) := contDiff_psingU hβ hG hβ_lo hβ_hi
  have hP_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ≤ m + 2,
      ‖iteratedFDeriv ℝ a (psingP β) (mk2 (x 0) (s * x 1))‖ ≤ CP B * t ^ (a - k) := by
    intro s hs a ha
    let y : R 2 := mk2 (x 0) (s * x 1)
    have hy1 : |y 1| ≤ 1 := by
      dsimp only [y]; rw [mk2_one, abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans hx1
    have hcoord : ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j (fun z : R 2 => z 1) y‖ ≤ 1 * t ^ (j - k) :=
      fun j _ => (norm_iteratedFDeriv_coord_le 1 y hy1 j).trans
        (by rw [one_mul]; exact one_le_pow₀ ht)
    have hinner_bd (σ : ℝ) (hσ : σ ∈ Ioc (0 : ℝ) 1) (j : ℕ) (hj : j ≤ m + 2) :
        ‖iteratedFDeriv ℝ j (fun z : R 2 => ∫ τ in Ioc (0 : ℝ) 1,
          partial2 β (mk2 (z 0) (σ * τ * z 1))) y‖ ≤ B * t ^ (j - k) := by
      have hF : ContDiff ℝ ∞ (Function.uncurry fun τ (z : R 2) => partial2 β (mk2 (z 0) (σ * τ * z 1))) :=
        (contDiff_partial2 hβ).comp (contDiff_mk2_prod (p0.contDiff.comp contDiff_snd)
          ((contDiff_const.mul contDiff_fst).mul (p1.contDiff.comp contDiff_snd)))
      have hle := norm_iteratedFDeriv_integral_const_Ioc_le hF (k := j) (x₀ := y) (M := B * t ^ (j - k))
        fun τ hτ => by
          have hst0 : 0 ≤ σ * τ := mul_nonneg hσ.1.le hτ.1.le
          have hst1 : σ * τ ≤ 1 := (mul_le_of_le_one_left hτ.1.le hσ.2).trans hτ.2
          have h1 := norm_iteratedFDeriv_vertScale_le (contDiff_partial2 hβ) hst0 hst1 y j
          have h2 := norm_iteratedFDeriv_partial_le hβ (mk2 0 1) (norm_mk2_le_one 0 1 (by norm_num) (by norm_num))
            (mk2 (y 0) (σ * τ * y 1)) j
          have h3 := hβ_bd (σ * τ * s) ⟨mul_nonneg hst0 hs.1, (mul_le_of_le_one_left hs.1 hst1).trans hs.2⟩ (j + 1) (by omega)
          have hpt : mk2 (y 0) (σ * τ * y 1) = mk2 (x 0) (σ * τ * s * x 1) := by
            simp [y, mk2_zero, mk2_one, mul_assoc]
          rw [hpt] at h1 h2
          exact (h1.trans h2).trans (by simpa [Nat.add_sub_add_right] using h3)
      exact hle.trans (max_le (mul_nonneg hB0 (pow_nonneg ht0 _)) le_rfl)
    have houter_cd : ContDiff ℝ ∞ (fun z : R 2 => ∫ σ in Ioc (0 : ℝ) 1,
        ∫ τ in Ioc (0 : ℝ) 1, partial2 β (mk2 (z 0) (σ * τ * z 1))) := by
      have h1 : ContDiff ℝ ∞ (fun q : ℝ × R 2 => ∫ τ in Ioc (0 : ℝ) 1,
          partial2 β (mk2 (q.2 0) (q.1 * τ * q.2 1))) :=
        contDiff_integral_const_Ioc_gen (E := ℝ × R 2)
          ((contDiff_partial2 hβ).comp (contDiff_mk2_prod
            (p0.contDiff.comp (contDiff_snd.comp contDiff_snd))
            (((contDiff_fst.comp contDiff_snd).mul contDiff_fst).mul
              (p1.contDiff.comp (contDiff_snd.comp contDiff_snd)))))
      exact contDiff_integral_const_Ioc_gen (E := R 2) h1
    have houter_bd : ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j (fun z : R 2 => ∫ σ in Ioc (0 : ℝ) 1,
        ∫ τ in Ioc (0 : ℝ) 1, partial2 β (mk2 (z 0) (σ * τ * z 1))) y‖ ≤ B * t ^ (j - k) := fun j hj => by
      have hF : ContDiff ℝ ∞ (Function.uncurry fun σ (z : R 2) =>
          ∫ τ in Ioc (0 : ℝ) 1, partial2 β (mk2 (z 0) (σ * τ * z 1))) :=
        contDiff_integral_const_Ioc_gen (E := ℝ × R 2)
          ((contDiff_partial2 hβ).comp (contDiff_mk2_prod
            (p0.contDiff.comp (contDiff_snd.comp contDiff_snd))
            (((contDiff_fst.comp contDiff_snd).mul contDiff_fst).mul
              (p1.contDiff.comp (contDiff_snd.comp contDiff_snd)))))
      exact (norm_iteratedFDeriv_integral_const_Ioc_le hF (k := j) (x₀ := y) (M := B * t ^ (j - k))
        fun σ hσ => hinner_bd σ hσ j hj).trans (max_le (mul_nonneg hB0 (pow_nonneg ht0 _)) le_rfl)
    have hres := mul_tame_bound p1.contDiff houter_cd ht hcoord houter_bd a ha
    change ‖iteratedFDeriv ℝ a (psingP β) y‖ ≤ CP B * t ^ (a - k)
    have heq_f : psingP β = fun z => p1 z * ∫ σ in Ioc (0 : ℝ) 1, ∫ τ in Ioc (0 : ℝ) 1, partial2 β (mk2 (z 0) (σ * τ * z 1)) := rfl
    rw [heq_f]; simpa [CP, mul_one] using hres
  have hexp_pos_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ≤ m + 2,
      ‖iteratedFDeriv ℝ a (fun z => Real.exp (psingP β z)) (mk2 (x 0) (s * x 1))‖ ≤ (Me (CP B) * Real.exp (CP B)) * t ^ (a - k) :=
    fun s hs a ha => hMe hP_cd ht hCP_one (hP_bd s hs) a ha
  have hexp_neg_bd : ∀ a ≤ m, ‖iteratedFDeriv ℝ a (fun z => Real.exp (-psingP β z)) x‖ ≤ CE B * t ^ (a - k) := by
    have hPneg : ∀ a ≤ m + 2, ‖iteratedFDeriv ℝ a (fun z => -psingP β z) x‖ ≤ CP B * t ^ (a - k) := by
      intro a ha
      have h0 := hP_bd 1 ⟨zero_le_one, le_rfl⟩ a ha
      rw [one_mul, mk2_eta] at h0
      rwa [show (fun z => -psingP β z) = -psingP β from rfl, iteratedFDeriv_neg_apply, norm_neg]
    intro a ha
    refine (hMe hP_cd.neg ht hCP_one hPneg a (by omega)).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0 _))
    dsimp only [CE]
    have h2 : (1 : ℝ) ≤ 2 ^ (m + 2) := one_le_pow₀ (by norm_num)
    have hm1 : 0 ≤ Me (CP B) := zero_le_one.trans (hMe_one _ hCP_one)
    calc Me (CP B) * Real.exp (CP B)
        = 1 * (Me (CP B) * Real.exp (CP B)) := (one_mul _).symm
      _ ≤ 2 ^ (m + 2) * (Me (CP B) * Real.exp (CP B)) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hm1 (Real.exp_pos _).le)
      _ = 2 ^ (m + 2) * Me (CP B) * Real.exp (CP B) := by ring
  have hf_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ≤ m + 2,
      ‖iteratedFDeriv ℝ a (fun z => Real.exp (psingP β z) * G z) (mk2 (x 0) (s * x 1))‖ ≤
        CE B * E * t ^ a := by
    intro s hs a ha
    have h1 : ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j (fun z => Real.exp (psingP β z)) (mk2 (x 0) (s * x 1))‖ ≤
        (Me (CP B) * Real.exp (CP B)) * t ^ (j - 0) := fun j hj =>
      (hexp_pos_bd s hs j hj).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega))
        (mul_nonneg (zero_le_one.trans (hMe_one _ hCP_one)) (Real.exp_pos _).le))
    have h2 : ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j G (mk2 (x 0) (s * x 1))‖ ≤ E * t ^ (j - 0) :=
      fun j hj => by simpa using hG_bd s hs j hj
    have hmul := mul_tame_bound (Real.contDiff_exp.comp hP_cd) hG ht h1 h2 a ha
    simpa [CE, mul_assoc] using hmul
  have hH_bd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ≤ m,
      ‖iteratedFDeriv ℝ a (psingH β G) (mk2 (x 0) (s * x 1))‖ ≤ CH B * E * t ^ (a + 2) := by
    intro s hs a ha
    let y : R 2 := mk2 (x 0) (s * x 1)
    let f : R 2 → ℝ := fun z => Real.exp (psingP β z) * G z
    have hf_cd : ContDiff ℝ ∞ f := (Real.contDiff_exp.comp hP_cd).mul hG
    have hF : ContDiff ℝ ∞ (Function.uncurry fun τ (z : R 2) =>
        (1 - τ) * partial2 (partial2 f) (mk2 (z 0) (τ * z 1))) :=
      (contDiff_const.sub contDiff_fst).mul
        ((contDiff_partial2 (contDiff_partial2 hf_cd)).comp
          (contDiff_mk2_prod (p0.contDiff.comp contDiff_snd) (contDiff_fst.mul (p1.contDiff.comp contDiff_snd))))
    have hle := norm_iteratedFDeriv_integral_const_Ioc_le hF (k := a) (x₀ := y)
      (M := CH B * E * t ^ (a + 2)) fun τ hτ => by
        have h1τ_nn : 0 ≤ 1 - τ := by linarith [hτ.2]
        have h1τ_le : 1 - τ ≤ 1 := by linarith [hτ.1]
        have hsm : iteratedFDeriv ℝ a (fun z => (1 - τ) * partial2 (partial2 f) (mk2 (z 0) (τ * z 1))) y =
            (1 - τ) • iteratedFDeriv ℝ a (fun z => partial2 (partial2 f) (mk2 (z 0) (τ * z 1))) y := by
          change iteratedFDeriv ℝ a ((1 - τ) • fun z => partial2 (partial2 f) (mk2 (z 0) (τ * z 1))) y = _
          exact iteratedFDeriv_const_smul_apply
            (((contDiff_partial2 (contDiff_partial2 hf_cd)).comp
              (contDiff_mk2_prod p0.contDiff (contDiff_const.mul p1.contDiff))).contDiffAt.of_le (by simp))
        rw [hsm, norm_smul, Real.norm_of_nonneg h1τ_nn]
        have h1 := norm_iteratedFDeriv_vertScale_le (contDiff_partial2 (contDiff_partial2 hf_cd))
          hτ.1.le hτ.2 y a
        have h2 := norm_iteratedFDeriv_partial_le (contDiff_partial2 hf_cd) (mk2 0 1)
          (norm_mk2_le_one 0 1 (by norm_num) (by norm_num)) (mk2 (y 0) (τ * y 1)) a
        have h3 := norm_iteratedFDeriv_partial_le hf_cd (mk2 0 1)
          (norm_mk2_le_one 0 1 (by norm_num) (by norm_num)) (mk2 (y 0) (τ * y 1)) (a + 1)
        have hpt : mk2 (y 0) (τ * y 1) = mk2 (x 0) (τ * s * x 1) := by
          simp [y, mk2_zero, mk2_one, mul_assoc]
        rw [hpt] at h1 h2 h3
        have hτs : τ * s ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hτ.1.le hs.1, (mul_le_of_le_one_left hs.1 hτ.2).trans hs.2⟩
        have htot : ‖iteratedFDeriv ℝ a (fun z => partial2 (partial2 f) (mk2 (z 0) (τ * z 1))) y‖ ≤
            (2 ^ (m + 2) * (CE B * E)) * t ^ (a + 2) := by
          have h1' : ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j (fun z => Real.exp (psingP β z)) (mk2 (x 0) (τ * s * x 1))‖ ≤
              (Me (CP B) * Real.exp (CP B)) * t ^ (j - 0) := fun j hj =>
            (hexp_pos_bd (τ * s) hτs j hj).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega))
                (mul_nonneg (zero_le_one.trans (hMe_one _ hCP_one)) (Real.exp_pos _).le))
          have h2' : ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j G (mk2 (x 0) (τ * s * x 1))‖ ≤ E * t ^ (j - 0) :=
            fun j hj => by simpa using hG_bd (τ * s) hτs j hj
          have hres := mul_tame_bound (Real.contDiff_exp.comp hP_cd) hG ht h1' h2' (a + 2) (by omega)
          rw [Nat.sub_zero] at hres
          have h2pow : (1 : ℝ) ≤ 2 ^ (m + 2) := one_le_pow₀ (by norm_num)
          have hfac_nn : 0 ≤ Me (CP B) * Real.exp (CP B) * E * t ^ (a + 2) :=
            mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans (hMe_one _ hCP_one)) (Real.exp_pos _).le) hE) (pow_nonneg ht0 _)
          have hbd_f : ‖iteratedFDeriv ℝ (a + 2) f (mk2 (x 0) (τ * s * x 1))‖ ≤
              (2 ^ (m + 2) * CE B * E) * t ^ (a + 2) := by
            calc ‖iteratedFDeriv ℝ (a + 2) f (mk2 (x 0) (τ * s * x 1))‖
                ≤ 2 ^ (m + 2) * (Me (CP B) * Real.exp (CP B)) * E * t ^ (a + 2) := hres
              _ = 2 ^ (m + 2) * 1 * (Me (CP B) * Real.exp (CP B) * E * t ^ (a + 2)) := by ring
              _ ≤ 2 ^ (m + 2) * 2 ^ (m + 2) * (Me (CP B) * Real.exp (CP B) * E * t ^ (a + 2)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2pow (by positivity)) hfac_nn
              _ = (2 ^ (m + 2) * CE B * E) * t ^ (a + 2) := by dsimp only [CE]; ring
          exact ((h1.trans h2).trans h3).trans (by simpa [mul_assoc] using hbd_f)
        exact (mul_le_of_le_one_left (norm_nonneg _) h1τ_le).trans (by simpa [CH, mul_assoc] using htot)
    have hnn : 0 ≤ CH B * E * t ^ (a + 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (hMe_one _ hCP_one))) (Real.exp_pos _).le)) hE) (pow_nonneg ht0 _)
    exact le_trans hle (max_le hnn le_rfl)
  let β₀ : R 2 → ℝ := fun z => β (mk2 (z 0) 0)
  have hβ₀_cd : ContDiff ℝ ∞ β₀ := hβ.comp (contDiff_mk2_prod p0.contDiff contDiff_const)
  have hβ₀_bd : ∀ j ≤ m, ‖iteratedFDeriv ℝ j β₀ x‖ ≤ B * t ^ (j - k) := fun j hj => by
    have h1 := norm_iteratedFDeriv_vertScale_le hβ (s := 0) le_rfl zero_le_one x j
    simp only [zero_mul] at h1
    have h2 := hβ_bd 0 ⟨le_rfl, zero_le_one⟩ j (by omega)
    simp only [zero_mul] at h2
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hB0)
  let F_U : ℝ → R 2 → ℝ := fun s z => s ^ (β₀ z + 1) * psingH β G (mk2 (z 0) (s * z 1))
  have hFU_on : ContDiffOn ℝ ∞ (Function.uncurry F_U) (Ioi (0 : ℝ) ×ˢ univ) := by
    refine ContDiffOn.mul ?_ ?_
    · have heq : EqOn (fun q : ℝ × R 2 => q.1 ^ (β₀ q.2 + 1))
          (fun q : ℝ × R 2 => Real.exp ((β₀ q.2 + 1) * Real.log q.1)) (Ioi (0 : ℝ) ×ˢ univ) :=
        fun q hq => by dsimp only; rw [Real.rpow_def_of_pos hq.1, mul_comm]
      have hlog : ContDiffOn ℝ ∞ (fun q : ℝ × R 2 => Real.log q.1) (Ioi (0 : ℝ) ×ˢ univ) :=
        fun q hq => (Real.contDiffAt_log.mpr hq.1.ne').comp_contDiffWithinAt q contDiff_fst.contDiffWithinAt
      exact (Real.contDiff_exp.comp_contDiffOn (((hβ₀_cd.comp contDiff_snd).add contDiff_const).contDiffOn.mul hlog)).congr heq
    · exact (hH_cd.comp (contDiff_mk2_prod (p0.contDiff.comp contDiff_snd)
        (contDiff_fst.mul (p1.contDiff.comp contDiff_snd)))).contDiffOn
  have hI_ex (j : ℕ) (hj : j ≤ m) : ∃ b : ℝ → ℝ, IntegrableOn b (Ioc (0 : ℝ) 1) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z ∈ ball x 1, ‖iteratedFDeriv ℝ j (F_U s) z‖ ≤ b s := by
    let Kseg : Set (R 2) := Set.pi Set.univ fun _ : Fin 2 => Icc (-(‖x‖ + 1)) (‖x‖ + 1)
    have hKseg : IsCompact Kseg := isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨Mβ, hMβ_one, hMβ⟩ := compact_control (isCompact_closedBall x 1) (fun y _ => hβ₀_cd.contDiffAt) j
    obtain ⟨MH, _, hMH⟩ := compact_control hKseg (fun y _ => hH_cd.contDiffAt) j
    obtain ⟨Mr', _, hMr'⟩ := rpow_exp_tame_bound j 0
    have hseg_mem {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {z : R 2} (hz : z ∈ ball x 1) :
        mk2 (z 0) (s * z 1) ∈ Kseg := by
      have hzn : ‖z‖ ≤ ‖x‖ + 1 := by
        have := mem_ball.mp hz; rw [dist_eq_norm] at this
        have htr := norm_add_le (z - x) x; rw [sub_add_cancel] at htr; linarith
      intro idx _; fin_cases idx
      · exact abs_le.mp ((by simpa using norm_le_pi_norm z 0 : |z 0| ≤ ‖z‖).trans hzn)
      · refine abs_le.mp ?_
        have h1 : |z 1| ≤ ‖z‖ := by simpa using norm_le_pi_norm z 1
        calc |s * z 1| = s * |z 1| := by rw [abs_mul, abs_of_pos hs.1]
          _ ≤ 1 * (‖x‖ + 1) := mul_le_mul hs.2 (h1.trans hzn) (abs_nonneg _) zero_le_one
          _ = ‖x‖ + 1 := one_mul _
    refine ⟨fun s => 2 ^ j * (Mr' Mβ * (s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ j)) * MH,
      IntegrableOn.congr_fun ((integrableOn_rpow_log j).const_mul (2 ^ j * Mr' Mβ * MH))
        (fun s _ => by ring) measurableSet_Ioc, fun s hs z hz => ?_⟩
    have hsr : ContDiff ℝ ∞ (fun y : R 2 => s ^ (β₀ y + 1)) := by
      have heq : (fun y : R 2 => s ^ (β₀ y + 1)) = fun y => Real.exp ((β₀ y + 1) * Real.log s) :=
        funext fun y => by rw [Real.rpow_def_of_pos hs.1, mul_comm]
      rw [heq]; exact Real.contDiff_exp.comp ((hβ₀_cd.add contDiff_const).mul contDiff_const)
    have hsH : ContDiff ℝ ∞ (fun y : R 2 => psingH β G (mk2 (y 0) (s * y 1))) :=
      hH_cd.comp (contDiff_mk2_prod p0.contDiff (contDiff_const.mul p1.contDiff))
    have hb1 := hMr' hs.1 hs.2 hβ₀_cd (hβ_lo (z 0)) (hβ_hi (z 0)) le_rfl hMβ_one
      (fun a ha => by simpa using hMβ z (ball_subset_closedBall hz) a ha)
    have hb2 : ∀ a ≤ j, ‖iteratedFDeriv ℝ a (fun y : R 2 => psingH β G (mk2 (y 0) (s * y 1))) z‖ ≤
        MH * (1 : ℝ) ^ (a - 0) := fun a ha => by
      simpa using (norm_iteratedFDeriv_vertScale_le hH_cd hs.1.le hs.2 z a).trans
        (hMH (mk2 (z 0) (s * z 1)) (hseg_mem hs hz) a ha)
    simpa using mul_tame_bound hsr hsH le_rfl hb1 hb2 j le_rfl
  have hI_bd : ∀ a ≤ m, ‖iteratedFDeriv ℝ a (fun z : R 2 => ∫ s in Ioc (0 : ℝ) 1, F_U s z) x‖ ≤
      CI B * E * t ^ (a + 2) := by
    intro a ha
    let bk : ℝ → ℝ := fun s =>
      (2 ^ m * Mr B * (CH B * E * t ^ (a + 2))) * (s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ m)
    have hbk_int : IntegrableOn bk (Ioc (0 : ℝ) 1) := (integrableOn_rpow_log m).const_mul _
    have hbk_le : ∀ s ∈ Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ a (F_U s) x‖ ≤ bk s := by
      intro s hs
      have hsr : ContDiff ℝ ∞ (fun y : R 2 => s ^ (β₀ y + 1)) := by
        have heq : (fun y : R 2 => s ^ (β₀ y + 1)) = fun y => Real.exp ((β₀ y + 1) * Real.log s) :=
          funext fun y => by rw [Real.rpow_def_of_pos hs.1, mul_comm]
        rw [heq]; exact Real.contDiff_exp.comp ((hβ₀_cd.add contDiff_const).mul contDiff_const)
      have hsH : ContDiff ℝ ∞ (fun y : R 2 => psingH β G (mk2 (y 0) (s * y 1))) :=
        hH_cd.comp (contDiff_mk2_prod p0.contDiff (contDiff_const.mul p1.contDiff))
      have hb1 : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y : R 2 => s ^ (β₀ y + 1)) x‖ ≤
          (Mr B * (s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ m)) * t ^ (j - 0) := fun j hj =>
        (hMr hs.1 hs.2 hβ₀_cd (hβ_lo (x 0)) (hβ_hi (x 0)) ht hB hβ₀_bd j hj).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega))
            (mul_nonneg (zero_le_one.trans (hMr_one B hB))
              (mul_nonneg (Real.rpow_nonneg hs.1.le _) (pow_nonneg (by positivity) m))))
      have hb2 : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y : R 2 => psingH β G (mk2 (y 0) (s * y 1))) x‖ ≤
          (CH B * E * t ^ 2) * t ^ (j - 0) := fun j hj => by
        have h1 := norm_iteratedFDeriv_vertScale_le hH_cd hs.1.le hs.2 x j
        have h2 := hH_bd s (Ioc_subset_Icc_self hs) j hj
        refine (h1.trans h2).trans (le_of_eq ?_)
        rw [Nat.sub_zero, pow_add]; ring
      have hmul := mul_tame_bound hsr hsH ht hb1 hb2 a ha
      refine hmul.trans (le_of_eq ?_)
      dsimp only [bk]; rw [Nat.sub_zero, pow_add]; ring
    have hle := norm_iteratedFDeriv_integral_Ioc_R2_le hFU_on (fun j hj => hI_ex j (hj.trans ha)) hbk_int hbk_le
    refine hle.trans ?_
    dsimp only [bk]; rw [integral_const_mul]
    have hCH_nn : 0 ≤ CH B := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (hMe_one _ hCP_one))) (Real.exp_pos _).le)
    have hfac_nn : 0 ≤ 2 ^ m * Mr B * (CH B * E * t ^ (a + 2)) :=
      mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (hMr_one B hB))) (mul_nonneg (mul_nonneg hCH_nn hE) (pow_nonneg ht0 _))
    exact (mul_le_mul_of_nonneg_left (integral_rpow_log_le m) hfac_nn).trans (le_of_eq (by dsimp [CI]; ring))
  have hsq_bd : ∀ a ≤ m, ‖iteratedFDeriv ℝ a (fun z : R 2 => (z 1) ^ 2) x‖ ≤ 2 ^ m * t ^ (a - 0) := by
    have hc1 : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun z : R 2 => z 1) x‖ ≤ 1 * t ^ (j - 0) :=
      fun j _ => (norm_iteratedFDeriv_coord_le 1 x hx1 j).trans (by rw [one_mul]; exact one_le_pow₀ ht)
    intro a ha
    have h := mul_tame_bound p1.contDiff p1.contDiff ht hc1 hc1 a ha
    simpa only [sq, p1, ContinuousLinearMap.proj_apply, mul_one, Nat.sub_zero] using h
  have hI_cd : ContDiff ℝ ∞ (fun z : R 2 => ∫ s in Ioc (0 : ℝ) 1, F_U s z) := by
    refine contDiff_integral_Ioc_R2 hFU_on fun x₀ j => ?_
    let Kseg : Set (R 2) := Set.pi Set.univ fun _ : Fin 2 => Icc (-(‖x₀‖ + 1)) (‖x₀‖ + 1)
    have hKseg : IsCompact Kseg := isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨Mβ, hMβ_one, hMβ⟩ := compact_control (isCompact_closedBall x₀ 1) (fun y _ => hβ₀_cd.contDiffAt) j
    obtain ⟨MH, _, hMH⟩ := compact_control hKseg (fun y _ => hH_cd.contDiffAt) j
    obtain ⟨Mr', _, hMr'⟩ := rpow_exp_tame_bound j 0
    have hseg_mem {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {z : R 2} (hz : z ∈ ball x₀ 1) :
        mk2 (z 0) (s * z 1) ∈ Kseg := by
      have hzn : ‖z‖ ≤ ‖x₀‖ + 1 := by
        have := mem_ball.mp hz; rw [dist_eq_norm] at this
        have htr := norm_add_le (z - x₀) x₀; rw [sub_add_cancel] at htr; linarith
      intro idx _; fin_cases idx
      · exact abs_le.mp ((by simpa using norm_le_pi_norm z 0 : |z 0| ≤ ‖z‖).trans hzn)
      · refine abs_le.mp ?_
        have h1 : |z 1| ≤ ‖z‖ := by simpa using norm_le_pi_norm z 1
        calc |s * z 1| = s * |z 1| := by rw [abs_mul, abs_of_pos hs.1]
          _ ≤ 1 * (‖x₀‖ + 1) := mul_le_mul hs.2 (h1.trans hzn) (abs_nonneg _) zero_le_one
          _ = ‖x₀‖ + 1 := one_mul _
    refine ⟨fun s => 2 ^ j * (Mr' Mβ * (s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ j)) * MH,
      IntegrableOn.congr_fun ((integrableOn_rpow_log j).const_mul (2 ^ j * Mr' Mβ * MH))
        (fun s _ => by ring) measurableSet_Ioc, fun s hs z hz => ?_⟩
    have hsr : ContDiff ℝ ∞ (fun y : R 2 => s ^ (β₀ y + 1)) := by
      have heq : (fun y : R 2 => s ^ (β₀ y + 1)) = fun y => Real.exp ((β₀ y + 1) * Real.log s) :=
        funext fun y => by rw [Real.rpow_def_of_pos hs.1, mul_comm]
      rw [heq]; exact Real.contDiff_exp.comp ((hβ₀_cd.add contDiff_const).mul contDiff_const)
    have hsH : ContDiff ℝ ∞ (fun y : R 2 => psingH β G (mk2 (y 0) (s * y 1))) :=
      hH_cd.comp (contDiff_mk2_prod p0.contDiff (contDiff_const.mul p1.contDiff))
    have hb1 := hMr' hs.1 hs.2 hβ₀_cd (hβ_lo (z 0)) (hβ_hi (z 0)) le_rfl hMβ_one
      (fun a ha => by simpa using hMβ z (ball_subset_closedBall hz) a ha)
    have hb2 : ∀ a ≤ j, ‖iteratedFDeriv ℝ a (fun y : R 2 => psingH β G (mk2 (y 0) (s * y 1))) z‖ ≤
        MH * (1 : ℝ) ^ (a - 0) := fun a ha => by
      simpa using (norm_iteratedFDeriv_vertScale_le hH_cd hs.1.le hs.2 z a).trans
        (hMH (mk2 (z 0) (s * z 1)) (hseg_mem hs hz) a ha)
    simpa using mul_tame_bound hsr hsH le_rfl hb1 hb2 j le_rfl
  have hU_bd : ∀ a ≤ m, ‖iteratedFDeriv ℝ a (psingU β G) x‖ ≤ CU B * E * t ^ (a + 2) := fun a ha => by
    have hI_bd' : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun z : R 2 => ∫ s in Ioc (0 : ℝ) 1, F_U s z) x‖ ≤
        (CI B * E * t ^ 2) * t ^ (j - 0) := fun j hj =>
      (hI_bd j hj).trans (le_of_eq (by rw [Nat.sub_zero, pow_add]; ring))
    have hmul := mul_tame_bound (p1.contDiff.pow 2) hI_cd ht hsq_bd hI_bd' a ha
    refine hmul.trans (le_of_eq ?_)
    dsimp only [CU]; rw [Nat.sub_zero, pow_add]; ring
  have hexp_neg_bd' : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun z => Real.exp (-psingP β z)) x‖ ≤
      CE B * t ^ (j - 0) := fun j hj =>
    (hexp_neg_bd j hj).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega))
      (mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (hMe_one _ hCP_one))) (Real.exp_pos _).le))
  have hU_bd' : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (psingU β G) x‖ ≤ (CU B * E * t ^ 2) * t ^ (j - 0) :=
    fun j hj => (hU_bd j hj).trans (le_of_eq (by rw [Nat.sub_zero, pow_add]; ring))
  have hW_mul := mul_tame_bound (Real.contDiff_exp.comp hP_cd.neg) hU_cd ht hexp_neg_bd' hU_bd' i hi
  refine hW_mul.trans ?_
  have heq : 2 ^ m * CE B * (CU B * E * t ^ 2) * t ^ (i - 0) =
      (2 ^ m * CE B * CU B) * E * t ^ (i + 2) := by
    rw [Nat.sub_zero, pow_add]; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hE) (pow_nonneg ht0 _)

end Gromov.EqualMetrics.TameFlow
end
