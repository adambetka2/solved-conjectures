module

public import FiniteGLR.GradientForm
public import FiniteGLR.SpinNorm

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Physics Set Topology Filter

namespace FiniteGLR.Elliptic

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Frame n} {T : Source n E} {χ : Vec n → ℝ} {u : Vec n → E} {x : Vec n}

def Spans (F : Frame n) (x : Vec n) : Prop :=
  ∀ y : Vec n, ∃ t : Vec n, y = ∑ i, t i • F i x

theorem Spans.ext {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hs : Spans F x) {B : Vec n →L[ℝ] V} (h : ∀ i, B (F i x) = 0) : B = 0 := by
  ext y
  obtain ⟨t,ht⟩ := hs y
  rw [ht]
  simp [map_sum, map_smul, h]

omit [InnerProductSpace ℝ E] in
theorem sum_norm_zero {I : Type} [Fintype I] {v : I → E}
    (h : 2 * ∑ i, ‖v i‖ ^ 2 = 0) (i : I) : v i = 0 := by
  have hh : ∑ j, ‖v j‖ ^ 2 = 0 := by linarith
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖v j‖).mp
    hh i (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

theorem fieldForm_at_zero (F : Frame n) (T : Source n E) (x : Vec n)
    (z : Jet n E) (h : ‖z.1.1‖ ^ 2 = 0) :
    fieldForm F T x z = 2 * ∑ i, ‖z.1.2 (F i x)‖ ^ 2 := by
  simp [fieldForm, norm_eq_zero.mp (sq_eq_zero_iff.mp h)]

theorem gradientForm_pos (T : Source n E) (χ : Vec n → ℝ) (hs : Spans F x)
    (z : Jet n E) (hz : ‖z.1.1‖ ^ 2 = 0) (hf : fieldForm F T x z = 0) (hn : z ≠ 0) :
    0 < gradientForm F T χ x z := by
  rw [fieldForm_at_zero F T x z hz] at hf
  have hD : z.1.2 = 0 := hs.ext (sum_norm_zero hf)
  have he : gradientForm F T χ x z = ∑ j, 2 * ∑ i, ‖z.2 (eVec j) (F i x)‖ ^ 2 := by
    simp [gradientForm, gradientTerm, hD]
  rw [he]
  refine lt_of_le_of_ne (by positivity) ?_
  intro h
  have hv : z.1.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have hw (j : Fin n) : z.2 (eVec j) = 0 :=
    hs.ext (sum_norm_zero ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp
      h.symm j (Finset.mem_univ _)))
  apply hn
  refine Prod.ext (Prod.ext hv hD) ?_
  have hcoord : Spans (fun j _ => eVec j) x := fun v => ⟨v,vector_expand v⟩
  exact hcoord.ext hw

variable [FiniteDimensional ℝ E] {K : Set (Vec n)}

theorem bernstein (hK : IsCompact K) (hF : ∀ x ∈ K, ∀ i, ContDiffAt ℝ ∞ (F i) x)
    (hT : ∀ x ∈ K, ContDiffAt ℝ ∞ T x) (hχ : ∀ x ∈ K, ContDiffAt ℝ ∞ χ x)
    (hs : ∀ x ∈ K, Spans F x) :
    ∃ a : ℝ, 0 < a ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (u : Vec n → E) (x : Vec n), x ∈ K → (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y) →
        (lap F u =ᶠ[𝓝 x] fun y => T y (first u y)) →
          slopeSum u x ≤ lap F (test χ u a) x + c * ‖u x‖ ^ 2 := by
  have hP : QuadraticOn K (gradientForm F T χ) :=
    ⟨fun y hy => gradientForm_continuous (hF _ hy) (hT _ hy) (hχ _ hy),
      fun y _ => gradientForm_smul F T χ y⟩
  have hQ : QuadraticOn K (fieldForm F T) :=
    ⟨fun y hy => fieldForm_continuous (hF _ hy) (hT _ hy), fun y _ => fieldForm_smul F T y⟩
  have hR : QuadraticOn K (fun _ (z : Jet n E) => ‖z.1.1‖ ^ 2) := by
    constructor
    · intro y _ z
      fun_prop
    · intro y _ r z
      simp only [Prod.smul_fst, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  obtain ⟨a,ha,c,hc,h⟩ := quadratic_bound hK hP hQ hR (fun _ _ _ => sq_nonneg _)
    (fun y _ z hz => by rw [fieldForm_at_zero F T y z hz]; positivity)
    (fun y hy z => gradientForm_pos T χ (hs y hy) z)
  refine ⟨a,ha,c,hc,?_⟩
  intro u y hy hu he
  rw [lap_test a (hF _ hy) (hT _ hy) (hχ _ hy) hu he]
  have hb : 0 ≤ gradientForm F T χ y (jet χ u y) + a * fieldForm F T y (jet χ u y) +
      c * ‖u y‖ ^ 2 := h y hy (jet χ u y)
  linarith

omit [FiniteDimensional ℝ E] in
theorem slope_nonneg (u : Vec n → E) (x : Vec n) : 0 ≤ slopeSum u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem interior_slope (hK : IsCompact K) (hF : ∀ x ∈ K, ∀ i, ContDiffAt ℝ ∞ (F i) x)
    (hT : ∀ x ∈ K, ContDiffAt ℝ ∞ T x) (hχ : ContDiff ℝ ∞ χ)
    (hc : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hk : tsupport χ ⊆ K) (hs : ∀ x ∈ K, Spans F x) :
    ∃ b : ℝ, 0 < b ∧ ∀ (u : Vec n → E) (N : ℝ),
      (∀ x ∈ K, ‖u x‖ ≤ N) →
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y) →
      (∀ x ∈ K, lap F u =ᶠ[𝓝 x] fun y => T y (first u y)) →
      ∀ y ∈ K, χ y * χ y * slopeSum u y ≤ b * N ^ 2 := by
  obtain ⟨a,ha,c,hc',h⟩ := bernstein hK hF hT (fun _ _ => hχ.contDiffAt) hs
  refine ⟨c+a,add_pos hc' ha,?_⟩
  intro u N hN hu he y hy
  have ht (x : Vec n) (hx : x ∈ K) := test_smooth a hχ.contDiffAt (hu x hx).self_of_nhds
  obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn ⟨y,hy⟩
    (show ContinuousOn (test χ u a) K from fun x hx => (ht x hx).continuousAt.continuousWithinAt)
  have hz' : ‖u z‖ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hN z hz) _
  have bound : χ z * χ z * slopeSum u z ≤ c * ‖u z‖ ^ 2 := by
    by_cases h0 : χ z = 0
    · simp only [h0, mul_zero, zero_mul]
      positivity
    have hm : K ∈ 𝓝 z := Filter.mem_of_superset
      (hχ.continuous.continuousAt.eventually_ne h0) (fun _ hne =>
        hk (subset_closure (show _ ∈ Function.support χ from hne)))
    have hh := lap_nonpos F (ht z hz) (hmax.isLocalMax hm)
    have h₁ : χ z * χ z ≤ 1 := (mul_le_of_le_one_left (hc z).1 (hc z).2).trans (hc z).2
    exact (mul_le_of_le_one_left (slope_nonneg u z) h₁).trans
      ((h u z hz (hu z hz) (he z hz)).trans (add_le_of_nonpos_left hh))
  calc
    _ ≤ test χ u a y := le_add_of_nonneg_right (by positivity)
    _ ≤ test χ u a z := hmax hy
    _ ≤ (c + a) * ‖u z‖ ^ 2 := by rw [test, add_mul]; exact add_le_add_left bound _
    _ ≤ _ := mul_le_mul_of_nonneg_left hz' (by positivity)

omit [FiniteDimensional ℝ E] in
theorem fderiv_bound {M : ℝ} (hm : 0 ≤ M) (h : slopeSum u x ≤ M ^ 2) :
    ‖fderiv ℝ u x‖ ≤ n * M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hi (i : Fin n) : ‖fderiv ℝ u x (eVec i)‖ ≤ M := by
    refine (sq_le_sq₀ (norm_nonneg _) hm).mp ?_
    exact (Finset.single_le_sum (f := fun j => ‖dir (eVec j) u x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h
  calc
    _ = ‖∑ i, v i • fderiv ℝ u x (eVec i)‖ := by
      conv_lhs => rw [vector_expand v]
      simp only [map_sum, map_smul]
    _ ≤ ∑ i, ‖v i • fderiv ℝ u x (eVec i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, ‖v‖ * M := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm v i) (hi i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem local_control {U : Set (Vec n)} (hU : IsOpen U) (hx : x ∈ U)
    (hF : ∀ y ∈ U, ∀ i, ContDiffAt ℝ ∞ (F i) y)
    (hT : ∀ y ∈ U, ContDiffAt ℝ ∞ T y) (hs : ∀ y ∈ U, Spans F y) :
    ∀ᶠ y in 𝓝 x, ∀ (u : Vec n → E) (N : ℝ), 0 < N →
      (∀ z ∈ U, ‖u z‖ ≤ N) → (∀ z ∈ U, ContDiffAt ℝ ∞ u z) →
      (∀ z ∈ U, lap F u z = T z (first u z)) → u x = 0 → ‖u y‖ < N := by
  obtain ⟨χ,hχU,hχK,hχd,hχr,hχx⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds hx)
  let K := tsupport χ
  have hc : ContDiff ℝ ∞ χ := hχd
  obtain ⟨b,hb,hb'⟩ := interior_slope (K := K) hχK
    (fun z hz => hF z (hχU hz)) (fun z hz => hT z (hχU hz)) hc
    (fun z => hχr (mem_range_self z)) Subset.rfl (fun z hz => hs z (hχU hz))
  let C := (n : ℝ) * (2 * Real.sqrt b)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (hc.continuous.continuousAt.eventually (lt_mem_nhds (show (1/2 : ℝ) < χ x by rw [hχx]; norm_num)))
  have hK (z : Vec n) (hz : z ∈ Metric.ball x r) : z ∈ K :=
    subset_closure (show z ∈ Function.support χ from (lt_trans (by norm_num) (hr' hz)).ne')
  have hsmall : ∀ᶠ y in 𝓝 x, C * ‖y - x‖ < 1 := by
    exact (show ContinuousAt (fun y => C * ‖y - x‖) x by fun_prop).eventually
      (gt_mem_nhds (by simp))
  filter_upwards [Metric.ball_mem_nhds x hr,hsmall] with y hy hy'
  intro u N hN hbound hu he hzero
  have hne (z : Vec n) (hz : z ∈ K) := hU.eventually_mem (hχU hz)
  have hgrad (z : Vec n) (hz : z ∈ Metric.ball x r) : ‖fderiv ℝ u z‖ ≤ C * N := by
    have hg := hb' u N (fun t ht => hbound t (hχU ht))
      (fun t ht => (hne t ht).mono (hu ·)) (fun t ht => (hne t ht).mono (he ·)) z (hK z hz)
    change ‖fderiv ℝ u z‖ ≤ n * (2 * Real.sqrt b) * N
    rw [mul_assoc]
    apply fderiv_bound (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hb.le]
    have hhalf : (1 / 2 : ℝ) < χ z := hr' hz
    have hl : 1 / 4 ≤ χ z * χ z := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hl (slope_nonneg u z)]
  have him := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => diff (hu z (hχU (hK z hz)))) hgrad (Metric.mem_ball_self hr) hy
  rw [hzero,sub_zero] at him
  exact him.trans_lt (by nlinarith [mul_lt_mul_of_pos_right hy' hN])

theorem Generators.local_control {U : Set (Vec n)} {c : Fin n → E →L[ℝ] E}
    {B : Vec n → E →L[ℝ] E} (hc : Generators c) (hU : IsOpen U) (hx : x ∈ U)
    (hF : ∀ y ∈ U, ∀ i, ContDiffAt ℝ ∞ (F i) y)
    (hB : ∀ y ∈ U, ContDiffAt ℝ ∞ B y) (hs : ∀ y ∈ U, Spans F y) :
    ∀ᶠ y in 𝓝 x, ∀ (u : Vec n → E) (N : ℝ), 0 < N →
      (∀ z ∈ U, ‖u z‖ ≤ N) → (∀ z ∈ U, ContDiffAt ℝ ∞ u z) →
      (∀ z ∈ U, frameDirac F c B u z = 0) → u x = 0 → ‖u y‖ < N := by
  filter_upwards [Elliptic.local_control hU hx hF
    (fun z hz => lower_smooth (c := c) (hF z hz) (hB z hz)) hs] with y hy
  intro u N hN hbound hu he
  exact hy u N hN hbound hu (fun z hz => hc.square (hF z hz) (hB z hz) (hu z hz)
    ((hU.eventually_mem hz).mono (fun w hw => he w hw)))

end FiniteGLR.Elliptic
end
