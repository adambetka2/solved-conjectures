module

public import SquareGap.Range.MeanBounds

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.NonabelianRigidity
open Results.YMLiteral4DSU2

namespace Results.YMSquareBound.Range

def upperCurve (s : ℝ) : ℝ :=
  (s ^ 4 + 7680 * s ^ 2 + 460800 * s + 11059200) / (2304 * (s ^ 2 + 80 * s + 960) ^ 2)

def lowerCurve (s : ℝ) : ℝ :=
  (76800 + 1920 * s + 32 * s ^ 2 - s ^ 3) / (4 * (s ^ 2 + 144 * s + 1920) ^ 2)

def curveSlope (s : ℝ) : ℝ :=
  5 * (s ^ 4 - 72 * s ^ 3 - 8640 * s ^ 2 - 414720 * s - 8294400) / (72 * (s ^ 2 + 80 * s + 960) ^ 3)

lemma upperCurve_pos {s : ℝ} (h : 0 ≤ s) : 0 < upperCurve s := by unfold upperCurve; positivity

lemma lowerCurve_pos {s : ℝ} (h : 0 ≤ s) (h1 : s ≤ 36) : 0 < lowerCurve s := by
  unfold lowerCurve
  refine div_pos ?_ (by positivity)
  have := pow_le_pow_left₀ h h1 3
  linarith [sq_nonneg s]

lemma upperCurve_diff {s : ℝ} (h : 0 ≤ s) : HasDerivAt upperCurve (curveSlope s) s := by
  have d := hasDerivAt_id' s
  have p := (((d.pow 4).add ((d.pow 2).const_mul 7680)).add (d.const_mul 460800)).add_const 11059200
  have q := ((((d.pow 2).add (d.const_mul 80)).add_const 960).pow 2).const_mul 2304
  refine (p.div q (by dsimp; positivity)).congr_deriv ?_
  unfold curveSlope
  dsimp
  field_simp
  ring

lemma curveSlope_nonpos {s : ℝ} (h : 0 ≤ s) (h1 : s ≤ 64) : curveSlope s ≤ 0 := by
  unfold curveSlope
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  linarith [pow_nonneg h 3, sq_nonneg s, mul_le_mul_of_nonneg_right h1 (pow_nonneg h 3)]

lemma curveSlope_diff {s : ℝ} (h : 0 ≤ s) (h1 : s ≤ 64) :
    ∃ d : ℝ, HasDerivAt curveSlope d s ∧ 0 ≤ d := by
  refine ⟨5 * (796262400 + 49766400 * s + 1278720 * s ^ 2 + 19200 * s ^ 3 + 148 * s ^ 4 - s ^ 5) /
    (36 * (s ^ 2 + 80 * s + 960) ^ 4), ?_, ?_⟩
  · have d := hasDerivAt_id' s
    have p := (((((d.pow 4).sub ((d.pow 3).const_mul 72)).sub ((d.pow 2).const_mul 8640)).sub
      (d.const_mul 414720)).sub_const 8294400).const_mul 5
    have q := ((((d.pow 2).add (d.const_mul 80)).add_const 960).pow 3).const_mul 72
    refine (p.div q (by dsimp; positivity)).congr_deriv ?_
    dsimp
    field_simp
    ring
  · apply div_nonneg _ (by positivity)
    linarith [pow_nonneg h 4, pow_nonneg h 3, sq_nonneg s, mul_le_mul_of_nonneg_right h1 (pow_nonneg h 4)]

lemma lowerCurve_diff {s : ℝ} (h : 0 ≤ s) (h1 : s ≤ 64) :
    ∃ d : ℝ, HasDerivAt lowerCurve d s ∧ d ≤ 0 := by
  refine ⟨(s ^ 4 - 208 * s ^ 3 - 11520 * s ^ 2 - 460800 * s - 18432000) /
    (4 * (s ^ 2 + 144 * s + 1920) ^ 3), ?_, ?_⟩
  · have d := hasDerivAt_id' s
    have p := (((d.const_mul 1920).const_add 76800).add ((d.pow 2).const_mul 32)).sub (d.pow 3)
    have q := ((((d.pow 2).add (d.const_mul 144)).add_const 1920).pow 2).const_mul 4
    refine (p.div q (by dsimp; positivity)).congr_deriv ?_
    dsimp
    field_simp
    ring
  · apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    linarith [pow_nonneg h 3, sq_nonneg s, mul_le_mul_of_nonneg_right h1 (pow_nonneg h 3)]

lemma upperCurve_anti : AntitoneOn upperCurve (Icc 0 64) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := curveSlope) (convex_Icc _ _)
    (fun s hs => (upperCurve_diff hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (upperCurve_diff (interior_subset hs).1).hasDerivWithinAt)
    fun s hs => curveSlope_nonpos (interior_subset hs).1 (interior_subset hs).2

lemma lowerCurve_anti : AntitoneOn lowerCurve (Icc 0 64) := by
  have h : ∀ s ∈ Icc (0 : ℝ) 64, ∃ d : ℝ, HasDerivAt lowerCurve d s ∧ d ≤ 0 :=
    fun s hs => lowerCurve_diff hs.1 hs.2
  choose d hd hn using h
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [(hd s (interior_subset hs)).deriv]
  exact hn s (interior_subset hs)

lemma upperCurve_convex : ConvexOn ℝ (Icc 0 64) upperCurve := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun s hs => (upperCurve_diff hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (upperCurve_diff (interior_subset hs).1).differentiableAt.differentiableWithinAt) ?_
  have h : ∀ s ∈ Icc (0 : ℝ) 64, ∃ d : ℝ, HasDerivAt curveSlope d s ∧ 0 ≤ d :=
    fun s hs => curveSlope_diff hs.1 hs.2
  choose d hd hn using h
  have mono : MonotoneOn curveSlope (Icc 0 64) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd s (interior_subset hs)).deriv]
    exact hn s (interior_subset hs)
  intro x hx y hy hxy
  rw [(upperCurve_diff (interior_subset hx).1).deriv, (upperCurve_diff (interior_subset hy).1).deriv]
  exact mono (interior_subset hx) (interior_subset hy) hxy

def response (s m : ℝ) : ℝ := (s * m ^ 2 + 4 * m - 1) / (4 * s)

lemma response_mono {s m n : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (hmn : m ≤ n) : response s m ≤ response s n := by
  unfold response
  gcongr

lemma field_response {s : ℝ} (hs : 0 < s) :
    HasDerivAt psiSU2' (-response s (su2Mean √s / √s)) s := by
  have hr : 0 < √s := Real.sqrt_pos.mpr hs
  have hd : HasDerivAt (fun x : ℝ => 2 * x) 2 √s := by simpa using (hasDerivAt_id' √s).const_mul 2
  have h := (mean_drift hr).div hd (by positivity)
  refine (h.comp s (Real.hasDerivAt_sqrt hs.ne')).congr_deriv ?_
  unfold response drift
  generalize he : √s = r at *
  rw [← Real.sq_sqrt hs.le, he]
  field_simp
  ring

theorem curvature_bounds {s : ℝ} (hs : 0 < s) :
    ∃ d : ℝ, HasDerivAt psiSU2' d s ∧ -upperCurve s ≤ d ∧ d ≤ -lowerCurve s := by
  have hr : 0 < √s := Real.sqrt_pos.mpr hs
  have h := mean_bounds hr.le
  rw [Real.sq_sqrt hs.le] at h
  have low : lowMean s ≤ su2Mean √s / √s := (le_div_iff₀ hr).mpr (by rw [mul_comm]; exact h.1)
  have high : su2Mean √s / √s ≤ highMean s := (div_le_iff₀ hr).mpr (by rw [mul_comm]; exact h.2)
  have hl : 0 ≤ lowMean s := by unfold lowMean; positivity
  have lo : response s (lowMean s) = lowerCurve s := by
    unfold response lowMean lowerCurve
    field_simp
    ring
  have hi : response s (highMean s) = upperCurve s := by
    unfold response highMean upperCurve
    field_simp
    ring
  exact ⟨_, field_response hs, neg_le_neg ((response_mono hs.le (hl.trans low) high).trans_eq hi),
    neg_le_neg (lo.symm.trans_le (response_mono hs.le hl low))⟩

end Results.YMSquareBound.Range
