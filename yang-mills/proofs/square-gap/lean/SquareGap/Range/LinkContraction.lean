module

public import SquareGap.Range.SphereReflection

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Sheet

abbrev single := Results.YMSurfaceGap.scale

def density (b : ℝ) (x u : SU2) := Real.exp (b * dot u x) / single b

def kernel (b : ℝ) (x u : SU2) := density b x u - 1

def average (b : ℝ) (f : SU2 → ℝ) (x : SU2) := ∫ u, f u * density b x u ∂su2Haar

def Lip (f : SU2 → ℝ) (c : ℝ) := ∀ u v, |f u - f v| ≤ c * su2ChordDist u v

lemma single_pos (b : ℝ) : 0 < single b := Results.YMSurfaceGap.scale_pos b

lemma density_symm (b : ℝ) (x u : SU2) : density b x u = density b u x := by
  unfold density
  rw [dot_symm]

lemma kernel_symm (b : ℝ) (x u : SU2) : kernel b x u = kernel b u x := by
  rw [kernel, density_symm, kernel]

lemma density_cont (b : ℝ) : Continuous fun p : SU2 × SU2 => density b p.1 p.2 :=
  (continuous_const.mul (dot_cont.comp continuous_swap)).rexp.div_const _

lemma kernel_cont (b : ℝ) : Continuous fun p : SU2 × SU2 => kernel b p.1 p.2 :=
  (density_cont b).sub continuous_const

lemma density_fixed (b : ℝ) (x : SU2) : Continuous (density b x) :=
  (density_cont b).comp (continuous_const.prodMk continuous_id')

lemma kernel_fixed (b : ℝ) (x : SU2) : Continuous (kernel b x) :=
  (density_fixed b x).sub continuous_const

lemma raw_integral (b : ℝ) (x : SU2) :
    (∫ u, Real.exp (b * dot u x) ∂su2Haar) = single b := by
  simp_rw [dot_trace]
  exact integral_su2Haar_mul_right x⁻¹ (fun z => Real.exp (b * SU2.normTrace z))

lemma density_integral (b : ℝ) (x : SU2) : (∫ u, density b x u ∂su2Haar) = 1 := by
  unfold density
  rw [integral_div, raw_integral, div_self (single_pos _).ne']

lemma kernel_integral (b : ℝ) (x : SU2) : (∫ u, kernel b x u ∂su2Haar) = 0 := by
  unfold kernel
  rw [integral_sub (integrable_haar (density_fixed _ _)) (integrable_const _), density_integral]
  simp

lemma average_dot {b : ℝ} (hb : 0 < b) (x n : SU2) :
    average b (fun u => dot u n) x = su2Mean b * dot x n := by
  have v (u : Fin 4 → ℝ) : qdot u (fun i => b * x.1 i) = b * qdot u x.1 := by
    unfold qdot; ring
  have z : su2Z (fun i => b * x.1 i) = single b := by
    unfold su2Z
    simp_rw [v]
    exact raw_integral b x
  have d : qnormSq (fun i => b * x.1 i) = b ^ 2 := by
    have e := qnormSq_su2 x
    unfold qnormSq qdot at e ⊢
    linear_combination b ^ 2 * e
  have h := su2_vmf_mean_qdot_eq (fun i => b * x.1 i) n.1
  dsimp only at h
  rw [d, Real.sqrt_sq hb.le, ite_eq_right hb.ne', qdot_comm (fun i => _), v, qdot_comm n.1] at h
  unfold su2Expect at h
  simp_rw [z, v] at h
  unfold average density dot
  simp_rw [← mul_div_assoc]
  rw [integral_div, h]
  field_simp

lemma second_moment (b : ℝ) (x : SU2) :
    (∫ u, kernel b x u ^ 2 ∂su2Haar) = single (2 * b) / single b ^ 2 - 1 := by
  have p := density_fixed b x
  have e (u) : kernel b x u ^ 2 = density b x u ^ 2 - 2 * density b x u + 1 := by
    unfold kernel; ring
  have k : (∫ u, density b x u ^ 2 ∂su2Haar) = single (2 * b) / single b ^ 2 := by
    have a (u) : density b x u ^ 2 = Real.exp (2 * b * dot u x) / single b ^ 2 := by
      rw [density, div_pow, pow_two (Real.exp _), ← Real.exp_add, mul_assoc 2, two_mul]
    simp_rw [a]
    rw [integral_div, raw_integral]
  simp_rw [e]
  rw [integral_add, integral_sub, k, integral_const_mul,
    density_integral, integral_const]
  · simp
    ring
  · exact integrable_haar (p.pow 2)
  · exact integrable_haar (continuous_const.mul p)
  · exact integrable_haar ((p.pow 2).sub (continuous_const.mul p))
  · exact integrable_const _

open YMMassGap.NonabelianRigidity

lemma mean_pos {b : ℝ} (hb : 0 < b) : 0 < su2Mean b := by
  rw [su2Mean_eq_su2MeanCos]
  exact su2MeanCos_pos hb

lemma distance_symm (x y : SU2) : su2ChordDist x y = su2ChordDist y x := by
  have e : su2ChordDist x y ^ 2 = su2ChordDist y x ^ 2 := by rw [dot_chord, dot_symm, dot_chord]
  nlinarith [chord_nonneg x y, chord_nonneg y x]

lemma reflected (b : ℝ) (x y n : SU2)
    (flip : ∀ u, dot (mirror n u) x = dot u y ∧ dot (mirror n u) y = dot u x ∧
      dot u x - dot u y = su2ChordDist x y * dot u n)
    {f : SU2 → ℝ} (hf : Continuous f) :
    (∫ u, (f u - f (mirror n u)) * (density b x u - density b y u) ∂su2Haar) =
      2 * (average b f x - average b f y) := by
  let g (u : SU2) := f u * (density b x u - density b y u)
  have hc : Continuous g := hf.mul ((density_fixed b x).sub (density_fixed b y))
  have e (u) : (f u - f (mirror n u)) * (density b x u - density b y u) =
      g u + g (mirror n u) := by
    unfold g density
    rw [(flip u).1, (flip u).2.1]
    ring
  have rg : (∫ u, g u ∂su2Haar) = average b f x - average b f y := by
    unfold g average
    simp_rw [mul_sub]
    rw [integral_sub]
    · exact integrable_haar (hf.mul (density_fixed _ _))
    · exact integrable_haar (hf.mul (density_fixed _ _))
  simp_rw [e]
  rw [integral_add, mirror_haar, rg, two_mul]
  · exact integrable_haar hc
  · exact integrable_haar (hc.comp (cont_mirror _))

lemma density_mono {b : ℝ} (hb : 0 ≤ b) {x y u : SU2} (h : dot u x ≤ dot u y) :
    density b x u ≤ density b y u :=
  div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hb)) (single_pos _).le

lemma reflect_cost {b c : ℝ} (hb : 0 ≤ b) {x y n u : SU2}
    (h : dot u x - dot u y = su2ChordDist x y * dot u n)
    {f : SU2 → ℝ} (hf : Lip f c) :
    (f u - f (mirror n u)) * (density b x u - density b y u) ≤
      c * ((dot u n - dot (mirror n u) n) * (density b x u - density b y u)) := by
  have a := hf u (mirror n u)
  rw [mirror_dist] at a
  rw [mirror_dot, dot_diag, mul_one, sub_sub_cancel, ← mul_assoc]
  rcases le_total 0 (dot u n) with t|t
  · rw [abs_of_nonneg (by positivity : 0 ≤ 2 * dot u n)] at a
    refine mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) a) (sub_nonneg.mpr (density_mono hb ?_))
    exact sub_nonneg.mp (h.symm ▸ mul_nonneg (chord_nonneg _ _) t)
  · rw [abs_of_nonpos (by linarith : 2 * dot u n ≤ 0), mul_neg] at a
    refine mul_le_mul_of_nonpos_right (by linarith [(abs_le.mp a).1])
      (sub_nonpos.mpr (density_mono hb ?_))
    exact sub_nonpos.mp (h.symm ▸ mul_nonpos_of_nonneg_of_nonpos (chord_nonneg _ _) t)

lemma average_bound {b c : ℝ} (hb : 0 < b) {f : SU2 → ℝ} (hf : Lip f c) (x y : SU2) :
    average b f x - average b f y ≤ c * su2Mean b * su2ChordDist x y := by
  by_cases h : x = y
  · rw [h, sub_self, chord_self, mul_zero]
  obtain ⟨n, d, flip⟩ := bisector h
  have cf := lip_continuous hf
  have cn : Continuous (fun u => dot u n) :=
    dot_cont.comp (continuous_id'.prodMk continuous_const)
  have cd := (density_fixed b x).sub (density_fixed b y)
  have t := integral_mono (μ := su2Haar)
    (f := fun u => (f u - f (mirror n u)) * (density b x u - density b y u))
    (g := fun u => c * ((dot u n - dot (mirror n u) n) * (density b x u - density b y u)))
    (integrable_haar ((cf.sub (cf.comp (cont_mirror n))).mul cd))
    (integrable_haar (continuous_const.mul ((cn.sub (cn.comp (cont_mirror n))).mul cd)))
    fun u => reflect_cost hb.le (flip u).2.2 hf
  rw [reflected b x y n flip cf, integral_const_mul, reflected b x y n flip cn,
    average_dot hb, average_dot hb, ← mul_sub, d] at t
  linarith

theorem average_lip {b c : ℝ} (hb : 0 < b) {f : SU2 → ℝ} (hf : Lip f c) :
    Lip (average b f) (c * su2Mean b) := by
  intro x y
  refine abs_le.mpr ⟨?_, average_bound hb hf x y⟩
  have a := average_bound hb hf y x
  rw [distance_symm] at a
  linarith

lemma exp_cost {u v w : ℝ} (hu : u ≤ w) :
    Real.exp u - Real.exp v ≤ Real.exp w * |u - v| := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v - u)) (Real.exp_pos u).le
  rw [← Real.exp_add, add_sub_cancel] at h
  calc
    _ ≤ Real.exp u * (u - v) := by linarith
    _ ≤ Real.exp u * |u - v| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (abs_nonneg _)

lemma kernel_lip {b : ℝ} (hb : 0 ≤ b) (x : SU2) :
    Lip (kernel b x) (Real.exp b * b / single b) := by
  have bound (u v : SU2) : kernel b x u - kernel b x v ≤
      Real.exp b * b / single b * su2ChordDist u v := by
    have e := exp_cost (v := b * dot v x)
      (show b * dot u x ≤ b by nlinarith [(abs_le.mp (dot_bound u x)).2])
    rw [← mul_sub, abs_mul, abs_of_nonneg hb] at e
    unfold kernel density
    rw [sub_sub_sub_cancel_right, ← sub_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (e.trans ?_) (single_pos _).le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (dot_lip u v x) hb) (Real.exp_pos _).le
  intro u v
  have h := bound v u
  rw [distance_symm] at h
  exact abs_le.mpr ⟨by linarith, bound u v⟩

end Results.YMSquareBound.Range.Sheet
