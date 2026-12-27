module

public import SquareGap.Range.SurfaceWeights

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

def dot (u v : SU2) : ℝ := qdot u.1 v.1

lemma dot_trace (u v : SU2) : dot u v = SU2.normTrace (u * v⁻¹) :=
  qdot_su2_eq_normTrace_mul_inv u v

lemma dot_symm (u v : SU2) : dot u v = dot v u := qdot_comm _ _

lemma dot_diag (u : SU2) : dot u u = 1 := qnormSq_su2 _

lemma dot_bound (u v : SU2) : |dot u v| ≤ 1 := by
  have c := qdot_sq_le u.1 v.1
  rw [qnormSq_su2, qnormSq_su2] at c
  unfold dot
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma dot_cont : Continuous fun p : SU2 × SU2 => dot p.1 p.2 := by
  simp_rw [dot_trace]
  exact SU2.continuous_normTrace.comp (continuous_fst.mul continuous_snd.inv)

lemma dot_chord (u v : SU2) : su2ChordDist u v ^ 2 = 2 - 2 * dot u v := by
  rw [chord_eq, ← dot_trace, Real.sq_sqrt]
  linarith [(abs_le.mp (dot_bound u v)).2]

lemma dot_lip (u v w : SU2) : |dot u w - dot v w| ≤ su2ChordDist u v := by
  have h := qdot_sq_le (u.1 - v.1) w.1
  rw [qnormSq_su2, mul_one] at h
  have eq : dot u w - dot v w = qdot (u.1 - v.1) w.1 := by unfold dot qdot; simp; ring
  rw [eq]
  exact Real.abs_le_sqrt h

lemma dot_left (a u v : SU2) : dot (a * u) (a * v) = dot u v := by
  have h := dot_chord (a * u) (a * v)
  rw [chord_mul_left, dot_chord] at h
  linarith

lemma dot_right (a u v : SU2) : dot (u * a) (v * a) = dot u v := by
  have h := dot_chord (u * a) (v * a)
  rw [chord_mul_right, dot_chord] at h
  linarith

lemma dot_inv (u v : SU2) : dot u⁻¹ v⁻¹ = dot u v := by
  have h := dot_chord u⁻¹ v⁻¹
  rw [chord_inv, dot_chord] at h
  linarith

def mirror (n u : SU2) : SU2 := SU2.negOne * (n * u⁻¹ * n)

lemma cont_mirror (n : SU2) : Continuous (mirror n) :=
  continuous_const.mul ((continuous_const.mul continuous_id'.inv).mul continuous_const)

lemma mirror_haar (n : SU2) (f : SU2 → ℝ) :
    (∫ u, f (mirror n u) ∂su2Haar) = ∫ u, f u ∂su2Haar := by
  have h1 := integral_su2Haar_inv (fun u => f (SU2.negOne * (n * u * n)))
  have h2 := integral_su2Haar_mul_left n (fun u => f (SU2.negOne * (u * n)))
  have h3 := integral_su2Haar_mul_right n (fun u => f (SU2.negOne * u))
  exact h1.trans (h2.trans (h3.trans (integral_su2Haar_mul_left SU2.negOne f)))

lemma mirror_formula (n u : SU2) :
    (mirror n u).1 = u.1 - (2 * dot u n) • n.1 := by
  funext i
  rw [mirror, SU2.negOne_mul_coord]
  change -(SU2.qmul (SU2.qmul n.1 (SU2.qconj u.1)) n.1 i) = _
  have h := qnormSq_su2 n
  unfold qnormSq qdot at h
  fin_cases i <;> simp [SU2.qmul, SU2.qconj, dot, qdot]
  · linear_combination u.1 0 * h
  · linear_combination u.1 1 * h
  · linear_combination u.1 2 * h
  · linear_combination u.1 3 * h

lemma mirror_dot (n u v : SU2) : dot (mirror n u) v = dot u v - 2 * dot u n * dot n v := by
  unfold dot
  rw [mirror_formula]
  simp [dot, qdot]
  ring

lemma mirror_dist (n u : SU2) : su2ChordDist u (mirror n u) = |2 * dot u n| := by
  change √(qnormSq (u.1 - (mirror n u).1)) = _
  rw [mirror_formula, sub_sub_cancel, length_smul, qnormSq_su2, Real.sqrt_one, mul_one]

lemma bisector {x y : SU2} (h : x ≠ y) : ∃ n : SU2,
    dot x n - dot y n = su2ChordDist x y ∧
    ∀ u, dot (mirror n u) x = dot u y ∧ dot (mirror n u) y = dot u x ∧
      dot u x - dot u y = su2ChordDist x y * dot u n := by
  obtain ⟨n, dn⟩ := exists_dir (x.1 - y.1)
  let d := su2ChordDist x y
  have dp : 0 < d := lt_of_le_of_ne (chord_nonneg x y) fun e => h (chord_eq_zero e.symm)
  have f (u : SU2) : dot u x - dot u y = d * dot u n := by
    calc
      _ = qdot u.1 (x.1 - y.1) := by simp [dot, qdot]; ring
      _ = _ := by
        rw [dn]
        change qdot u.1 (fun j => d * n.1 j) = d * dot u n
        unfold dot qdot
        ring
  have a : 2 * dot n x = d := by
    have r := f x
    rw [dot_diag] at r
    rw [dot_symm n]
    apply mul_left_cancel₀ dp.ne'
    have : d ^ 2 = _ := dot_chord x y
    linarith only [r, this]
  have z : 2 * dot n y = -d := by
    have t := f n
    rw [dot_diag] at t
    linarith
  refine ⟨n, by rw [dot_symm x, dot_symm y]; change _ = d; linarith, fun u => ⟨?_, ?_, f u⟩⟩
  · rw [mirror_dot]
    linarith only [f u, congrArg (fun w : ℝ => w * dot u n) a]
  · rw [mirror_dot]
    linarith only [f u, congrArg (fun w : ℝ => w * dot u n) z]

end Results.YMSquareBound.Range.Sheet
