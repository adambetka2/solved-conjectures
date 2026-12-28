module

public import Conway99.PlaneParity

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {s : Finset (Face G)} {L : Face G}

lemma Corners.spin_skew (c : Corners G) (s : Finset (Face G)) : (c.spin s)ᵀ = -c.spin s := by
  rw [spin,transpose_sum,← sum_neg_distrib]
  refine sum_congr rfl fun L _ => ?_
  split <;> simp only [form,transpose_neg,pencil_transpose]

lemma Corners.spin_full (c : Corners G) : c.spin univ = -c.spin ∅ := by
  simp [spin,sum_neg_distrib]

lemma Corners.spin_flip (c : Corners G) (e : L ∉ s) :
    c.spin (insert L s) = c.spin s - (2 : ℤ) • c.form L := by
  unfold spin
  have E (T : Face G) :
      (if T ∈ insert L s then -c.form T else c.form T) =
      (if T ∈ s then -c.form T else c.form T) -
      (if T = L then (2 : ℤ) • c.form L else 0) := by
    by_cases w : T = L
    · subst T
      simp only [mem_insert_self,ite_eq_left,ite_eq_right e]
      module
    simp [w]
  simp only [E,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]

lemma Corners.lift_form (c : Corners G) (L : Face G) :
    liftThree G * c.form L * liftThree G = pencil (c.axis L) := by
  simp only [form,pencil,axis,transpose_mul,lift_transpose,Matrix.mul_assoc]

lemma Corners.compress_flip (c : Corners G) (e : L ∉ s) :
    compress G (c.spin (insert L s)) =
      compress G (c.spin s) - (2 : ℤ) • pencil (c.axis L) := by
  rw [c.spin_flip e,compress,compress,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    c.lift_form,add_sub_assoc]

lemma Corners.axis_center (c : Corners G) (h : G.IsSRGWith 99 14 1 2) (L : Face G) :
    center G * c.axis L = 0 := by
  rw [axis,← Matrix.mul_assoc,lift_center h,Matrix.zero_mul]

lemma Corners.lift_axis (c : Corners G) (h : G.IsSRGWith 99 14 1 2) (L : Face G) :
    liftThree G * c.axis L = (77 : ℤ) • c.axis L := by
  rw [axis,← Matrix.mul_assoc,lift_square h,Matrix.smul_mul]

def Corners.volume (c : Corners G) (s : Finset (Face G)) := (compress G (c.spin s)).det

def Corners.turn (c : Corners G) (s : Finset (Face G)) (L : Face G) :=
  pivot (compress G (c.spin s)) (c.axis L)

lemma Corners.volume_flip (c : Corners G) (h : G.IsSRGWith 99 14 1 2) (e : L ∉ s) :
    c.volume (insert L s) * c.volume s = (c.volume s - 2 * c.turn s L)^2 := by
  rw [volume,c.compress_flip e]
  have d := odd_nonzero (c.odd_det h s)
  exact pencil_flip d (compressed_skew h (c.spin_skew s) d (c.axis_center h L))

theorem Corners.reversal (c : Corners G) (h : G.IsSRGWith 99 14 1 2) :
    ∃ s L, L ∉ s ∧ |c.turn s L - c.volume s| < |c.turn s L| := by
  have n : Odd (Fintype.card (Face G)) := by rw [face_count h]; decide
  apply odd_reversal n (c.odd_det h) (fun s L _ => c.odd_pivot h s L)
  · rw [c.spin_full,← compress_neg G (c.spin_skew ∅),det_transpose]
  exact fun _ _ e => c.volume_flip h e

end Conway99.Transport
