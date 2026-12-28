module

public import Gromov.CurvedNonlinear.Tools.IntegralObserver
public import Gromov.CurvedNonlinear.Tools.Reframe

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Matrix
open scoped Classical

variable {n q d : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {W : Submodule (Pol n q) (Row n q)}
    {E : Fin n → Derivation ℚ K K} {V : ValuationSubring K}
    {R : RowFrame p E W d}

def controlledD (E : Fin n → Derivation ℚ K K) (V : ValuationSubring K) :=
  ∀ i x, V.valuation (E i x) ≤ V.valuation x

lemma controlledD.integral (he : controlledD E V) {x : K} (hx : x ∈ V) (i : Fin n) :
    E i x ∈ V :=
  (V.valuation_le_one_iff _).mp ((he i x).trans ((V.valuation_le_one_iff _).mpr hx))

def scaledMatrix (R : RowFrame p E W d) (t : K) (i : Fin n) := t • R.A i

lemma deriv_power (D : Derivation ℚ K K) (t : K) (m : ℕ) :
    t * D (t^m) = ((m:K)*D t) * t^m := by
  cases m with
  | zero => simp
  | succ k =>
    rw [Derivation.leibniz_pow,Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul,pow_succ]
    ring

lemma scaled_step (R : RowFrame p E W d) (t : K) (u : Term n) (i : Fin n) :
    scaledWord R t (advance i u) =
      t • columnD (E i) (scaledWord R t u) + scaledMatrix R t i *ᵥ scaledWord R t u -
        ((height u:K) * E i t) • scaledWord R t u := by
  unfold scaledWord weightedColumn scaledMatrix
  rw [height_step,R.step,columnD_smul,smul_mulVec,mulVec_smul,smul_add,smul_add,smul_smul,
    deriv_power]
  simp only [smul_smul,pow_succ']
  abel

lemma columnD_axis (D : Derivation ℚ K K) (j : Fin d) : columnD D (Pi.single j 1) = 0 := by
  ext i
  simp [columnD,Pi.single_apply,apply_ite D]

lemma Balance.scalar (H : Balance R V) : H.t ∈ V :=
  (V.valuation_le_one_iff _).mp H.bounded

theorem Balance.entries (H : Balance R V) (he : controlledD E V) (i : Fin n) (j k : Fin d) :
    scaledMatrix R H.t i j k ∈ V := by
  have hh := scaled_step R H.t (H.S k) i
  rw [H.axes,columnD_axis,smul_zero,zero_add] at hh
  have hg := congrFun (eq_add_of_sub_eq hh.symm) j
  rw [mulVec_single_one] at hg
  rw [show scaledMatrix R H.t i j k = _ from hg]
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply V.toSubring.add_mem (H.integral (advance i (H.S k)) (H.low k) j)
  refine V.toSubring.mul_mem
    (V.toSubring.mul_mem (by simp) (he.integral H.scalar _)) ?_
  by_cases hx : j = k <;> simp [hx]

lemma Balance.all_words (H : Balance R V) (he : controlledD E V) (u : Term n) (j : Fin d) :
    scaledWord R H.t u j ∈ V := by
  obtain ⟨s,l⟩ := u
  induction l generalizing j with
  | nil => exact H.integral (s,[]) (Nat.zero_le _) j
  | cons i l ih =>
    change scaledWord R H.t (advance i (s,l)) j ∈ V
    rw [scaled_step,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    refine V.toSubring.sub_mem (V.toSubring.add_mem
      (V.toSubring.mul_mem H.scalar (he.integral (ih j) _)) ?_)
      (V.toSubring.mul_mem (V.toSubring.mul_mem (by simp) (he.integral H.scalar _)) (ih j))
    rw [mulVec,dotProduct]
    exact V.toSubring.sum_mem fun k _ => V.toSubring.mul_mem (H.entries he i j k) (ih k)

theorem Balance.small (H : Balance R V) (he : controlledD E V) (hd : 0 < d)
    {J P : Ideal (Pol n q)} (h : Maximal (admissible P) W)
    (hs : Stable (horizontal q) J) (hl : (scalars W).radical < J) (hj : J ≤ P)
    (hc : hasCenter p V J) : V.valuation H.t < 1 := by
  refine lt_of_le_of_ne H.bounded (fun ht => ?_)
  let j : Fin d := ⟨0,hd⟩
  let φ : Row n q →+ K := (Pi.evalAddMonoidHom (fun _ : Fin d => K) j).comp R.Y
  have heq (u : Term n) : V.valuation (scaledWord R H.t u j) = V.valuation (φ (atTerm q u)) := by
    change V.valuation (H.t ^ height u * R.term u j) = _
    rw [map_mul,map_pow,ht,one_pow,one_mul]
    rfl
  have hu (u) : φ (atTerm q u) ∈ V := by
    rw [← V.valuation_le_one_iff,← heq]
    exact (V.valuation_le_one_iff _).mpr (H.all_words he _ _)
  have hh := integral_observer h hs hl hj hc φ (fun a w => by simp [φ,R.scale])
    (fun w hw => by simp [φ,R.zero w hw]) hu (H.S j)
  rw [← heq,H.axes,Pi.single_eq_same,map_one] at hh
  exact lt_irrefl _ hh

end Gromov.CurvedNonlinear.Characteristic.Simple
end
