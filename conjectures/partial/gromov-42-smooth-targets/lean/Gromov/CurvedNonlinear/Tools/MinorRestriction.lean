module

public import Gromov.CurvedNonlinear.Tools.InheritedAxis

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {ξ : Fin n → K} {F : Symb n q}

open Matrix Module LinearMap

variable {σ τ : Type} [Fintype σ] [Fintype τ] {N : ℕ}

variable {R : Type} [CommRing R] (A : Matrix τ σ R) (φ : R →+* PowerSeries K)

variable [DecidableEq σ]

lemma expand_det (B : Matrix σ τ R) :
    (B * A).det = ∑ r : σ → τ, (∏ i, B i (r i)) * (A.submatrix r _root_.id).det := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  simp_rw [Matrix.transpose_apply,Matrix.mul_apply,
    Fintype.prod_sum (κ := fun _ : σ => τ),Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Matrix.det_transpose,Matrix.det_apply',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp only [Matrix.transpose_apply,Matrix.submatrix_apply,id_eq,Finset.prod_mul_distrib]
  ring

lemma selected (r : σ → τ) :
    ∃ B : Matrix σ τ R, B * A = (A.submatrix r _root_.id).det • (1 : Matrix _ _ _) := by
  classical
  let I := (1 : Matrix τ τ R).submatrix r _root_.id
  have he : I * A = A.submatrix r _root_.id := by
    ext i j : 1
    simp [I,Matrix.mul_apply,Matrix.one_apply]
  exact ⟨(A.submatrix r _root_.id).adjugate * I,by
    rw [Matrix.mul_assoc,he,Matrix.adjugate_mul]⟩

omit [CharZero K] in
lemma finite_pivot {B : Matrix σ τ (PowerSeries K)}
    (h : B * A.map φ = (PowerSeries.X ^ N : PowerSeries K) • (1 : Matrix _ _ _)) :
    ∃ r : σ → τ, φ (A.submatrix r _root_.id).det ∣ PowerSeries.X ^ (N * Fintype.card σ) := by
  let k := N * Fintype.card σ
  have he := expand_det (A.map φ) B
  rw [h,Matrix.det_smul,Matrix.det_one,mul_one,← pow_mul] at he
  by_contra! hh
  have hd : (PowerSeries.X : PowerSeries K) ^ (k+1) ∣ PowerSeries.X ^ (N * Fintype.card σ) := by
    rw [he]
    apply Finset.dvd_sum
    intro r _
    apply dvd_mul_of_dvd_right
    have hu : (A.map φ).submatrix r _root_.id = φ.mapMatrix (A.submatrix r _root_.id) := rfl
    rw [hu,← RingHom.map_det,PowerSeries.X_pow_dvd_iff]
    intro m hm
    by_contra hn
    exact hh r ((power_divisor _ _ hn).trans (pow_dvd_pow _ (show m ≤ k by omega)))
  have hz := PowerSeries.X_pow_dvd_iff.mp hd k (by omega)
  exact one_ne_zero ((PowerSeries.coeff_X_pow_self (R := K) k).symm.trans hz)

omit [CharZero K] in
theorem universal_bound {B : Matrix σ τ (PowerSeries K)}
    (h : B * A.map φ = (PowerSeries.X ^ N : PowerSeries K) • (1 : Matrix _ _ _)) (d : ℕ) :
    Module.finrank K (approximate (A.map φ) d) ≤
      Module.finrank K (fromRing A φ d) + Fintype.card τ * (N * Fintype.card σ) := by
  obtain ⟨r,hr⟩ := finite_pivot A φ h
  obtain ⟨C,hC⟩ := selected A r
  exact restriction_bound A φ hC hr d


variable {L : Type} [Field L] [CharZero L]

theorem local_bound {T : Finset (Probe n q)} (hT : detects T)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (j : K →+* L) (η : Fin n → L) (hz : η ≠ 0)
    {ι : Type} [Fintype ι] (E : ι → equation n q) {w : ι → ℕ}
    (hw : Relations.gradedRows w (Frame.principal E)) (hc : Frame.coversLine p j η E)
    (i : Fin n) (d : ℕ) :
    axisLoss j η i p E d ≤ Fintype.card ι * (T.sup Probe.order * slots n) := by
  obtain ⟨B,hB⟩ := frame_inverse j η i p E hT ht hz hw hc
  have hh := universal_bound (Matrix.of (Frame.principal E)) (expandAxis (j.comp p) η i)
    (B := B) (N := T.sup Probe.order) hB d
  rw [symSlot_card] at hh
  exact Nat.sub_le_iff_le_add'.mpr hh

theorem uniform_restriction (hn : 0 < n) (hq : slots n < q) :
    ∃ C : ℕ, ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L]
      (p : Pol n q →+* K) (j : K →+* L) (η : Fin n → L),
      ¬Ambient.Tests (RingHom.ker p) → η ≠ 0 →
      ∀ (ι : Type) [Fintype ι] (E : ι → equation n q) (w : ι → ℕ),
      Relations.gradedRows w (Frame.principal E) → Frame.coversLine p j η E →
      ∀ (i : Fin n) (d : ℕ), axisLoss j η i p E d ≤ Fintype.card ι * C := by
  obtain ⟨T,hT⟩ := detect_axis hn hq
  exact ⟨T.sup Probe.order * slots n,fun _ _ _ _ _ _ _ j η ht hz _ _ E _ hw hc =>
    local_bound (T := T) hT ht j η hz E hw hc⟩

end Gromov.CurvedNonlinear.Characteristic.Flow
end
