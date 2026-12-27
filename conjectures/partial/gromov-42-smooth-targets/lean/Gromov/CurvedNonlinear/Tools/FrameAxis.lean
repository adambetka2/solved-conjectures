module

public import Gromov.CurvedNonlinear.Tools.AxisView

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {ξ : Fin n → K} {F : Symb n q}

variable {L : Type} [Field L] [CharZero L] (j : K →+* L)
    (η : Fin n → L) (i : Fin n)

open Gromov.CurvedNonlinear.Characteristic.Frame Relations Matrix

variable {ι : Type} [Fintype ι] (p : Pol n q →+* K) (E : ι → equation n q)

def frameMatrix : Matrix ι (SymSlot n) (PowerSeries L) :=
  Matrix.of fun a s => expandAxis (j.comp p) η i (principal E a s)

omit [Fintype ι] in
lemma matrix_view (a : ι) (s : SymSlot n) :
    frameMatrix j η i p E a s = view j η i (Frame.rows p E a s) := by
  change expandAxis (j.comp p) η i _ = view j η i (transfer p _)
  rw [← view_transfer]
  rfl

lemma matrix_scale {w : ι → ℕ} (hw : gradedRows w (principal E)) (z : L) [DecidableEq ι] :
    frameMatrix j (z • η) i p E =
      Matrix.diagonal (fun a => (PowerSeries.C z) ^ w a) * frameMatrix j η i p E := by
  ext a s : 1
  rw [Matrix.diagonal_mul,matrix_view,matrix_view]
  exact view_scale j η i ((hw a s).map (expand p)) z

omit [CharZero L] in
lemma denominator (hc : coversLine p j η E) :
    ∃ b : symbols n K, lineEval j η b ≠ 0 ∧
      ∀ v ∈ mapped p, b • v ∈ LinearMap.range (synth (Frame.rows p E)) := by
  have : IsNoetherianRing (coeffRing n K) := MvPowerSeries.isNoetherianRing K
  have : IsNoetherianRing (symbols n K) := MvPolynomial.isNoetherianRing
  exact clear_finite (RingHom.ker_isPrime _) (IsNoetherian.noetherian _) hc

omit [CharZero K] in
lemma scaled_point {b : symbols n K} (hb : lineEval j η b ≠ 0) :
    ∃ z : L, z ≠ 0 ∧ point j (z • η) b ≠ 0 := by
  have : Infinite L := Infinite.of_injective (algebraMap ℚ L) (algebraMap ℚ L).injective
  by_contra! h
  apply hb
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : L))).mono ?_
  rintro z ⟨_,hz⟩
  change Polynomial.eval z (lineEval j η b) = 0
  rw [at_line]
  exact h z hz

lemma scalar_matrix {b : symbols n K}
    (hb : ∀ v ∈ mapped p, b • v ∈ LinearMap.range (synth (Frame.rows p E)))
    (hf : F ∈ ann n q) :
    ∃ B : Matrix (SymSlot n) ι (PowerSeries L),
      B * frameMatrix j η i p E = (view j η i b * expandAxis (j.comp p) η i F) •
        (1 : Matrix (SymSlot n) (SymSlot n) (PowerSeries L)) := by
  classical
  have hh (s : SymSlot n) :
      ∃ z, synth (Frame.rows p E) z = b • (transfer p F • Characteristic.axis K s) :=
    hb _ (Submodule.subset_span ⟨_,hf (basic q s),(transfer_basic s F).symm⟩)
  choose z hz using hh
  refine ⟨Matrix.of fun s a => view j η i (z s a),?_⟩
  ext s t : 1
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  have he := congrFun (hz s) t
  rw [synth_apply,Finset.sum_apply] at he
  have hh := congrArg (view j η i) he
  rw [← view_transfer]
  simpa only [Matrix.of_apply,matrix_view,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,
    Characteristic.axis,Pi.single_apply,apply_ite,map_one,map_zero,eq_comm (a := t),
    RingHom.comp_apply,mul_assoc] using hh

theorem frame_inverse {T : Finset (Probe n q)} (hT : detects T)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : η ≠ 0)
    {w : ι → ℕ} (hw : gradedRows w (principal E)) (hc : coversLine p j η E) :
    ∃ B : Matrix (SymSlot n) ι (PowerSeries L), B * frameMatrix j η i p E =
      (PowerSeries.X ^ (T.sup Probe.order) : PowerSeries L) • (1 : Matrix _ _ _) := by
  classical
  obtain ⟨b,hb,hb'⟩ := denominator j η p E hc
  obtain ⟨z,hz',hu⟩ := scaled_point j η hb
  obtain ⟨a,ha,hv⟩ := hT L (j.comp p) (z • η)
    (by rwa [RingHom.ker_comp_of_injective p j.injective]) (smul_ne_zero hz' hz) i
  obtain ⟨B,hB⟩ := scalar_matrix j (z • η) i p E hb' (Graded.minor_mem _ _ a.normal)
  let f := minor U H Sym2.mk a.c a.d
  have hk : PowerSeries.coeff a.order (expandAxis (j.comp p) (z • η) i f) ≠ 0 := by
    rw [axis_coeff]
    exact div_ne_zero hv (by exact_mod_cast Nat.factorial_ne_zero _)
  have hu' : IsUnit (view j (z • η) i b) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (by rwa [view_const]))
  have hd : view j (z • η) i b * expandAxis (j.comp p) (z • η) i f ∣
      PowerSeries.X ^ (T.sup Probe.order) :=
    (mul_dvd_mul (show view j (z • η) i b ∣ 1 from hu'.dvd) ((power_divisor _ _ hk).trans (pow_dvd_pow _ (Finset.le_sup ha)))).trans
      (by rw [one_mul])
  obtain ⟨c,hc'⟩ := hd
  refine ⟨c • (B * Matrix.diagonal (fun a => (PowerSeries.C z)^w a)),?_⟩
  rw [Matrix.smul_mul,Matrix.mul_assoc,← matrix_scale j η i p E hw,hB,smul_smul,mul_comm c,hc']


def axisNullity (d : ℕ) :=
  Module.finrank L (LinearMap.ker (sectionMap (frameMatrix j η i p E) d))

theorem frame_bound {T : Finset (Probe n q)} (hT : detects T)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : η ≠ 0)
    {w : ι → ℕ} (hw : gradedRows w (principal E)) (hc : coversLine p j η E) (d : ℕ) :
    axisNullity j η i p E d ≤ slots n * (T.sup Probe.order) := by
  obtain ⟨B,hB⟩ := frame_inverse j η i p E hT ht hz hw hc
  rw [← symSlot_card]
  exact section_bound hB d

theorem uniform_frame (hn : 0 < n) (hq : slots n < q) :
    ∃ C : ℕ, ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L]
      (p : Pol n q →+* K) (j : K →+* L) (η : Fin n → L),
      ¬Ambient.Tests (RingHom.ker p) → η ≠ 0 →
      ∀ (ι : Type) [Fintype ι] (E : ι → equation n q) (w : ι → ℕ),
      gradedRows w (principal E) → coversLine p j η E →
      ∀ (i : Fin n) (d : ℕ), axisNullity j η i p E d ≤ C := by
  obtain ⟨T,hT⟩ := detect_axis hn hq
  exact ⟨slots n * (T.sup Probe.order),fun _ _ _ _ _ _ p j η ht hz _ _ E _ hw hc i =>
    frame_bound j η i p E (T := T) hT ht hz hw hc⟩

end Gromov.CurvedNonlinear.Characteristic.Flow
end
