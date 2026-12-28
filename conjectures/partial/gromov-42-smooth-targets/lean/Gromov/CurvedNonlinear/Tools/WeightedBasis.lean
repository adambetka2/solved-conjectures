module

public import Gromov.CurvedNonlinear.Tools.ColumnChart
public import Gromov.CurvedNonlinear.Tools.PowerThreshold

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Matrix
open scoped Classical

variable {ι κ K : Type} [Field K] {d N : ℕ} {e : ι → ℕ} {v : ι → Column d K}
    {B : Fin d → ι} {t : K}

def weightedColumn (v : ι → Column d K) (e : ι → ℕ) (t : K) (a : ι) :=
  t ^ e a • v a

lemma weighted_unit (ht : t ≠ 0) :
    IsUnit (columns (weightedColumn v e t) B).det ↔ IsUnit (columns v B).det :=
  units_scale v B _ (fun _ => pow_ne_zero _ ht)

lemma weighted_high (ht : t ≠ 0) (hb : IsUnit (columns v B).det)
    (he : ∀ i, e i < N) (x : Column d K) (j : Fin d) :
    coords (weightedColumn v e t) B (t^N • x) j =
      t^(N-e (B j)) * coords v B x j := by
  apply mul_left_cancel₀ (pow_ne_zero (e (B j)) ht)
  unfold weightedColumn
  rw [coords_scale hb (fun a => t ^ e a) (fun _ => pow_ne_zero _ ht),← mul_assoc,← pow_add,
    Nat.add_sub_of_le (he _).le,map_smul,Pi.smul_apply,smul_eq_mul]

lemma move_coords (V : ValuationSubring K) {A : Fin d → ι}
    (hb : IsUnit (columns v B).det)
    (ha : ∀ i j, coords v A (v i) j ∈ V)
    {x : Column d K} (hx : ∀ j, coords v B x j ∈ V) (j : Fin d) : coords v A x j ∈ V := by
  rw [coords_linear hb,Finset.sum_apply]
  exact V.toSubring.sum_mem fun i _ => V.toSubring.mul_mem (hx i) (ha _ _)

variable [Fintype ι] [Fintype κ] [IsAlgClosed K]

theorem weighted_basis (V : ValuationSubring K)
    (hv : ∃ B, IsUnit (columns v B).det) (he : ∀ i, e i < N) (u : κ → Column d K) :
    ∃ (t : K) (B : Fin d → ι), t ≠ 0 ∧ V.valuation t ≤ 1 ∧
      IsUnit (columns (weightedColumn v e t) B).det ∧
      (∀ a j, coords (weightedColumn v e t) B (weightedColumn v e t a) j ∈ V) ∧
      (∀ a j, coords (weightedColumn v e t) B (t^N • u a) j ∈ V) ∧
      (V.valuation t < 1 → ∃ a j,
        V.valuation (coords (weightedColumn v e t) B (t^N • u a) j) = 1) := by
  let β := {B : Fin d → ι // IsUnit (columns v B).det}
  have : Nonempty β := ⟨⟨hv.choose,hv.choose_spec⟩⟩
  let g (B : β) (a : κ × Fin d) := N - e (B.val a.2)
  let c (B : β) (a : κ × Fin d) := coords v B.val (u a.1) a.2
  obtain ⟨t,A,ht,ht',hA,hh⟩ :=
    largest_threshold V g (fun B a => Nat.sub_pos_of_lt (he _)) c
  have ha := (weighted_unit (e := e) ht).mpr A.property
  obtain ⟨B,hb,hl⟩ := integral_coords V ⟨A.val,ha⟩
  have hu (a j) : coords (weightedColumn v e t) B (t^N • u a) j ∈ V := by
    refine move_coords V ha hl (fun i => ?_) j
    rw [weighted_high ht A.property he,← V.valuation_le_one_iff]
    exact hA (a,i)
  refine ⟨t,B,ht,ht',hb,hl,hu,fun hs => ?_⟩
  have hb' := (weighted_unit ht).mp hb
  have hB (a : κ × Fin d) : allowed V (g ⟨B,hb'⟩ a) (c ⟨B,hb'⟩ a) t := by
    have hz := hu a.1 a.2
    rw [weighted_high ht hb' he,← V.valuation_le_one_iff] at hz
    exact hz
  obtain ⟨a,ha⟩ := hh _ hB hs
  exact ⟨a.1,a.2,by rw [weighted_high ht hb' he]; exact ha⟩

end Gromov.CurvedNonlinear.Characteristic.Simple
end
