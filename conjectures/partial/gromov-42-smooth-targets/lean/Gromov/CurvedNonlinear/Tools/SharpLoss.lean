module

public import Gromov.CurvedNonlinear.Tools.HorizontalGap
public import Gromov.CurvedNonlinear.Tools.ConnectionVariation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

open Gromov.CurvedNonlinear.Characteristic.Frame Relations Module

variable {n q : ℕ} {K : Type} [Field K] (p : Pol n q →+* K)
    (D : ℕ) (T : Finset (Pow n))

variable [CharZero K]

omit [CharZero K] in
lemma generic_multiplier (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) : ¬I n q ≤ RingHom.ker (genericPoint n q) := by
  obtain ⟨c,hc,l,hl⟩ := fresh_multiplier hn hq (RingHom.ker_isPrime p) ht ∅
  intro hi
  have he : c = 0 := (map_eq_zero_iff (genericPoint n q)
    (IsFractionRing.injective _ _)).mp (hi hc)
  apply hl
  rw [he]
  clear hl
  induction l with
  | nil => exact Ideal.zero_mem _
  | cons a l ih => rwa [repeatD,map_zero]

theorem joint_degree :
    ∃ b : ℕ, ∀ D ≥ b, ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q),
      gradedRows (fun _ => D) (principal E) ∧ completeDegree p D E ∧
        completeDegree (genericPoint n q) D E ∧ allLines p E := by
  obtain ⟨b,h⟩ := common_degree p
  refine ⟨b,fun D hD => ?_⟩
  obtain ⟨α,hα,A,hw,hc,he⟩ := h D hD
  obtain ⟨β,hβ,B,hb,hm⟩ := complete_exists (genericPoint n q) D
  let E := Sum.elim A B
  refine ⟨_,inferInstance,E,?_,?_,?_,?_⟩
  · rintro (a|b) s
    · exact hw a s
    · exact hb b s
  · intro u hu
    refine Submodule.span_mono ?_ (hc u hu)
    rintro _ ⟨a,rfl⟩
    exact ⟨Sum.inl a,rfl⟩
  · intro u hu
    refine Submodule.span_mono ?_ (hm u hu)
    rintro _ ⟨b,rfl⟩
    exact ⟨Sum.inr b,rfl⟩
  intro L hL j η hη
  refine le_trans (he L j η hη) ?_
  intro u hu
  obtain ⟨z,hz,hz'⟩ := hu
  refine ⟨z,hz,?_⟩
  unfold synth at hz' ⊢
  rw [Fintype.range_linearCombination] at hz' ⊢
  refine Submodule.span_mono ?_ hz'
  rintro _ ⟨a,rfl⟩
  exact ⟨Sum.inl a,rfl⟩

theorem sharp_loss (hn : 0 < n) (hq : slots n < q) :
    ∃ (S : Finset (Probe n q)) (b : ℕ), ∀ (K : Type) [Field K] [CharZero K]
      (p : Pol n q →+* K), ¬Ambient.Tests (RingHom.ker p) →
      ∃ d ≥ b, ∀ D > d, ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q),
        gradedRows (fun _ => D) (principal E) ∧ completeDegree p D E ∧
        completeDegree (genericPoint n q) D E ∧ allLines p E ∧
        ∀ i : Fin n, ∀ T : Finset (Pow n), shiftLoss p E T = horizontalCost p D T i S ∧
          (¬I n q ≤ RingHom.ker p → shiftLoss p E T = 0) ∧
          (I n q ≤ RingHom.ker p → ∀ k : ℕ, fullThrough T k → k + 1 ≤ shiftLoss p E T) := by
  obtain ⟨S,b,hh⟩ := uniform_degree hn hq
  refine ⟨S,b,fun K _ _ p ht => ?_⟩
  obtain ⟨d,h⟩ := joint_degree p
  refine ⟨max b d,le_max_left _ _,fun D hD => ?_⟩
  obtain ⟨ι,hι,E,hw,hc,hg,he⟩ := h D ((le_max_right _ _).trans hD.le)
  refine ⟨ι,hι,E,hw,hc,hg,he,fun i T => ?_⟩
  have hf := hh i _ (RingHom.ker_isPrime p) ht D (lt_of_le_of_lt (le_max_left _ _) hD)
  have heq : shiftLoss p E T = horizontalCost p D T i S := by
    unfold shiftLoss
    rw [← column_rank,← column_rank,exact_columns _ _ _ _ hw hc,exact_columns _ _ _ _ hw hg,
      full_of_multiplier _ _ _ (generic_multiplier p hn hq ht),cell_count]
    have := cost_formula p D T i S hf
    omega
  rw [heq]
  exact ⟨rfl,no_cost p D T i S,fun hi _ hT => cost_lower p D T i S hn hq ht hi hf hT⟩

end Gromov.CurvedNonlinear.Characteristic.Flow
end
