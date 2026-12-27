module

public import Gromov.CurvedNonlinear.Tools.DegreeFrame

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

def allLines {ι : Type} [Fintype ι] (E : ι → equation n q) :=
  ∀ (L : Type) [Field L] (j : K →+* L) (η : Fin n → L), η ≠ 0 → coversLine p j η E

theorem common_degree :
    ∃ b : ℕ, ∀ D ≥ b, ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q),
      gradedRows (fun _ => D) (principal E) ∧ completeDegree p D E ∧ allLines p E := by
  classical
  obtain ⟨α,hα,A,w,hw,hg⟩ := graded_generators p
  refine ⟨Finset.univ.sup w,fun D hD => ?_⟩
  obtain ⟨β,hβ,B,hb,hc⟩ := complete_exists p D
  let f (z : α × Fin n) : Symb n q := X z.2 ^ (D - w z.1)
  let u (z : α × Fin n) := f z • principal A z.1
  have hh (z) : Lead (u z) :=
    (Graded.leading n q).smul_mem (f z) (show principal A z.1 ∈ Graded.leading n q from
      ⟨_,(A z.1).property⟩)
  choose v hv using hh
  let E : β ⊕ (α × Fin n) → equation n q := Sum.elim B (fun z => ⟨(u z,v z),hv z⟩)
  refine ⟨_,inferInstance,E,?_,?_,?_⟩
  · intro a s
    cases a with
    | inl a => exact hb a s
    | inr z =>
      have hl := (Finset.le_sup (f := w) (Finset.mem_univ z.1)).trans hD
      have ha := (isHomogeneous_X_pow (R := Pol n q) z.2 (D - w z.1)).mul (hw z.1 s)
      rw [Nat.sub_add_cancel hl] at ha
      exact ha
  · intro u hu
    refine Submodule.span_mono ?_ (hc u hu)
    rintro _ ⟨a,rfl⟩
    exact ⟨Sum.inl a,rfl⟩
  intro L hL j η hη
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hη
  change η i ≠ 0 at hi
  unfold coversLine
  rw [← show LinearMap.range (synth (Frame.rows p A)) = mapped p from hg]
  unfold synth
  rw [Fintype.range_linearCombination,Fintype.range_linearCombination]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  have he : lineEval j η (transfer p (f (a,i))) ≠ 0 := by
    rw [← RingHom.comp_apply,show f (a,i) = X i ^ (D - w a) from rfl,map_pow,
      RingHom.comp_apply,transfer,map_X,lineEval,eval₂Hom_X']
    exact pow_ne_zero _ (mul_ne_zero Polynomial.X_ne_zero (Polynomial.C_ne_zero.mpr hi))
  refine ⟨transfer p (f (a,i)),he,Submodule.subset_span ⟨Sum.inr (a,i),?_⟩⟩
  funext s
  change transfer p (f (a,i) * principal A a s) =
    transfer p (f (a,i)) * transfer p (principal A a s)
  rw [map_mul]

theorem geometric_bound (hn : 0 < n) (hq : slots n < q) :
    ∃ (S : Finset (Probe n q)) (b : ℕ), ∀ (K : Type) [Field K] [CharZero K]
      (p : Pol n q →+* K), ¬Ambient.Tests (RingHom.ker p) →
      ∃ d ≥ b, ∀ D > d, ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q),
        gradedRows (fun _ => D) (principal E) ∧ completeDegree p D E ∧ allLines p E ∧
        ∀ i : Fin n, ∀ T : Finset (Pow n),
          shiftLoss p E T ≤ horizontalCost p D T i S ∧
          rowRank p (shifts (principal E) T) + horizontalCost p D T i S = (box n D T).ncard := by
  obtain ⟨S,b,hh⟩ := uniform_degree hn hq
  refine ⟨S,b,fun K _ _ p ht => ?_⟩
  obtain ⟨d,h⟩ := common_degree p
  refine ⟨max b d,le_max_left _ _,fun D hD => ?_⟩
  obtain ⟨ι,hι,E,hw,hc,he⟩ := h D ((le_max_right _ _).trans hD.le)
  refine ⟨ι,hι,E,hw,hc,he,fun i T => ?_⟩
  have hf := hh i _ (RingHom.ker_isPrime p) ht D (lt_of_le_of_lt (le_max_left _ _) hD)
  refine ⟨shift_bound p D T E hw hc hf,?_⟩
  rw [← column_rank,exact_columns p D T E hw hc]
  exact cost_formula p D T i S hf

end Gromov.CurvedNonlinear.Characteristic.Flow
end
