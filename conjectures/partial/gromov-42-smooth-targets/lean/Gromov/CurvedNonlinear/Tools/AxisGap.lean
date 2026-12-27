module

public import Gromov.CurvedNonlinear.Tools.PrimitiveRelation
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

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

theorem primitive_axis (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : η ≠ 0)
    (ha : ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) η)) (hc : coversLine p j η E) :
    ∃ z : ι → PowerSeries L, z ᵥ* frameMatrix j η i p E = 0 ∧
      ∃ a, PowerSeries.constantCoeff (z a) ≠ 0 := by
  obtain ⟨w,hw,hh⟩ := new_relation p E hn hq ht hz hc ha
  have hn' : w ≠ 0 := by
    intro he
    exact one_ne_zero ((map_one (lineEval j η)).symm.trans (hh 1 (by simp [he])))
  have he : w ᵥ* Matrix.of (Frame.rows p E) = 0 := by
    rw [vecMul_eq_sum]
    exact (synth_apply _ _).symm.trans hw
  obtain ⟨v,hv,hv'⟩ := depend _ (view j η i) he hn'
  have hm : (Matrix.of (Frame.rows p E)).map (view j η i) = frameMatrix j η i p E := by
    ext a b : 1
    exact (matrix_view j η i p E a b).symm
  rw [hm] at hv
  exact primitive hv hv'

theorem restricted_zero (hm : irredundant p j η E) {z : ι → PowerSeries L}
    (hz : z ∈ restricted (Matrix.of (principal E)) (expandAxis (j.comp p) η i)) (a : ι) :
    PowerSeries.constantCoeff (z a) = 0 := by
  induction hz using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w,hw,rfl⟩ := hu
    have hg : w ∈ universal E := by
      rw [LinearMap.mem_ker,Fintype.linearCombination_apply]
      rw [vecMul_eq_sum] at hw
      exact hw
    have he := minimal_coefficients p j η E hm (relation_transfer p E hg) a
    have hh := at_line j η ((transfer p ∘ w) a) 1
    rw [he,Polynomial.eval_zero,one_smul,← view_const j η i] at hh
    rw [Function.comp_apply,← view_transfer]
    exact hh.symm
  | zero => simp
  | add _ _ _ _ hx hy => simp [hx,hy]
  | smul _ _ _ hx => simp [hx]

theorem positive_loss (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : η ≠ 0)
    (ha : ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) η)) (hc : coversLine p j η E)
    (hm : irredundant p j η E) {d : ℕ} (hd : 0 < d) :
    0 < axisLoss j η i p E d := by
  obtain ⟨z,hz',a,ha'⟩ := primitive_axis j η i p E hn hq ht hz ha hc
  have hl : inheritedAxis j η i p E d < lifted (frameMatrix j η i p E) d := by
    refine lt_of_le_not_ge (fromRing_le _ _ _) ?_
    intro h
    obtain ⟨u,hu,he⟩ := h (show segment L ι 0 d z ∈ lifted (frameMatrix j η i p E) d from
      ⟨z,hz',rfl⟩)
    apply ha'
    have hh := congrFun he (a,⟨0,hd⟩)
    change PowerSeries.coeff 0 (u a) = PowerSeries.coeff 0 (z a) at hh
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_zero_eq_constantCoeff_apply] at hh
    rw [← hh]
    exact restricted_zero j η i p E hm hu a
  exact Nat.sub_pos_of_lt (Submodule.finrank_lt_finrank_of_lt (hl.trans_le (lifted_le _ _)))


omit [CharZero L] in
theorem minimal_homogeneous :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q) (w : ι → ℕ),
      gradedRows w (principal E) ∧ coversLine p j η E ∧ irredundant p j η E := by
  obtain ⟨α,hα,e,w,hw,hg⟩ := graded_generators p
  have hh : LinearMap.range (synth (Frame.rows p e)) = mapped p := hg
  obtain ⟨β,hβ,g,hc,hm⟩ := minimal_subfamily p j η e (hh.ge.trans (le_sat _ _))
  exact ⟨β,hβ,e ∘ g,w ∘ g,fun b => hw (g b),hc,hm⟩

theorem failure_profile (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    ∃ (T : Finset (Probe n q)) (P : Ideal (Pol n q)), detects T ∧ P.IsPrime ∧
      ¬Ambient.Tests P ∧ Slice.Tangential (horizontal q) P ∧
      ∀ (K : Type) [Field K] [CharZero K] (p : Pol n q →+* K), RingHom.ker p = P →
      ∃ (L : Type) (_ : Field L) (_ : CharZero L) (j : K →+* L) (η : Fin n → L),
        η ≠ 0 ∧ ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) η) ∧ obstruction T (j.comp p) η ∧
        ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q) (w : ι → ℕ),
          gradedRows w (principal E) ∧ coversLine p j η E ∧ irredundant p j η E ∧ grows p E ∧
          ∀ i : Fin n, ∀ d : ℕ, 0 < d → 0 < axisLoss j η i p E d ∧
            axisLoss j η i p E d ≤ Fintype.card ι * (T.sup Probe.order * slots n) := by
  obtain ⟨T,hT⟩ := detect_axis hn hq
  obtain ⟨P,hP,ht,hg,hh⟩ := growth_failure hn hq h
  refine ⟨T,P,hT,hP,ht,hg,fun K _ _ p hp => ?_⟩
  subst P
  obtain ⟨L,hL,j,η,hz,ha,hg'⟩ := hh K p rfl
  have hC : CharZero L := (RingHom.charZero_iff j.injective).mp inferInstance
  obtain ⟨α,hα,e,w,hw,hc,hm⟩ := minimal_homogeneous j η p
  have ht' : ¬Ambient.Tests (RingHom.ker (j.comp p)) := by
    rwa [RingHom.ker_comp_of_injective p j.injective]
  exact ⟨L,hL,hC,j,η,hz,ha,obstructed hn hq hT ht' hz ha,α,hα,e,w,hw,hc,hm,
    hg' α e w hw hc,fun i d hd => ⟨positive_loss j η i p e hn hq ht hz ha hc hm hd,
      local_bound hT ht j η hz e hw hc i d⟩⟩

end Gromov.CurvedNonlinear.Characteristic.Flow
end
