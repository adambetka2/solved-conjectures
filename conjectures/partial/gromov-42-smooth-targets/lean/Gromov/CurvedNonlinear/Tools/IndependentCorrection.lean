module

public import Gromov.CurvedNonlinear.Tools.DefectLine
public import Gromov.CurvedNonlinear.Tools.RelationFiber

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}

open Gromov.Differential

variable {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K} {ξ : Fin n → K}

omit [CharZero K] in
lemma centre_scalar (ξ : Fin n → K) (t : K) :
    centre ξ (algebraMap K (symbols n K) t) = t := by
  change centre ξ (C (MvPowerSeries.C t)) = _
  rw [centre,eval₂Hom_C,MvPowerSeries.constantCoeff_C]

abbrev corrections (p : Pol n q →+* K) (ξ : Fin n → K) :=
  Fiber.Space (centre ξ) (mapped p) (vertical p)

def correctionRank (p : Pol n q →+* K) (ξ : Fin n → K) :=
  Module.finrank K (corrections p ξ)

theorem finite_corrections (p : Pol n q →+* K) (ξ : Fin n → K) :
    Module.Finite K (corrections p ξ) :=
  Fiber.finite (centre_scalar ξ) _ (vertical_fg p)

theorem minimum_corrections (p : Pol n q →+* K) (ξ : Fin n → K) :
    IsLeast {k : ℕ | ∃ x : Fin k → vertical p, Fiber.generates (centre ξ) (mapped p) x}
      (correctionRank p ξ) :=
  Fiber.minimum (centre_scalar ξ) (vertical_fg p)

theorem positive_iff (p : Pol n q →+* K) (ξ : Fin n → K) :
    0 < correctionRank p ξ ↔ ∃ v ∈ vertical p, v ∉ dependent p ξ :=
  Fiber.positive (centre_scalar ξ) (vertical_fg p)

theorem positive_support (h : 0 < correctionRank p ξ) :
    ann n q ≤ RingHom.ker (eval₂Hom p ξ) := by
  obtain ⟨v,hv,he⟩ := (positive_iff _ _).mp h
  intro f hf
  rw [RingHom.mem_ker,← at_centre]
  by_contra hn
  apply he
  let a := transfer p f
  let b := algebraMap K (symbols n K) (centre ξ a)⁻¹
  have ha : a • v ∈ mapped p := by
    rw [← Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_smul]
    exact Module.mem_annihilator.mp (mapped_ann p hf) _
  have hb : 1 - b * a ∈ RingHom.ker (centre ξ) := by
    rw [RingHom.mem_ker,map_sub,map_one,map_mul,show centre ξ b = (centre ξ a)⁻¹ from
      centre_scalar _ _,inv_mul_cancel₀ hn,sub_self]
  refine Submodule.mem_sup.mpr ⟨_,(mapped p).smul_mem b ha,_,Submodule.smul_mem_smul hb hv,?_⟩
  rw [sub_smul,one_smul,mul_smul,add_sub_cancel]

theorem rank_at_zero (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) :
    0 < correctionRank p 0 ↔ I n q ≤ RingHom.ker p := by
  constructor
  · intro h c hc
    have hh := positive_support h (constant_symbol hc)
    rwa [RingHom.mem_ker,eval₂Hom_C] at hh
  exact fun hi => (positive_iff _ _).mpr (independent_at_zero hn hq ht hi)

theorem rank_criterion (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (ξ : Fin n → K) :
    0 < correctionRank p ξ ↔ ann n q ≤ RingHom.ker (eval₂Hom p ξ) := by
  refine ⟨positive_support,fun ha => ?_⟩
  by_cases hz : ξ = 0
  · rw [hz,rank_at_zero hn hq ht]
    intro c hc
    have hh := ha (constant_symbol hc)
    rwa [RingHom.mem_ker,eval₂Hom_C] at hh
  have he := independent_along (p := p) (j := RingHom.id K) hn hq ht hz ha 1
  rw [one_smul] at he
  exact (positive_iff _ _).mpr he

end Gromov.CurvedNonlinear.Characteristic
end
