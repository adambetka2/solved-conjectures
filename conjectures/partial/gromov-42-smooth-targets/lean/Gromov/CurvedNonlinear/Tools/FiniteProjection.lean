module

public import Gromov.CurvedNonlinear.Tools.RankObstruction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Frame

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}
variable {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
variable {ι : Type} [Fintype ι] {U V : ι → FV n K}

open Relations

variable {L : Type} [Field L] (p : Pol n q →+* K) (j : K →+* L)
    (ξ : Fin n → L) (E : ι → equation n q) (T : Finset (Fin n →₀ ℕ))

def shortRelations : Set (ι → fiberRing n K) :=
  {z | z ∈ kernel (fiberRows p E) ∧ ∀ i, (z i).support ⊆ T}

def sufficient : Prop :=
  kernel (fiberRows p E) ≤
    sat (Submodule.span _ (shortRelations p E T)) (RingHom.ker_isPrime (ray j ξ))

omit [CharZero K] in
theorem finite_support :
    ∃ t, ∀ T : Finset (Fin n →₀ ℕ), t ⊆ T →
      Submodule.span _ (shortRelations p E T) = kernel (fiberRows p E) := by
  classical
  have : IsNoetherianRing (fiberRing n K) := MvPolynomial.isNoetherianRing
  refine Precision.finite_cover _ (IsNoetherian.noetherian _) _ ?_ ?_ ?_
  · intro s t h
    exact Submodule.span_mono fun z hz => ⟨hz.1,fun i => (hz.2 i).trans h⟩
  · intro t
    exact Submodule.span_le.mpr fun _ h => h.1
  intro z hz
  let t := Finset.univ.biUnion (fun i => (z i).support)
  exact ⟨t,Submodule.subset_span ⟨hz,fun i _ h => Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,h⟩⟩⟩

omit [CharZero K] in
theorem sufficient_exists :
    ∃ t, ∀ T : Finset (Fin n →₀ ℕ), t ⊆ T → ∀ (L : Type) [Field L] (j : K →+* L)
      (ξ : Fin n → L), sufficient p j ξ E T := by
  obtain ⟨t,ht⟩ := finite_support p E
  refine ⟨t,fun T h L _ j ξ => ?_⟩
  unfold sufficient
  rw [ht T h]
  exact le_sat _ _

theorem short_gap (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests (RingHom.ker p))
    (hz : ξ ≠ 0) (ha : ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ))
    (h : coversLine p j ξ E) (hs : sufficient p j ξ E T) :
    ∃ z ∈ shortRelations p E T, ∀ f : fiberRing n K,
      f • z ∈ generated (known p E) → ray j ξ f = 0 := by
  obtain ⟨z,hz,hz'⟩ := polynomial_gap p E hn hq ht hz h ha
  by_contra! hh
  have hj := RingHom.ker_isPrime (ray j ξ)
  have he : Submodule.span _ (shortRelations p E T) ≤ sat (generated (known p E)) hj := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    obtain ⟨f,hf,he⟩ := hh _ hx
    exact ⟨f,he,hf⟩
  obtain ⟨f,hf,he'⟩ := Local.through hj he (hs hz)
  exact hf (hz' f he')

theorem single_drop (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests (RingHom.ker p))
    (hz : ξ ≠ 0) (ha : ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ))
    (h : coversLine p j ξ E) (hs : sufficient p j ξ E T) :
    rowRank p (shifts (principal E) T) < rowRank (genericPoint n q) (shifts (principal E) T) := by
  obtain ⟨z,⟨hz,hT⟩,he⟩ := short_gap p j ξ E T hn hq ht hz ha h hs
  by_contra! hle
  have hh : z ∈ generated (known p E) :=
    shifted_lift (principal E) T (IsFractionRing.injective _ _) hle hz hT
  exact one_ne_zero ((map_one (ray j ξ)).symm.trans (he 1 (by rwa [one_smul])))

end Gromov.CurvedNonlinear.Characteristic.Frame
end
