module

public import Gromov.CurvedNonlinear.Tools.FiniteProjection
public import Gromov.CurvedNonlinear.Tools.MinimalRelation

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

def recoverable : Submodule K (ι × ↥T → K) :=
  ((sat (generated (known p E)) (RingHom.ker_isPrime (ray j ξ))).restrictScalars K).comap
    (assemble T)

omit [CharZero K] in
lemma projected {x : ι × ↥T → Pol n q} (hx : annihilates (shifts (principal E) T) x) :
    p ∘ x ∈ recoverable p j ξ E T := by
  change assemble T (p ∘ x) ∈ sat (generated (known p E)) (RingHom.ker_isPrime (ray j ξ))
  rw [assemble_change]
  exact le_sat _ _ (Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨assemble T x,(assembled_kernel (principal E) T _).mpr hx⟩,rfl⟩))

theorem circuit_gap [DecidableEq ι] (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    (ha : ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ))
    (h : coversLine p j ξ E) (hs : sufficient p j ξ E T) :
    ∃ (α : Type) (_ : Fintype α) (u : α → ι × ↥T) (z : α → K), Function.Injective u ∧
      annihilates (Relations.change p (restrictColumns (shifts (principal E) T) u)) z ∧
      place u z ∉ recoverable p j ξ E T ∧ (∀ i, z i ≠ 0) ∧
      rowRank p (restrictColumns (shifts (principal E) T) u) + 1 = Fintype.card α ∧
      rowRank (genericPoint n q) (restrictColumns (shifts (principal E) T) u) = Fintype.card α := by
  obtain ⟨z,⟨hz,hT⟩,he⟩ := short_gap p j ξ E T hn hq ht hz ha h hs
  let x : ι × ↥T → K := fun i => (z i.1).coeff i.2.val
  have hh : assemble T x = z := recover_coeffs T z hT
  refine Relations.circuit _ (IsFractionRing.injective _ _) _
    (fun _ hx => projected p j ξ E T hx) ⟨x,?_,?_⟩
  · rw [shifts_change,← assembled_kernel,hh]
    exact hz
  rintro ⟨f,hf,hx⟩
  change f • assemble T x ∈ generated (known p E) at hx
  rw [hh] at hx
  exact hf (he f hx)

def oneCut (p : Pol n q →+* K) : Prop :=
  ∀ (L : Type) [Field L] (j : K →+* L) (ξ : Fin n → L), ξ ≠ 0 →
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q) (T : Finset (Fin n →₀ ℕ)),
      coversLine p j ξ E ∧ sufficient p j ξ E T ∧
      rowRank (genericPoint n q) (shifts (principal E) T) ≤ rowRank p (shifts (principal E) T)

theorem one_cut_reduction
    (upper : ∀ n q, HigherNullity n q → ∀ P : Ideal (Pol n q), P.IsPrime →
      ¬Ambient.Tests P → Slice.Tangential (horizontal q) P →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K),
        RingHom.ker p = P ∧ oneCut p) : Conjecture42 := by
  apply conjecture42_iff_higher_nullity.mpr
  intro n q hq
  have hn : 0 < n := by have := hq.2; omega
  by_contra h
  obtain ⟨P,hP,ht,hg,hb⟩ := failure hn hq.1 h
  obtain ⟨K,hK,_,p,rfl,he⟩ := upper n q hq _ hP ht hg
  obtain ⟨L,hL,j,ξ,hz,ha,_⟩ := hb K p rfl
  obtain ⟨ι,hi,E,T,hs,hT,hc⟩ := he L j ξ hz
  exact (single_drop p j ξ E T hn hq.1 ht hz ha hs hT).not_ge hc

end Gromov.CurvedNonlinear.Characteristic.Frame
end
