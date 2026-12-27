module

public import Gromov.CurvedNonlinear.Tools.UniformProjection
public import Gromov.CurvedNonlinear.Tools.CircuitTest

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Variation

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential
open Relations Gromov.CurvedNonlinear.Characteristic.Frame
open scoped Classical

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] (p : Pol n q →+* K)
variable {L : Type} [Field L] (j : K →+* L) (ξ : Fin n → L)
variable {ι : Type} [Fintype ι] (E : ι → equation n q)

def missed (z : ι → fiberRing n K) (t : Finset (Address n q)) (d : ℕ) :=
  ∀ T : Finset (Address n q), t ⊆ T → ∀ e ≥ d,
    z ∉ sat (visible p T (principal E) e) (RingHom.ker_isPrime (ray j ξ))

def badCircuit (U : Finset (Fin n →₀ ℕ)) (t : Finset (Address n q)) (d : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (u : α → ι × ↥U) (z : α → K),
    let A := restrictColumns (shifts (principal E) U) u
    Function.Injective u ∧ annihilates (Relations.change p A) z ∧ (∀ i, z i ≠ 0) ∧
      rowRank p A + 1 = Fintype.card α ∧ rowRank (genericPoint n q) A = Fintype.card α ∧
      missed p j ξ E (assemble U (place u z)) t d

theorem uniform_circuit (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) {S : Set (Address n q)}
    (hi : Independent (RingHom.ker p) S) :
    ∃ (t : Finset (Address n q)) (d : ℕ), (∀ a ∈ t, a ∉ S) ∧ 0 < d ∧
      ∀ (L : Type) [Field L] (j : K →+* L) (ξ : Fin n → L), ξ ≠ 0 →
        ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ) → coversLine p j ξ E →
        ∀ U, Frame.sufficient p j ξ E U → badCircuit p j ξ E U t d := by
  classical
  obtain ⟨t,d,ha,hd,hh⟩ := uniform_projection p (principal E) hi
  refine ⟨t,d,ha,hd,fun L _ j ξ hz hc hl U hu => ?_⟩
  obtain ⟨α,hα,u,z,h1,h2,h3,h4,h5,h6⟩ := circuit_gap p j ξ E U hn hq ht hz hc hl hu
  refine ⟨α,hα,u,z,h1,h2,h4,h5,h6,fun T hT e he => ?_⟩
  rw [hh T hT e he]
  exact h3

theorem uniform_failure (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    ∃ (P : Ideal (Pol n q)) (F : Finset (Universal.Index n q)), P.IsPrime ∧
      ¬Ambient.Tests P ∧ Slice.Tangential (horizontal q) P ∧
      F.card ≤ n ∧ (∀ t ∈ F, t.2 ≠ 0) ∧ Independent P (remaining F) ∧
      ∀ (K : Type) [Field K] [CharZero K] (p : Pol n q →+* K), RingHom.ker p = P →
      ∃ (L : Type) (_ : Field L) (j : K →+* L) (ξ : Fin n → L), ξ ≠ 0 ∧
        ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ) ∧
        ∀ (ι : Type) [Fintype ι] (E : ι → equation n q), coversLine p j ξ E →
        ∃ (t : Finset (Address n q)) (d : ℕ), (∀ a ∈ t, a ∉ remaining F) ∧ 0 < d ∧
          ∀ U, Frame.sufficient p j ξ E U → badCircuit p j ξ E U t d := by
  obtain ⟨P,hP,ht,hg,hb⟩ := Frame.failure hn hq h
  obtain ⟨F,hc,hf,hi⟩ := independent hP ht
  refine ⟨P,F,hP,ht,hg,hc,hf,hi,fun K _ _ p hp => ?_⟩
  subst P
  obtain ⟨L,hL,j,ξ,hz,hχ,_⟩ := hb K p rfl
  refine ⟨L,hL,j,ξ,hz,hχ,fun ι _ E hE => ?_⟩
  obtain ⟨t,d,ha,hd,he⟩ := uniform_circuit p E hn hq ht hi
  exact ⟨t,d,ha,hd,he L j ξ hz hχ hE⟩

end Gromov.CurvedNonlinear.Characteristic.Variation
end
