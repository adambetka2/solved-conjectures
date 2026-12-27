module

public import Gromov.CurvedNonlinear.Tools.PolynomialRelations
public import Gromov.CurvedNonlinear.Tools.ShiftRank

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
    (ξ : Fin n → L) (E : ι → equation n q)

def coversLine : Prop :=
  mapped p ≤ sat (LinearMap.range (synth (rows p E))) (RingHom.ker_isPrime (lineEval j ξ))

def irredundant : Prop :=
  ∀ i, rows p E i ∉ sat (Submodule.span (symbols n K)
    (Set.range fun a : {x : ι // x ≠ i} => rows p E a.val)) (RingHom.ker_isPrime (lineEval j ξ))

theorem minimal_subfamily (hc : coversLine p j ξ E) :
    ∃ (α : Type) (_ : Fintype α) (g : α → ι), coversLine p j ξ (E ∘ g) ∧
      irredundant p j ξ (E ∘ g) := by
  classical
  let R (m : ℕ) := ∃ (α : Type) (_ : Fintype α) (g : α → ι),
    coversLine p j ξ (E ∘ g) ∧ Fintype.card α = m
  have he : ∃ m, R m := ⟨_,ι,inferInstance,_root_.id,hc,rfl⟩
  obtain ⟨α,hi,g,h,hm⟩ := Nat.find_spec he
  refine ⟨α,hi,g,h,fun i hx => ?_⟩
  let τ := {x : α // x ≠ i}
  let D : τ → equation n q := E ∘ g ∘ Subtype.val
  have hs : coversLine p j ξ D := by
    refine le_trans h (Local.through _ ?_)
    rw [synth,synth,Fintype.range_linearCombination,Fintype.range_linearCombination]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    by_cases ha : a = i
    · subst a
      exact hx
    exact le_sat _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨⟨a,ha⟩,rfl⟩))
  have hl := Nat.find_min' he (show R (Fintype.card τ) from ⟨τ,inferInstance,g ∘ Subtype.val,hs,rfl⟩)
  rw [← hm] at hl
  exact (Fintype.card_subtype_lt (p := fun x => x ≠ i) (x := i) (fun h => h rfl)).not_ge hl

theorem minimal_rows :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q), coversLine p j ξ E ∧
      irredundant p j ξ E := by
  obtain ⟨α,hα,e,h⟩ := finite_rows p
  have hh : LinearMap.range (synth (rows p e)) = mapped p := h
  obtain ⟨β,hβ,g,hg,hi⟩ := minimal_subfamily p j ξ e (hh.ge.trans (le_sat _ _))
  exact ⟨β,hβ,e ∘ g,hg,hi⟩

theorem minimal_coefficients (hm : irredundant p j ξ E) {z : ι → symbols n K}
    (hz : z ∈ relations (rows p E)) (i : ι) : lineEval j ξ (z i) = 0 := by
  classical
  by_contra hn
  apply hm i
  refine ⟨z i,hn,?_⟩
  have he : ∑ a, z a • rows p E a = 0 := by rw [← synth_apply]; exact hz
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he
  rw [eq_neg_of_add_eq_zero_left he]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ (fun a ha => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range.mpr ⟨⟨a,(Finset.mem_erase.mp ha).1⟩,rfl⟩))))

abbrev genericPoint (n q : ℕ) := algebraMap (Pol n q) (FractionRing (Pol n q))

def deficient : Prop :=
  ∃ t, ∀ T : Finset (Fin n →₀ ℕ), t ⊆ T →
    rowRank p (shifts (principal E) T) < rowRank (genericPoint n q) (shifts (principal E) T)

theorem rank_drop (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests (RingHom.ker p))
    (hz : ξ ≠ 0) (ha : ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ))
    (h : coversLine p j ξ E) : deficient p E := by
  obtain ⟨z,hz,hz'⟩ := polynomial_gap p E hn hq ht hz h ha
  have hh : z ∉ generated (known p E) := by
    intro he
    exact one_ne_zero ((map_one (ray j ξ)).symm.trans (hz' 1 (by rwa [one_smul])))
  exact strict_drop (p := p) (A := principal E) (genericPoint n q)
    (IsFractionRing.injective _ _) ⟨z,hz,hh⟩

def persistentDrop (p : Pol n q →+* K) : Prop :=
  ∃ (L : Type) (_ : Field L) (j : K →+* L) (ξ : Fin n → L), ξ ≠ 0 ∧
    ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ) ∧
    (∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q),
      coversLine p j ξ E ∧ irredundant p j ξ E) ∧
    ∀ (ι : Type) [Fintype ι] (E : ι → equation n q), coversLine p j ξ E → deficient p E

theorem obstruction_at (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hi : I n q ≤ RingHom.ker p) :
    persistentDrop p := by
  obtain ⟨L,hL,j,ξ,hz,ha⟩ := lifted_direction hn hq ht hi
  exact ⟨L,hL,j,ξ,hz,ha,minimal_rows p j ξ,fun _ _ E => rank_drop p j ξ E hn hq ht hz ha⟩

theorem failure (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    ∃ P : Ideal (Pol n q), P.IsPrime ∧ ¬Ambient.Tests P ∧
      Slice.Tangential (horizontal q) P ∧
      ∀ (K : Type) [Field K] [CharZero K] (p : Pol n q →+* K), RingHom.ker p = P →
        persistentDrop p := by
  obtain ⟨P,hP,ht,hg,hb⟩ := blocked_general hn hq h
  refine ⟨P,hP,ht,hg,fun K _ _ p hp => ?_⟩
  subst P
  exact obstruction_at p hn hq ht ((blocked_iff hn hq hP ht).mp hb)

def retained (p : Pol n q →+* K) : Prop :=
  ∀ (L : Type) [Field L] (j : K →+* L) (ξ : Fin n → L), ξ ≠ 0 →
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q), coversLine p j ξ E ∧
      ∀ t, ∃ T : Finset (Fin n →₀ ℕ), t ⊆ T ∧
        rowRank (genericPoint n q) (shifts (principal E) T) ≤ rowRank p (shifts (principal E) T)

theorem reduction
    (upper : ∀ n q, HigherNullity n q → ∀ P : Ideal (Pol n q), P.IsPrime →
      ¬Ambient.Tests P → Slice.Tangential (horizontal q) P →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K),
        RingHom.ker p = P ∧ retained p) : Conjecture42 := by
  apply conjecture42_iff_higher_nullity.mpr
  intro n q hq
  have hn : 0 < n := by have := hq.2; omega
  by_contra h
  obtain ⟨P,hP,ht,hg,hb⟩ := failure hn hq.1 h
  obtain ⟨K,hK,_,p,hp,he⟩ := upper n q hq _ hP ht hg
  obtain ⟨L,hL,j,ξ,hz,_,_,hd⟩ := hb K p hp
  obtain ⟨ι,hi,E,hs,hh⟩ := he L j ξ hz
  obtain ⟨t,ht⟩ := hd ι E hs
  obtain ⟨T,hT,hc⟩ := hh t
  exact (ht T hT).not_ge hc

end Gromov.CurvedNonlinear.Characteristic.Frame
end
