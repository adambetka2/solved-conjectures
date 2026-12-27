module

public import Gromov.CurvedNonlinear.Tools.HomogeneousFrame

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Frame

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential
open Relations

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] (p : Pol n q →+* K)
variable {L : Type} [Field L] (j : K →+* L) (ξ : Fin n → L)
variable {ι : Type} [Fintype ι] (E : ι → equation n q)

def shiftLoss (T : Finset (Fin n →₀ ℕ)) :=
  rowRank (genericPoint n q) (shifts (principal E) T) - rowRank p (shifts (principal E) T)

def grows : Prop :=
  ∃ c : ℕ, ∀ d : ℕ, ∀ T : Finset (Fin n →₀ ℕ), fullThrough T d →
    d+1 ≤ shiftLoss p E T + c

theorem shift_growth (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    (ha : ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ))
    (h : coversLine p j ξ E) {w : ι → ℕ} (hw : gradedRows w (principal E)) :
    grows p E := by
  let W := sat (generated (known p E)) (RingHom.ker_isPrime (ray j ξ))
  obtain ⟨z,he,hz'⟩ := polynomial_gap p E hn hq ht hz h ha
  have hh : z ∉ W := by
    rintro ⟨f,hf,hx⟩
    exact hf (hz' f hx)
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hz
  have hs' : X s ∉ RingHom.ker (ray j ξ) := by
    rw [RingHom.mem_ker,ray,eval₂Hom_X']
    exact mul_ne_zero Polynomial.X_ne_zero (Polynomial.C_ne_zero.mpr hs)
  have hu : ∀ x ∈ kernel (principal E), MvPolynomial.map p ∘ x ∈ W :=
    fun x hx => le_sat _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨⟨x,hx⟩,rfl⟩))
  obtain ⟨c,hc⟩ := graded_growth W (r := genericPoint n q) (p := p)
    (IsFractionRing.injective _ _) hw hu
    ⟨s,fun _ => cancel_sat (RingHom.ker_isPrime _) hs'⟩ ⟨z,he,hh⟩
  refine ⟨c,fun d T hT => ?_⟩
  have := hc d T hT
  unfold shiftLoss
  omega

theorem all_generators (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hi : I n q ≤ RingHom.ker p)
    (h : generates p (rows p E)) {w : ι → ℕ} (hw : gradedRows w (principal E)) :
    grows p E := by
  obtain ⟨L,hL,j,ξ,hz,ha⟩ := lifted_direction hn hq ht hi
  exact shift_growth p j ξ E hn hq ht hz ha
    ((show LinearMap.range (synth (rows p E)) = mapped p from h).ge.trans (le_sat _ _)) hw

theorem growth_failure (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    ∃ P : Ideal (Pol n q), P.IsPrime ∧ ¬Ambient.Tests P ∧ Slice.Tangential (horizontal q) P ∧
      ∀ (K : Type) [Field K] [CharZero K] (p : Pol n q →+* K), RingHom.ker p = P →
      ∃ (L : Type) (_ : Field L) (j : K →+* L) (ξ : Fin n → L), ξ ≠ 0 ∧
        ann n q ≤ RingHom.ker (eval₂Hom (j.comp p) ξ) ∧
        ∀ (ι : Type) [Fintype ι] (E : ι → equation n q) (w : ι → ℕ),
          gradedRows w (principal E) → coversLine p j ξ E → grows p E := by
  obtain ⟨P,hP,ht,hg,hb⟩ := failure hn hq h
  refine ⟨P,hP,ht,hg,fun K _ _ p hp => ?_⟩
  subst P
  obtain ⟨L,hL,j,ξ,hz,ha,_⟩ := hb K p rfl
  exact ⟨L,hL,j,ξ,hz,ha,fun ι _ E _ hw hc => shift_growth p j ξ E hn hq ht hz ha hc hw⟩

omit [CharZero K] [Fintype ι] in
theorem unbounded (hg : grows p E) (b : ℕ) :
    ∃ t : Finset (Fin n →₀ ℕ), ∀ T : Finset (Fin n →₀ ℕ), t ⊆ T → b ≤ shiftLoss p E T := by
  obtain ⟨c,hc⟩ := hg
  have hf := Finsupp.finite_of_degree_le (σ := Fin n) (b+c)
  refine ⟨hf.toFinset,fun T ht => ?_⟩
  have hh := hc (b+c) T (fun m hm => ht (hf.mem_toFinset.mpr hm))
  omega

theorem fixed_frame_failure (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    ∃ P : Ideal (Pol n q), P.IsPrime ∧ ¬Ambient.Tests P ∧ Slice.Tangential (horizontal q) P ∧
      ∀ (K : Type) [Field K] [CharZero K] (p : Pol n q →+* K), RingHom.ker p = P →
      ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q) (w : ι → ℕ),
        gradedRows w (principal E) ∧ generates p (rows p E) ∧ grows p E := by
  obtain ⟨P,hP,ht,hg,hb⟩ := growth_failure hn hq h
  refine ⟨P,hP,ht,hg,fun K _ _ p hp => ?_⟩
  obtain ⟨ι,hι,E,w,hw,he⟩ := graded_generators p
  obtain ⟨L,hL,j,ξ,_,_,hh⟩ := hb K p hp
  exact ⟨ι,hι,E,w,hw,he,hh ι E w hw
    ((show LinearMap.range (synth (rows p E)) = mapped p from he).ge.trans (le_sat _ _))⟩

def savings : Prop :=
  ∀ b : ℕ, ∃ (d : ℕ) (T : Finset (Fin n →₀ ℕ)), fullThrough T d ∧ shiftLoss p E T + b ≤ d

def degreeUpper (p : Pol n q →+* K) : Prop :=
  ∀ (L : Type) [Field L] (j : K →+* L) (ξ : Fin n → L), ξ ≠ 0 →
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q) (w : ι → ℕ),
      gradedRows w (principal E) ∧ coversLine p j ξ E ∧ savings p E

theorem degree_reduction
    (upper : ∀ n q, HigherNullity n q → ∀ P : Ideal (Pol n q), P.IsPrime →
      ¬Ambient.Tests P → Slice.Tangential (horizontal q) P →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K),
        RingHom.ker p = P ∧ degreeUpper p) : Conjecture42 := by
  apply conjecture42_iff_higher_nullity.mpr
  intro n q hq
  have hn : 0 < n := by have := hq.2; omega
  by_contra h
  obtain ⟨P,hP,ht,hg,hb⟩ := growth_failure hn hq.1 h
  obtain ⟨K,hK,_,p,hp,he⟩ := upper n q hq _ hP ht hg
  obtain ⟨L,hL,j,ξ,hz,_,hc⟩ := hb K p hp
  obtain ⟨ι,hi,E,w,hw,hl,hs⟩ := he L j ξ hz
  obtain ⟨c,hc⟩ := hc ι E w hw hl
  obtain ⟨d,T,hT,hd⟩ := hs c
  exact (hc d T hT).not_gt (Nat.lt_succ_of_le hd)

end Gromov.CurvedNonlinear.Characteristic.Frame
end
