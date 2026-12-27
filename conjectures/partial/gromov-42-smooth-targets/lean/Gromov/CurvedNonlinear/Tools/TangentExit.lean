module

public import Gromov.CurvedNonlinear.Tools.TangentPowers

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

open Gromov.CurvedNonlinear.Characteristic.Frame Relations Module

variable {n q : ℕ} {K : Type} [Field K] (p : Pol n q →+* K)

variable (v : Fin n → Pol n q)
def weightedD := ∑ i, v i • horizontal q i

lemma weighted_apply (x : Pol n q) : weightedD v x = ∑ i, v i * horizontal q i x := by
  let e : Derivation ℚ (Pol n q) (Pol n q) →ₗ[Pol n q] Pol n q :=
    { toFun := fun d => d x, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  change e (∑ i, v i • horizontal q i) = _
  rw [map_sum]
  rfl

lemma weighted_symbol (F : Symb n q) :
    dx (weightedD v) F = ∑ i, C (v i) * diffAxis q i F := by
  ext m
  simp only [dx_coeff,weighted_apply,coeff_sum,coeff_C_mul,diffAxis]

variable {r : Fin n} {s : SymSlot n} {F : Symb n q}

theorem mixed_exit (hd : tangent p (weightedD v)) (hr : p (v r) ≠ 0)
    (hf : F ∈ slotRadical p s) (he : diffAxis q r F ∉ slotRadical p s) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (j : K →+* L) (η : Fin n → L),
      let ψ := eval₂Hom (j.comp p) η
      slotRadical p s ≤ RingHom.ker ψ ∧ ψ (diffAxis q r F) ≠ 0 ∧
        ((∃ i, i ≠ r ∧ p (v i) ≠ 0 ∧ ψ (diffAxis q i F) ≠ 0) ∨
          (η ≠ 0 ∧ ∃ i, ψ (pderiv i F) ≠ 0)) := by
  have hh := mt (slot_detect (s := s) (F := diffAxis q r F) p) he
  push Not at hh
  obtain ⟨L,hL,hC,j,η,ha,hv⟩ := hh
  let ψ := eval₂Hom (j.comp p) η
  refine ⟨L,hL,hC,j,η,ha,hv,?_⟩
  have hx : ∀ x, j.comp p x = 0 → j.comp p (weightedD v x) = 0 := by
    change ∀ x ∈ RingHom.ker (j.comp p), weightedD v x ∈ RingHom.ker (j.comp p)
    rw [RingHom.ker_comp_of_injective p j.injective]
    exact hd
  obtain ⟨δ,hδ⟩ := Conormal.extend (p := j.comp p) (weightedD v) hx
  have ht := at_field hδ η F
  have hz : ψ F = 0 := ha hf
  by_contra! h
  have h0 (i : Fin n) : ψ (pderiv i F) * δ (η i) = 0 := by
    by_cases hη : η = 0
    · simp [hη]
    · rw [h.2 hη i,zero_mul]
  have h1 (i : Fin n) (hi : i ≠ r) : ψ (C (v i) * diffAxis q i F) = 0 := by
    rw [map_mul]
    by_cases hvi : p (v i) = 0
    · simp [ψ,hvi]
    · rw [h.1 i hi hvi,mul_zero]
  rw [hz,map_zero,Finset.sum_eq_zero (fun i _ => h0 i),add_zero,weighted_symbol,map_sum,
    Finset.sum_eq_single r (fun i _ hi => h1 i hi) (by simp),map_mul,eval₂Hom_C] at ht
  exact mul_ne_zero ((map_ne_zero_iff j j.injective).mpr hr) hv ht.symm

def splitExit (s : SymSlot n) (r : Fin n) (a : Probe n q) :=
  ∃ k < a.order,
    (∀ m ≤ k, (diffAxis q r)^[m] a.scalar ∈ slotRadical p s) ∧
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (j : K →+* L) (η : Fin n → L),
      let ψ := eval₂Hom (j.comp p) η
      let F := (diffAxis q r)^[k] a.scalar
      slotRadical p s ≤ RingHom.ker ψ ∧ ψ (diffAxis q r F) ≠ 0 ∧
        ((∃ i, i ≠ r ∧ p (v i) ≠ 0 ∧ ψ (diffAxis q i F) ≠ 0) ∨
          (0 < k ∧ η ≠ 0 ∧ ∃ i, ψ (pderiv i F) ≠ 0))

theorem split_exit (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests (RingHom.ker p))
    (hd : tangent p (weightedD v)) (hr : p (v r) ≠ 0) {a : Probe n q}
    (h : exits p s r a) : splitExit p v s r a := by
  obtain ⟨k,hk,hf,he⟩ := h
  rw [Function.iterate_succ_apply'] at he
  obtain ⟨L,hL,hC,j,η,ha,hv,hh⟩ := mixed_exit p v hd hr (hf k le_rfl) he
  refine ⟨k,hk,hf,L,hL,hC,j,η,ha,hv,?_⟩
  rcases hh with h|⟨hz,i,hi⟩
  · exact .inl h
  right
  refine ⟨?_,hz,i,hi⟩
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,Function.iterate_zero_apply] at hi
  exact hi (test_zero hn hq (by rwa [RingHom.ker_comp_of_injective p j.injective]) hz
    ((scalar_slot p s).trans (Ideal.le_radical.trans ha))
    (speed_test (Graded.minor_mem _ _ a.normal) a.low i))

theorem tangent_failure (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    ∃ (S : Finset (Probe n q)) (P : Ideal (Pol n q)), detects S ∧ P.IsPrime ∧
      ¬Ambient.Tests P ∧ Slice.Tangential (horizontal q) P ∧
      ∀ (K : Type) [Field K] [CharZero K] (p : Pol n q →+* K), RingHom.ker p = P →
        ∃ s : SymSlot n, ∀ v : Fin n → Pol n q, tangent p (weightedD v) →
          ∀ r : Fin n, p (v r) ≠ 0 → ∃ a ∈ S, splitExit p v s r a := by
  obtain ⟨S,P,hS,hP,ht,hg,he⟩ := exit_failure hn hq h
  refine ⟨S,P,hS,hP,ht,hg,fun K hK hC p hp => ?_⟩
  obtain ⟨s,hs⟩ := he K p hp
  refine ⟨s,fun v hd r hr => ?_⟩
  obtain ⟨a,ha,h⟩ := hs r
  exact ⟨a,ha,split_exit p v hn hq (by rwa [hp]) hd hr h⟩

end Gromov.CurvedNonlinear.Characteristic.Flow
end
