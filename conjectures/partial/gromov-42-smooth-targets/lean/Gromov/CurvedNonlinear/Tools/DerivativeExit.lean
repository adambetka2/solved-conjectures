module

public import Gromov.CurvedNonlinear.Tools.DerivativePowers

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

open Gromov.CurvedNonlinear.Characteristic.Frame Relations Module

variable {n q : ℕ} {K : Type} [Field K] (p : Pol n q →+* K)

def exits (s : SymSlot n) (i : Fin n) (a : Probe n q) :=
  ∃ k < a.order,
    (∀ m ≤ k, (diffAxis q i)^[m] a.scalar ∈ slotRadical p s) ∧
    (diffAxis q i)^[k+1] a.scalar ∉ slotRadical p s

lemma first_exit {s : SymSlot n} {i : Fin n} {a : Probe n q}
    (h : a.read i ∉ slotRadical p s) : exits p s i a := by
  classical
  have he : ∃ k, (diffAxis q i)^[k] a.scalar ∉ slotRadical p s := ⟨a.order,h⟩
  have hl : Nat.find he ≤ a.order := Nat.find_min' he h
  have hm := Nat.find_spec he
  have hh (m) (hv : m < Nat.find he) : (diffAxis q i)^[m] a.scalar ∈ slotRadical p s :=
    of_not_not (Nat.find_min he hv)
  generalize Nat.find he = k at hl hm hh
  cases k with
  | zero =>
    exact (hm (Ideal.le_radical (scalar_slot p s (Graded.minor_mem _ _ a.normal)))).elim
  | succ k => exact ⟨k,by omega,fun m h => hh m (by omega),hm⟩

variable (S : Finset (Probe n q))

theorem exits_iff (hn : 0 < n) (hq : slots n < q) (hS : detects S)
    (ht : ¬Ambient.Tests (RingHom.ker p)) :
    I n q ≤ RingHom.ker p ↔ ∃ s : SymSlot n, ∀ i : Fin n, ∃ a ∈ S, exits p s i a := by
  constructor
  · intro hi
    obtain ⟨L,hL,j,η,hη,ha⟩ := lifted_direction hn hq ht hi
    obtain ⟨s,hs⟩ := missing_slot p j η ha
    refine ⟨s,fun i => ?_⟩
    obtain ⟨a,h,hv⟩ := hS L (j.comp p) η
      (by rwa [RingHom.ker_comp_of_injective p j.injective]) hη i
    exact ⟨a,h,first_exit p (fun hx => hv (slot_zero p j η hs hx))⟩
  · rintro ⟨s,h⟩
    by_contra hi
    obtain ⟨a,_,k,_,_,hk⟩ := h ⟨0,hn⟩
    rw [slot_of_multiplier p hi s] at hk
    exact hk Submodule.mem_top

theorem exit_failure (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    ∃ (S : Finset (Probe n q)) (P : Ideal (Pol n q)), detects S ∧ P.IsPrime ∧
      ¬Ambient.Tests P ∧ Slice.Tangential (horizontal q) P ∧
      ∀ (K : Type) [Field K] [CharZero K] (p : Pol n q →+* K), RingHom.ker p = P →
        ∃ s : SymSlot n, ∀ i : Fin n, ∃ a ∈ S, exits p s i a := by
  obtain ⟨S,hS⟩ := detect_axis hn hq
  obtain ⟨P,hP,ht,hg,hb⟩ := blocked_general hn hq h
  refine ⟨S,P,hS,hP,ht,hg,fun K _ _ p hp => ?_⟩
  subst P
  exact (exits_iff p S hn hq hS ht).mp ((blocked_iff hn hq hP ht).mp hb)

end Gromov.CurvedNonlinear.Characteristic.Flow
end
