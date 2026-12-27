module

public import Gromov.CurvedNonlinear.Tools.DerivativeExit

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

open Gromov.CurvedNonlinear.Characteristic.Frame Relations Module

variable {n q : ℕ} {K : Type} [Field K] (p : Pol n q →+* K)

variable {s : SymSlot n} {F : Symb n q}

lemma slot_detect (h : ∀ (L : Type) [Field L] [CharZero L] (j : K →+* L) (η : Fin n → L),
    slotRadical p s ≤ RingHom.ker (eval₂Hom (j.comp p) η) → eval₂Hom (j.comp p) η F = 0) :
    F ∈ slotRadical p s := by
  let J := (specialised p).colon {Pi.single s 1}
  have hh : MvPolynomial.map p F ∈ J.radical := by
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    rintro Q ⟨hl,hq⟩
    obtain ⟨L,hL,π,hπ,_⟩ := fraction_at Q hq
    let j := π.comp (C : K →+* MvPolynomial (Fin n) K)
    have : CharZero L := (RingHom.charZero_iff
      ((j.comp p).comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
    let η := fun i : Fin n => π (X i)
    have he : π.comp (MvPolynomial.map p) = eval₂Hom (j.comp p) η := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [j]
      · intro i; simp [η]
    rw [← hπ]
    change π.comp (MvPolynomial.map p) F = 0
    rw [he]
    apply h L j η
    apply (RingHom.ker_isPrime _).isRadical.radical_le_iff.mpr
    rw [← he]
    rw [← hπ] at hl
    exact Ideal.comap_mono hl
  obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp hh
  refine Ideal.mem_radical_iff.mpr ⟨k,?_⟩
  rw [slotIdeal,Ideal.mem_comap,map_pow]
  exact hk

variable (d : Derivation ℚ (Pol n q) (Pol n q))

def tangent := ∀ f ∈ RingHom.ker p, d f ∈ RingHom.ker p

theorem tangent_rule (hd : tangent p d) (hf : F ∈ slotRadical p s)
    (hs : ∀ (L : Type) [Field L] [CharZero L] (j : K →+* L) (η : Fin n → L), η ≠ 0 →
      slotRadical p s ≤ RingHom.ker (eval₂Hom (j.comp p) η) →
        ∀ i, eval₂Hom (j.comp p) η (pderiv i F) = 0) :
    dx d F ∈ slotRadical p s := by
  apply slot_detect
  intro L hL hC j η ha
  have he : ∀ x, j.comp p x = 0 → j.comp p (d x) = 0 := by
    change ∀ x ∈ RingHom.ker (j.comp p), d x ∈ RingHom.ker (j.comp p)
    rw [RingHom.ker_comp_of_injective p j.injective]
    exact hd
  obtain ⟨δ,hδ⟩ := Conormal.extend (p := j.comp p) d he
  have hh := at_field hδ η F
  have hz : eval₂Hom (j.comp p) η F = 0 := ha hf
  have hu (i : Fin n) : eval₂Hom (j.comp p) η (pderiv i F) * δ (η i) = 0 := by
    by_cases h : η = 0
    · simp [h]
    · rw [hs L j η h ha i,zero_mul]
  rw [hz,map_zero,Finset.sum_eq_zero (fun i _ => hu i),add_zero] at hh
  exact hh.symm

theorem tangent_low (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests (RingHom.ker p))
    (hd : tangent p d) (hf : F ∈ ann n q) (hl : F ∈ Coisotropic.low n q) (s : SymSlot n) :
    dx d F ∈ slotRadical p s := by
  apply tangent_rule p d hd (Ideal.le_radical (scalar_slot p s hf))
  intro L hL hC j η hz ha i
  exact test_zero hn hq (by rwa [RingHom.ker_comp_of_injective p j.injective]) hz
    ((scalar_slot p s).trans (Ideal.le_radical.trans ha)) (speed_test hf hl i)

theorem tangent_probe (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests (RingHom.ker p))
    (hd : tangent p d) (a : Probe n q) (s : SymSlot n) :
    dx d a.scalar ∈ slotRadical p s :=
  tangent_low p d hn hq ht hd (Graded.minor_mem _ _ a.normal) a.low s

end Gromov.CurvedNonlinear.Characteristic.Flow
end
