module

public import Gromov.CurvedNonlinear.Tools.TangentExit

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

open Gromov.CurvedNonlinear.Characteristic.Frame Relations Module

variable {n q : ℕ} {K : Type} [Field K] (p : Pol n q →+* K)

def vanishes (η : Fin n → K) (F : Symb n q) : ℕ → Prop
  | 0 => eval₂Hom p η F = 0
  | k+1 => eval₂Hom p η F = 0 ∧ ∀ i, vanishes η (pderiv i F) k

variable {F : Symb n q} {η : Fin n → K} {k : ℕ}
    (d : Derivation ℚ (Pol n q) (Pol n q))

lemma vanish_zero (h : vanishes p η F k) : eval₂Hom p η F = 0 := by
  cases k with
  | zero => exact h
  | succ k => rw [vanishes] at h; exact h.1

theorem lower_order (hd : tangent p d) (h : vanishes p η F (k+1)) :
    vanishes p η (dx d F) k := by
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  obtain ⟨δ,hδ⟩ := Conormal.extend (p := p) d hd
  have he (G : Symb n q) (m : ℕ) (hg : vanishes p η G (m+1)) :
      eval₂Hom p η (dx d G) = 0 := by
    rw [vanishes] at hg
    have hh := at_field hδ η G
    rw [hg.1,map_zero,Finset.sum_eq_zero (fun i _ =>
      mul_eq_zero_of_left (vanish_zero p (hg.2 i)) _),add_zero] at hh
    exact hh.symm
  induction k generalizing F with
  | zero => exact he _ _ h
  | succ k ih =>
    rw [vanishes]
    refine ⟨he _ _ h,fun i => ?_⟩
    rw [← dx_pderiv]
    rw [vanishes] at h
    exact ih (h.2 i)

theorem iterate_zero (hd : tangent p d) (h : vanishes p η F k) :
    eval₂Hom p η ((dx d)^[k] F) = 0 := by
  induction k generalizing F with
  | zero => exact vanish_zero p h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (lower_order p d hd h)

theorem stable_exit (hn : 0 < n) (hq : slots n < q) (ht : ¬Ambient.Tests (RingHom.ker p))
    {i : Fin n} (hd : tangent p (horizontal q i)) {a : Probe n q} {s : SymSlot n}
    (he : exits p s i a) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ a.order ∧
      (∀ m < k, (diffAxis q i)^[m] a.scalar ∈ slotRadical p s) ∧
        ∃ (L : Type) (_ : Field L) (_ : CharZero L) (j : K →+* L) (η : Fin n → L),
          η ≠ 0 ∧ slotRadical p s ≤ RingHom.ker (eval₂Hom (j.comp p) η) ∧
          eval₂Hom (j.comp p) η ((diffAxis q i)^[k] a.scalar) ≠ 0 ∧
          vanishes (j.comp p) η a.scalar 1 ∧ ¬vanishes (j.comp p) η a.scalar k := by
  obtain ⟨k,hk,hf,hh⟩ := he
  cases k with
  | zero => exact (hh (tangent_probe p (horizontal q i) hn hq ht hd a s)).elim
  | succ k =>
    have hv := mt (slot_detect (s := s) (F := (diffAxis q i)^[k+1+1] a.scalar) p) hh
    push Not at hv
    obtain ⟨L,hL,hC,j,η,ha,hv⟩ := hv
    have hd' : tangent (j.comp p) (horizontal q i) := by
      unfold tangent
      rwa [RingHom.ker_comp_of_injective p j.injective]
    have hz : η ≠ 0 := by
      intro h
      obtain ⟨δ,hδ⟩ := Conormal.extend (p := j.comp p) (horizontal q i) hd'
      have hg := at_field hδ η ((diffAxis q i)^[k+1] a.scalar)
      rw [show eval₂Hom (j.comp p) η _ = 0 from ha (hf _ le_rfl),map_zero,
        Finset.sum_eq_zero (fun r _ => by simp [h]),add_zero] at hg
      rw [Function.iterate_succ_apply'] at hv
      exact hv hg.symm
    refine ⟨k+1+1,by omega,hk,fun m hm => hf _ (by omega),L,hL,hC,j,η,hz,ha,hv,?_,
      fun h => hv (iterate_zero (j.comp p) (horizontal q i) hd' h)⟩
    rw [vanishes]
    exact ⟨ha (hf 0 (Nat.zero_le _)),fun r =>
      test_zero hn hq (by rwa [RingHom.ker_comp_of_injective p j.injective]) hz
        ((scalar_slot p s).trans (Ideal.le_radical.trans ha))
        (speed_test (Graded.minor_mem _ _ a.normal) a.low r)⟩

end Gromov.CurvedNonlinear.Characteristic.Flow
end
