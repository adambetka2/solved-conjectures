module

public import Conway99.Statement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

namespace Conway99

section ShiftForm

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
theorem pow_back {G : SimpleGraph V} {p : ℕ} (σ : SimpleGraph.Aut G) (hσ : σ ^ p = 1)
    (hp : 0 < p) (k : ℕ) (x y : V) (h : (σ ^ k) x = y) : (σ ^ (k * (p - 1))) y = x := by
  subst h
  have hmul : σ ^ (k * (p - 1)) * σ ^ k = 1 := by
    rw [← pow_add]
    have : k * (p - 1) + k = p * k := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp
      ring
    rw [this, pow_mul, hσ, one_pow]
  have h := congrArg (fun τ : SimpleGraph.Aut G => τ x) hmul
  simpa [SimpleGraph.Aut.mul_apply] using h

def orbitSetoid {G : SimpleGraph V} {p : ℕ} (σ : SimpleGraph.Aut G) (hσ : σ ^ p = 1)
    (hp : 0 < p) : Setoid V where
  r v w := ∃ j : ℕ, (σ ^ j) v = w
  iseqv := by
    refine ⟨fun v => ⟨0, rfl⟩, ?_, ?_⟩
    · rintro v w ⟨j, h⟩
      exact ⟨j * (p - 1), pow_back σ hσ hp j v w h⟩
    · rintro u v w ⟨j, rfl⟩ ⟨k, rfl⟩
      exact ⟨k + j, by rw [pow_add, SimpleGraph.Aut.mul_apply]⟩

omit [DecidableEq V] in
theorem exists_shift_equiv {G : SimpleGraph V} {p : ℕ} [NeZero p] (σ : SimpleGraph.Aut G)
    (hσ : σ ^ p = 1) (hfree : ∀ j : ℕ, 0 < j → j < p → ∀ v, (σ ^ j) v ≠ v) :
    ∃ (n : ℕ) (Ψ : Fin n × ZMod p ≃ V),
      ∀ (a : Fin n) (j c : ZMod p), (σ ^ c.val) (Ψ (a, j)) = Ψ (a, j + c) := by
  classical
  have hpos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let s := orbitSetoid σ hσ hpos
  have hmod : ∀ m : ℕ, σ ^ m = σ ^ (m % p) := fun m => pow_eq_pow_mod m hσ
  let ψ : Quotient s × ZMod p → V := fun x => (σ ^ x.2.val) (Quotient.out x.1)
  have hshift : ∀ (ω : Quotient s) (j c : ZMod p), (σ ^ c.val) (ψ (ω, j)) = ψ (ω, j + c) := by
    intro ω j c
    change (σ ^ c.val) ((σ ^ j.val) (Quotient.out ω)) = (σ ^ (j + c).val) (Quotient.out ω)
    rw [← SimpleGraph.Aut.mul_apply, ← pow_add, ZMod.val_add, ← hmod, add_comm]
  have hback := pow_back σ hσ hpos
  have hinj : Function.Injective ψ := by
    rintro ⟨ω, j⟩ ⟨ω', j'⟩ h
    change (σ ^ j.val) (Quotient.out ω) = (σ ^ j'.val) (Quotient.out ω') at h
    have hrel : s.r (Quotient.out ω) (Quotient.out ω') := by
      refine ⟨j'.val * (p - 1) + j.val, ?_⟩
      rw [pow_add, SimpleGraph.Aut.mul_apply, h]
      exact hback _ _ _ rfl
    have hω : ω = ω' := by
      have := Quotient.sound hrel
      simpa using this
    subst hω
    have hval : j.val = j'.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have hj' := ZMod.val_lt j'
        apply hfree (j'.val - j.val) (by omega) (by omega) (Quotient.out ω)
        apply (σ ^ j.val).injective
        rw [← SimpleGraph.Aut.mul_apply, ← pow_add]
        have : j.val + (j'.val - j.val) = j'.val := by omega
        rw [this]
        exact h.symm
      · have hj := ZMod.val_lt j
        apply hfree (j.val - j'.val) (by omega) (by omega) (Quotient.out ω)
        apply (σ ^ j'.val).injective
        rw [← SimpleGraph.Aut.mul_apply, ← pow_add]
        have : j'.val + (j.val - j'.val) = j.val := by omega
        rw [this]
        exact h
    have hjj : j = j' := ZMod.val_injective p hval
    rw [hjj]
  have hsurj : Function.Surjective ψ := by
    intro v
    obtain ⟨k, hk⟩ : s.r (Quotient.out (Quotient.mk s v)) v := Quotient.mk_out v
    refine ⟨(Quotient.mk s v, (k : ZMod p)), ?_⟩
    change (σ ^ (k : ZMod p).val) (Quotient.out (Quotient.mk s v)) = v
    rw [ZMod.val_natCast, ← hmod]
    exact hk
  have : Fintype (Quotient s) := Fintype.ofFinite _
  let e₁ : Quotient s × ZMod p ≃ V := Equiv.ofBijective ψ ⟨hinj, hsurj⟩
  let e₂ : Fin (Fintype.card (Quotient s)) × ZMod p ≃ Quotient s × ZMod p :=
    Equiv.prodCongr (Fintype.equivFin (Quotient s)).symm (Equiv.refl _)
  refine ⟨Fintype.card (Quotient s), e₂.trans e₁, ?_⟩
  intro a j c
  exact hshift _ j c

end ShiftForm

end Conway99
