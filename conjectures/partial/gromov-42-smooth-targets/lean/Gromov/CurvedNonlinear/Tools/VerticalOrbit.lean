module

public import Gromov.CurvedNonlinear.Tools.AdjointFlow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {ξ : Fin n → K} {F : Symb n q}

variable {α : Type} {A : α → Symb n q} {J : Ideal (Symb n q)}

def drift (F G : Symb n q) : Symb n q :=
  ∑ i, pderiv i G * dx (horizontal q i) F

omit [CharZero K] in
lemma contained (h : J ≤ RingHom.ker (eval₂Hom p ξ))
    (hs : ∀ a, preserves (A a) J) : J ≤ orbit A p ξ := by
  apply into_core h
  intro a G hg
  rw [Mixed.hamiltonian_apply]
  exact hs a _ hg

theorem drift_closed (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    (hm : Contains (orbit A p ξ)) (a : α) (hf : A a ∈ Coisotropic.low n q)
    {G : Symb n q} (hg : G ∈ orbit A p ξ) : drift (A a) G ∈ orbit A p ξ := by
  have hh := invariant A a G hg
  rw [poisson,Finset.sum_sub_distrib] at hh
  have hl : ∑ i, pderiv i (A a) * dx (horizontal q i) G ∈ orbit A p ξ :=
    Ideal.sum_mem _ (fun i _ => (orbit A p ξ).mul_mem_right _ (orbit_speed hn hq ht hz hm a hf i))
  simpa only [sub_sub_cancel,drift] using (orbit A p ξ).sub_mem hl hh

inductive Constraint (A : α → Symb n q) (J : Ideal (Symb n q)) : Symb n q → Prop
  | start {G} (hg : G ∈ J) : Constraint A J G
  | speed (a : α) (hf : A a ∈ Coisotropic.low n q) (i : Fin n) : Constraint A J (pderiv i (A a))
  | bracket (a : α) {G} (h : Constraint A J G) :
      Constraint A J (poisson (horizontal q) (A a) G)
  | transport (a : α) (hf : A a ∈ Coisotropic.low n q) {G} (h : Constraint A J G) :
      Constraint A J (drift (A a) G)

theorem Constraint.vanish (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    (hm : Contains J) (hl : J ≤ RingHom.ker (eval₂Hom p ξ)) (hs : ∀ a, preserves (A a) J)
    {G : Symb n q} (hg : Constraint A J G) : eval₂Hom p ξ G = 0 := by
  have hi := contained hl hs
  have hc : Contains (orbit A p ξ) := fun c d h => hi (hm c d h)
  suffices hh : G ∈ orbit A p ξ from core_le hh
  induction hg with
  | start h => exact hi h
  | speed a hf i => exact orbit_speed hn hq ht hz hc a hf i
  | bracket a _ ih => exact invariant A a _ ih
  | transport a hf _ ih => exact drift_closed hn hq ht hz hc a hf ih

abbrev operators (n q : ℕ) := {F : Symb n q // preserves F (ann n q)}

def tests (n q : ℕ) := Constraint (fun a : operators n q => a.val) (ann n q)

lemma actual (F : Symb n q) (h : F ∈ ann n q) : preserves F (ann n q) :=
  fun _ hg => Graded.involutive h hg

lemma speed_test (h : F ∈ ann n q) (hf : F ∈ Coisotropic.low n q) (i : Fin n) :
    tests n q (pderiv i F) :=
  Constraint.speed (A := fun a : operators n q => a.val) (J := ann n q) ⟨F,actual F h⟩ hf i

theorem test_zero (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    (ha : ann n q ≤ RingHom.ker (eval₂Hom p ξ)) (h : tests n q F) :
    eval₂Hom p ξ F = 0 :=
  Constraint.vanish hn hq ht hz Graded.minor_mem ha (fun a : operators n q => a.property) h

theorem second (hn : 0 < n) (hq : slots n < q)
    (ht : ¬Ambient.Tests (RingHom.ker p)) (hz : ξ ≠ 0)
    (ha : ann n q ≤ RingHom.ker (eval₂Hom p ξ))
    {G : Symb n q} (hf : F ∈ ann n q) (hg : G ∈ ann n q)
    (hF : F ∈ Coisotropic.low n q) (hG : G ∈ Coisotropic.low n q) (i : Fin n) :
    ∑ j, eval₂Hom p ξ (pderiv j (pderiv i G)) * eval₂Hom p ξ (dx (horizontal q j) F) = 0 := by
  have h : tests n q (drift F (pderiv i G)) :=
    Constraint.transport (A := fun a : operators n q => a.val) (J := ann n q) ⟨F,actual F hf⟩ hF (speed_test hg hG i)
  simpa only [drift,map_sum,map_mul] using test_zero hn hq ht hz ha h

end Gromov.CurvedNonlinear.Characteristic.Flow
end
