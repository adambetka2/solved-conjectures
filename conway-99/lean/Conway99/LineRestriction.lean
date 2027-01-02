module

public import Conway99.LineKernel

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module Finset TriangleForest

variable {V W α : Type*} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {v : V → W} {Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)}
  {L : α → Submodule ℚ W} {Γ : _root_.SimpleGraph α}

def lineVanishing (Q : Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ)) (T : Submodule ℚ W) :
    Submodule ℚ (W →ₗ[ℚ] W →ₗ[ℚ] ℚ) where
  carrier := {B | B ∈ Q ∧ ∀ x ∈ T, ∀ y ∈ T, B x y = 0}
  zero_mem' := ⟨Q.zero_mem,by simp⟩
  add_mem' := fun a b => ⟨Q.add_mem a.1 b.1,fun x m y n => by
    rw [LinearMap.add_apply,LinearMap.add_apply,a.2 x m y n,b.2 x m y n,add_zero]⟩
  smul_mem' := fun c _ a => ⟨Q.smul_mem c a.1,fun x m y n => by
    rw [LinearMap.smul_apply,LinearMap.smul_apply,a.2 x m y n,smul_zero]⟩

omit [Module.Finite ℚ W] in
lemma line_vanish_mem (T : Submodule ℚ W) (B : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) :
    B ∈ lineVanishing Q T ↔ B ∈ Q ∧ ∀ x ∈ T, ∀ y ∈ T, B x y = 0 := Iff.rfl

lemma line_radical_zero (hd : finrank ℚ W = 7)
    (rad : ∀ B ∈ Q, B ≠ 0 → finrank ℚ (LinearMap.ker B) + 4 ≤ finrank ℚ W)
    {C D : Submodule ℚ W} (dc : 5 ≤ finrank ℚ C) (dd : 6 ≤ finrank ℚ D)
    {B : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} (m : B ∈ Q) (z : ∀ x ∈ C, ∀ y ∈ D, B x y = 0) : B = 0 := by
  by_contra n
  have r := rad B m n
  have l : C.map B ≤ D.dualAnnihilator := by
    rintro _ ⟨x,h,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (z x h)
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq D
  have b := restrict_rank C B
  have p := (Submodule.finrank_mono l).trans (show finrank ℚ D.dualAnnihilator ≤ 1 by rw [hd] at a; omega)
  have u := Submodule.finrank_mono (show C ⊓ LinearMap.ker B ≤ LinearMap.ker B from inf_le_right)
  omega

lemma line_vanish_inj (s : LineSpace v Q) (hd : finrank ℚ W = 7)
    (rad : ∀ B ∈ Q, B ≠ 0 → finrank ℚ (LinearMap.ker B) + 4 ≤ finrank ℚ W)
    (T : Submodule ℚ W) (dt : finrank ℚ T = 5) (x : W) (nx : x ∉ T)
    (B : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (m : B ∈ lineVanishing Q T)
    (z : ∀ y ∈ T, B x y = 0) : B = 0 := by
  refine line_radical_zero hd rad dt.ge (D := T ⊔ Submodule.span ℚ {x})
    (by rw [Submodule.finrank_sup_span_singleton nx,dt]) m.1 fun y hy =>
      show T ⊔ Submodule.span ℚ {x} ≤ LinearMap.ker (B y) from
        sup_le (m.2 y hy) ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  exact (s.symm B m.1 y x).trans (z y hy)

lemma line_vanish_six (hd : finrank ℚ W = 7)
    (rad : ∀ B ∈ Q, B ≠ 0 → finrank ℚ (LinearMap.ker B) + 4 ≤ finrank ℚ W)
    (T : Submodule ℚ W) (dt : finrank ℚ T = 6) : finrank ℚ (lineVanishing Q T) = 0 := by
  refine Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr fun B m => ?_)
  exact line_radical_zero hd rad (le_trans (by decide : 5 ≤ 6) dt.ge) dt.ge m.1 m.2

end Conway99.Correspondence
