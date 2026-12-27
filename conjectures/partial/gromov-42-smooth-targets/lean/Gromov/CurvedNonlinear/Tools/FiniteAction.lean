module

public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

set_option autoImplicit false

namespace Gromov.Differential.FiniteAction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I : Ideal R} {N W : Submodule R M}

theorem finite_part (hw : W.FG) (hl : W ≤ I • N) :
    ∃ T : Ideal R, T.FG ∧ T ≤ I ∧ W ≤ T • N := by
  induction W,hw using Submodule.fg_induction with
  | singleton x =>
    rw [Submodule.span_singleton_le_iff_mem] at hl
    simp only [Submodule.span_singleton_le_iff_mem]
    refine Submodule.smul_induction_on hl ?_ ?_
    · intro a ha v hv
      exact ⟨Submodule.span R {a},Submodule.fg_span_singleton _,
        by rw [Submodule.span_singleton_le_iff_mem]; exact ha,Submodule.smul_mem_smul
          (Submodule.subset_span (Set.mem_singleton _)) hv⟩
    · intro x y hx hy
      obtain ⟨A,hA,hA',ha⟩ := hx
      obtain ⟨B,hB,hB',hb⟩ := hy
      exact ⟨A ⊔ B,Submodule.FG.sup hA hB,sup_le hA' hB',Submodule.add_mem _
        (Submodule.smul_mono_left le_sup_left ha) (Submodule.smul_mono_left le_sup_right hb)⟩
  | sup A B _ _ ih jh =>
    obtain ⟨U,hU,hU',ha⟩ := ih (le_sup_left.trans hl)
    obtain ⟨V,hV,hV',hb⟩ := jh (le_sup_right.trans hl)
    exact ⟨U ⊔ V,Submodule.FG.sup hU hV,sup_le hU' hV',sup_le (ha.trans (Submodule.smul_mono_left le_sup_left))
      (hb.trans (Submodule.smul_mono_left le_sup_right))⟩

theorem finite_powers (h : (I • N).FG) :
    ∃ T : Ideal R, T.FG ∧ T ≤ I ∧ ∀ k : ℕ, I ^ k • N = T ^ k • N := by
  obtain ⟨T,ht,hl,he⟩ := finite_part h le_rfl
  have ee := le_antisymm he (Submodule.smul_mono_left hl)
  refine ⟨T,ht,hl,fun k => ?_⟩
  induction k with
  | zero => rw [pow_zero,pow_zero]
  | succ k ih =>
    rw [pow_succ',mul_smul,ih,smul_comm I,ee,← mul_smul,← pow_succ]

theorem finite_layers (h : (I • N).FG) (hn : N.FG) (k : ℕ) : (I ^ k • N).FG := by
  obtain ⟨T,ht,_,he⟩ := finite_powers h
  rw [he]
  exact Submodule.FG.smul (Ideal.FG.pow ht) hn

theorem nilpotence (h : (I • (⊤ : Submodule R M)).FG) {A : Ideal R}
    (hi : I ≤ A.radical) (ha : A ≤ Module.annihilator R M) :
    ∃ k : ℕ, I ^ k ≤ Module.annihilator R M := by
  obtain ⟨T,ht,hl,he⟩ := finite_powers h
  obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (hl.trans hi) ht
  refine ⟨k,fun r hr => Module.mem_annihilator.mpr fun x => ?_⟩
  have hx : r • x ∈ T ^ k • (⊤ : Submodule R M) := by
    rw [← he]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha' y _
    exact Module.mem_annihilator.mp (ha (hk ha')) y
  · intro x y hx hy
    rw [hx,hy,zero_add]

end Gromov.Differential.FiniteAction
