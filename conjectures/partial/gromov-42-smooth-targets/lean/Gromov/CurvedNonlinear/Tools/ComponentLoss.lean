module

public import Gromov.CurvedNonlinear.Tools.SymbolVariation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier

variable {n q : ℕ} {P : Ideal (Pol n q)} {J : Ideal (Symb n q)}

abbrev symbolModule (n q : ℕ) := Graded.Vec n q ⧸ Graded.leading n q

theorem finite_component (hL : J ∈ (ann n q).minimalPrimes)
    (hf : finiteActionAt J (symbolModule n q)) : Coisotropic.Involutive J := by
  have hh : J ∈ (Module.annihilator (Symb n q) (symbolModule n q)).minimalPrimes := by
    unfold symbolModule
    rw [symbol_annihilator]
    exact hL
  have : Module.Finite (Symb n q) (symbolModule n q) :=
    Module.Finite.of_surjective (Submodule.mkQ (Graded.leading n q)) (Submodule.mkQ_surjective _)
  intro x hx y hy
  rw [← starDataS_bracket]
  exact finite_action_gabber _ (symbolDeformation n q) hh hf x hx y hy

variable {L : Ideal (Symb n q)}

theorem component_loss (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) (hJ : J ∈ directions P)
    (hL : L ∈ (ann n q).minimalPrimes) (hl : L ≤ J)
    (hf : finiteActionAt L (symbolModule n q)) :
    baseIdeal L < P ∧ ¬Bounded (baseIdeal L) ∧ Loss (baseIdeal L) P ∧ InfiniteLoss (baseIdeal L) P := by
  have hu := Extension.size hn hq
  have hm : Contains L := fun c d hc => hL.1.2 (minor_mem c d hc)
  have he : baseIdeal L ≤ P := (Ideal.comap_mono (f := C) hl).trans hJ.2.2.1.le
  obtain ⟨i,hi⟩ := hJ.2.2.2
  have hb := unbounded hq hu hL.1.1 (finite_component hL hf) hm ⟨i,fun h => hi (hl h)⟩
    (restricts_of hn hq hu hp ht hm he)
  have ht' := no_test_bound P ht
  refine ⟨lt_of_le_of_ne he (fun h => hb (h.symm ▸ ht')),hb,loss ht' he hb,?_⟩
  obtain ⟨K,hK,p,hp',_⟩ := fraction_at (baseIdeal L) (hL.1.1.comap _)
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  exact ⟨K,hK,this,p,hp',fun E => sequence E hp ht' (hp'.le.trans he) (by rwa [hp'])⟩

theorem component_alternative (hn : 0 < n) (hq : slots n < q) (hp : P.IsPrime)
    (ht : ¬Ambient.Tests P) (hJ : J ∈ directions P)
    (hL : L ∈ (ann n q).minimalPrimes) (hl : L ≤ J) :
    ¬finiteActionAt L (symbolModule n q) ∨
    (baseIdeal L < P ∧ ¬Bounded (baseIdeal L) ∧ Loss (baseIdeal L) P ∧ InfiniteLoss (baseIdeal L) P) :=
  by
    by_cases h : finiteActionAt L (symbolModule n q)
    · exact .inr (component_loss hn hq hp ht hJ hL hl h)
    exact .inl h

end Gromov.CurvedNonlinear.Characteristic
end
