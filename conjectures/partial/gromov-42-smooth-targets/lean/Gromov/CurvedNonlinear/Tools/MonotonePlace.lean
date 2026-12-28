module

public import Gromov.CurvedNonlinear.Tools.LimitValuation
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Valuation.Quotient

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open IsLocalRing
open scoped nonZeroDivisors

variable {A K Γ : Type} [CommRing A] [Algebra ℚ A] [Field K] [CharZero K]
    [LinearOrderedCommGroupWithZero Γ] {m : ℕ} {D : Fin m → Derivation ℚ A A}
    {P Q : Ideal A} {f : A} {w : Valuation A Γ} {p : A →+* K}
    {E : Fin m → Derivation ℚ K K} {v : Valuation K Γ}

omit [Algebra ℚ A] in
lemma valued_fraction (w : Valuation A Γ) :
    ∃ (L : Type) (_ : Field L) (u : A →+* L) (v : Valuation L Γ),
      RingHom.ker u = w.supp ∧ Slice.Fractions u ∧ ∀ x, v (u x) = w x := by
  let B := A ⧸ w.supp
  let L := FractionRing B
  let u := (algebraMap B L).comp (Ideal.Quotient.mk w.supp)
  let t : Valuation B Γ := w.onQuot le_rfl
  have ht : B⁰ ≤ t.supp.primeCompl := by
    intro x hx
    change x ∉ (w.onQuot le_rfl).supp
    rw [w.supp_quot_supp]
    exact nonZeroDivisors.ne_zero hx
  let v := t.extendToLocalization ht L
  have he (x : A) : v (u x) = w x := by
    rw [show v = _ from rfl,RingHom.comp_apply,Valuation.extendToLocalization_apply_map_apply]
    rfl
  refine ⟨L,inferInstance,u,v,?_,?_,he⟩
  · ext x
    rw [RingHom.mem_ker,w.mem_supp_iff,← he,v.zero_iff]
  intro x
  obtain ⟨a,d,hd,rfl⟩ := IsFractionRing.div_surjective B x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective d
  have hn : v (u d) ≠ 0 := by
    rw [he]
    exact ht hd
  have hn' := v.ne_zero_iff.mp hn
  exact ⟨d,a,hn',(mul_div_cancel₀ _ hn').symm⟩

lemma monotone_fraction (hf : Slice.Fractions p)
    (hu : ∀ i x, E i (p x) = p (D i x))
    (hd : ∀ i x, v (p (D i x)) ≤ v (p x)) (i : Fin m) (x : K) :
    v (E i x) ≤ v x := by
  obtain ⟨a,b,ha,hb⟩ := hf x
  have he := congrArg (E i) hb
  rw [hu,Derivation.leibniz,hu,smul_eq_mul,smul_eq_mul] at he
  apply (mul_le_mul_iff_right₀ (v.pos_iff.mpr ha)).mp
  rw [← map_mul,eq_sub_of_add_eq he.symm]
  apply (v.map_sub _ _).trans
  apply max_le
  · exact (hd i b).trans (by rw [hb,map_mul])
  rw [map_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hd i a) zero_le

def place (D : Fin m → Derivation ℚ A A) (Q P : Ideal A) (f : A)
    (p : A →+* K) (E : Fin m → Derivation ℚ K K) (V : ValuationSubring K) :=
  Q ≤ RingHom.ker p ∧ p f ≠ 0 ∧ Slice.Fractions p ∧
  (∀ i x, E i (p x) = p (D i x)) ∧ (∀ i x, V.valuation (E i x) ≤ V.valuation x) ∧
  (∀ x, p x ∈ V) ∧ ∀ x, x ∈ P ↔ V.valuation (p x) < 1

theorem monotone_place (hQ : Q.IsPrime) (h : Stable D Q)
    (hm : minimalCenter D Q P f) (hf : f ∉ Q) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (u : A →+* L)
      (T : Fin m → Derivation ℚ L L) (V : ValuationSubring L), place D Q P f u T V := by
  obtain ⟨Δ,hΔ,w,hb,hc,hq,hn,hd⟩ := radius_valuation hQ h hm hf
  obtain ⟨L,hL,u,v,hu,hl,he⟩ := valued_fraction w
  have : CharZero L := (RingHom.charZero_iff
    (u.comp (algebraMap ℚ A)).injective).mp inferInstance
  have hh (i : Fin m) (x : A) (hx : u x = 0) : u (D i x) = 0 := by
    rw [← v.zero_iff,he]
    apply le_antisymm _ zero_le
    exact (hd i x).trans (by rw [← he,hx,map_zero])
  choose T hT using fun i => Conormal.extend (D i) (hh i)
  have heq := v.isEquiv_valuation_valuationSubring
  refine ⟨L,hL,this,u,T,v.valuationSubring,hu.symm ▸ hq,?_,hl,hT,?_,?_,?_⟩
  · intro h
    apply hn
    rw [← he,h,map_zero]
  · intro i x
    exact (heq _ _).mp (monotone_fraction hl hT (fun i a => by rw [he,he]; exact hd i a) i x)
  · intro x
    rw [Valuation.mem_valuationSubring_iff,he]
    exact hb x
  intro x
  rw [hc,← he,← map_one v,heq.lt_iff_lt,map_one]

lemma lift_stable (hp : ∀ i x, E i (p x) = p (D i x)) : Stable D (RingHom.ker p) := by
  intro i x hx
  change p _ = 0
  rw [← hp,RingHom.mem_ker.mp hx,map_zero]

end Gromov.CurvedNonlinear.Characteristic.Simple
end
