module

public import Gromov.CurvedNonlinear.Tools.DifferentialRadius

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Filter
open scoped Classical

variable {A Γ : Type} [CommRing A] [Algebra ℚ A] [LinearOrderedCommGroupWithZero Γ]
    {m : ℕ} {D : Fin m → Derivation ℚ A A} {P Q : Ideal A} {f : A}
    {v : ℕ → Valuation A Γ} {r : ℕ → Γ}

def radiusFilter := Ultrafilter.of (atTop : Filter ℕ)

def compareAt (v : ℕ → Valuation A Γ) (r : ℕ → Γ) (x y : A) :=
  ∃ d : ℕ, ∀ᶠ i in (radiusFilter : Filter ℕ), r i ^ d * v i x ≤ v i y

lemma radius_tail (b : ℕ) : ∀ᶠ i in (radiusFilter : Filter ℕ), b ≤ i :=
  (show (radiusFilter : Filter ℕ) ≤ atTop from Ultrafilter.of_le _)
    (eventually_ge_atTop b)

omit [Algebra ℚ A] in
lemma compare_base {x y : A} (h : ∀ᶠ i in (radiusFilter : Filter ℕ), v i x ≤ v i y) :
    compareAt v r x y := by
  refine ⟨0,?_⟩
  simpa only [pow_zero,one_mul] using h

@[instance_reducible] def radiusRelation (h : ∀ k, Radius D Q P f k (v k) (r k)) : ValuativeRel A where
  vle := compareAt v r
  vle_total x y := by
    have hh := (Ultrafilter.eventually_or (f := radiusFilter)).mp
      (Eventually.of_forall fun i => le_total (v i x) (v i y))
    exact hh.imp compare_base compare_base
  vle_trans := by
    rintro z y x ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨b+a,?_⟩
    filter_upwards [ha,hb] with i hi hj
    rw [pow_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hi zero_le).trans hj
  vle_add := by
    rintro x y z ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b,?_⟩
    filter_upwards [ha,hb] with i hi hj
    have hu := (h i).small.le
    apply (mul_le_mul_of_nonneg_left ((v i).map_add _ _) zero_le).trans
    rcases le_total (v i x) (v i y) with hl|hl
    · rw [max_eq_right hl]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one zero_le hu (le_max_right _ _)) zero_le).trans hj
    rw [max_eq_left hl]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one zero_le hu (le_max_left _ _)) zero_le).trans hi
  mul_vle_mul_left := by
    rintro x y ⟨d,hd⟩ z
    refine ⟨d,?_⟩
    filter_upwards [hd] with i hi
    rw [map_mul,map_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hi zero_le
  vle_mul_cancel := by
    rintro x y z hn ⟨d,hd⟩
    have hh := (Ultrafilter.eventually_or (f := radiusFilter)).mp
      (Eventually.of_forall fun i => le_or_gt (v i z) (v i 0))
    have hz := hh.resolve_left (fun h => hn (compare_base h))
    refine ⟨d,?_⟩
    filter_upwards [hd,hz] with i hi hj
    rw [map_zero] at hj
    rwa [map_mul,map_mul,← mul_assoc,mul_le_mul_iff_left₀ hj] at hi
  not_vle_one_zero := by
    rintro ⟨d,hd⟩
    obtain ⟨i,hi⟩ := hd.exists
    rw [map_one,mul_one,map_zero] at hi
    exact (pow_pos (h i).positive _).not_ge hi
  vle_mul_comm {x y} := by rw [mul_comm x y]; exact compare_base (Eventually.of_forall fun _ => le_rfl)

def differentialValue (D : Fin m → Derivation ℚ A A) (Q P : Ideal A) (f : A)
    (w : Valuation A Γ) :=
  (∀ x, w x ≤ 1) ∧ (∀ x, x ∈ P ↔ w x < 1) ∧
  Q ≤ w.supp ∧ w f ≠ 0 ∧ ∀ i x, w (D i x) ≤ w x

def centerIdeal (w : Valuation A Γ) (hw : ∀ x, w x ≤ 1) : Ideal A where
  carrier := {x | w x < 1}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => (w.map_add x y).trans_lt (max_lt hx hy)
  smul_mem' := fun a x hx => by
    change w (a*x) < 1
    rw [map_mul]
    apply lt_of_le_of_lt _ (show w x < 1 from hx)
    simpa using mul_le_mul_of_nonneg_right (hw a) (zero_le : 0 ≤ w x)

omit [Algebra ℚ A] in
lemma center_prime (w : Valuation A Γ) (hw : ∀ x, w x ≤ 1) :
    (centerIdeal w hw).IsPrime := by
  constructor
  · intro h
    have hh : w 1 < 1 := show (1:A) ∈ centerIdeal w hw from h.symm ▸ Submodule.mem_top
    simp at hh
  intro x y h
  change w x < 1 ∨ w y < 1
  change w (x*y) < 1 at h
  by_contra! hh
  rw [map_mul,le_antisymm (hw _) hh.1,le_antisymm (hw _) hh.2] at h
  simp at h

lemma center_minimal (hm : minimalCenter D Q P f) (w : Valuation A Γ)
    (hw : ∀ x, w x ≤ 1) (he : ∀ x, x ∉ P → w x = 1) (hq : Q ≤ w.supp)
    (hf : w f < 1) (hd : ∀ i x, w (D i x) ≤ w x) :
    ∀ x, x ∈ P ↔ w x < 1 := by
  have hc : centerIdeal w hw ≤ P := by
    intro x hx
    by_contra h
    exact (show w x < 1 from hx).ne (he x h)
  have hl : P ≤ centerIdeal w hw :=
    hm.2 ⟨center_prime _ _,fun i x hx => (hd i x).trans_lt hx,
      fun x hx => ((w.mem_supp_iff x).mp (hq hx)).trans_lt zero_lt_one,hf⟩ hc
  intro x
  exact ⟨fun h => hl h,fun h => hc h⟩

theorem radius_valuation (hQ : Q.IsPrime) (h : Stable D Q)
    (hm : minimalCenter D Q P f) (hf : f ∉ Q) :
    ∃ (Λ : Type) (_ : LinearOrderedCommGroupWithZero Λ) (w : Valuation A Λ),
      differentialValue D Q P f w := by
  obtain ⟨Δ,hΔ,v,r,hv⟩ := radius_family hQ h hm hf
  let _ : ValuativeRel A := radiusRelation hv
  let w := ValuativeRel.valuation A
  have he (x y : A) : compareAt v r x y ↔ w x ≤ w y :=
    Valuation.Compatible.vle_iff_le (v := w) x y
  have hb (x : A) : w x ≤ 1 := by
    rw [← map_one w,← he]
    exact compare_base (Eventually.of_forall fun i => by rw [map_one]; exact (hv i).bounded _)
  have hq : Q ≤ w.supp := by
    intro x hx
    rw [w.mem_supp_iff]
    apply le_antisymm _ zero_le
    rw [← map_zero w,← he]
    exact compare_base (Eventually.of_forall fun i => by
      rw [map_zero,((v i).mem_supp_iff x).mp ((hv i).vanishes hx)])
  have hne : w f ≠ 0 := by
    intro hh
    obtain ⟨d,hd⟩ := (he f 0).mpr (by rw [hh,map_zero])
    obtain ⟨i,hi⟩ := hd.exists
    rw [map_zero] at hi
    exact (mul_pos (pow_pos (hv i).positive _) (lt_of_le_of_ne zero_le
      (hv i).survives.symm)).not_ge hi
  have hd (i x) : w (D i x) ≤ w x := by
    rw [← he]
    exact ⟨1,Eventually.of_forall fun k => by rw [pow_one]; exact (hv k).derivative i x⟩
  refine ⟨_,inferInstance,w,hb,center_minimal hm w hb ?_ hq ?_ hd,hq,hne,hd⟩
  · intro x hx
    apply le_antisymm (hb x)
    rw [← map_one w,← he]
    exact compare_base (Eventually.of_forall fun i => by rw [map_one,(hv i).external x hx])
  by_contra! hh
  rw [← map_one w,← he] at hh
  obtain ⟨d,hd'⟩ := hh
  obtain ⟨i,hi,hl⟩ := (hd'.and (radius_tail d)).exists
  rw [map_one,mul_one] at hi
  have hi' := (hi.trans (hv i).control).trans
    (pow_le_pow_of_le_one zero_le (hv i).small.le (Nat.succ_le_succ hl))
  rw [pow_succ] at hi'
  exact (not_le_of_gt (hv i).small) ((mul_le_mul_iff_right₀ (pow_pos (hv i).positive d)).mp
    (by simpa only [mul_one] using hi'))

end Gromov.CurvedNonlinear.Characteristic.Simple
end
