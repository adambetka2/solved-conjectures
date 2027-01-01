module

public import FiniteGLR.PureMode
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.ZMod.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar

abbrev Exterior (k d : ℕ) := (Fin k → ℤ) × (Fin d → ZMod 3)

abbrev Filled (k d : ℕ) := (Fin k → ZMod 3) × (Fin d → ZMod 3)

variable {k d : ℕ}

def filling : Exterior k d →+ Filled k d where
  toFun x := (fun i => (x.1 i : ZMod 3), x.2)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

def meridian (i : Fin k) : Exterior k d := (Pi.single i (3 : ℤ),0)

def signChar : AddChar (Exterior k d) Circle where
  toFun x := (-1 : Circle) ^ (∑ i, x.1 i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [Finset.sum_add_distrib, zpow_add]

def Descends (χ : AddChar (Exterior k d) Circle) : Prop :=
  ∃ ρ : AddChar (Filled k d) Circle, χ = ρ.compAddMonoidHom filling

def Suppressed (χ : AddChar (Exterior k d) Circle) : Prop :=
  ∀ i : Fin k, ¬ Negative (χ (meridian i))

def MeridianCriterion : Prop := ∀ (k d : ℕ) (χ : AddChar (Exterior k d) Circle),
  Suppressed χ ↔ ∃ ρ : AddChar (Filled k d) Circle, χ = signChar * ρ.compAddMonoidHom filling

theorem filling_onto : Function.Surjective (filling : Exterior k d →+ _) := by
  rintro ⟨x,y⟩
  refine ⟨(fun i => (x i).val,y),?_⟩
  ext i <;> simp [filling]

theorem filling_meridian (i : Fin k) : filling (meridian (d := d) i) = 0 := by
  ext j <;> simp [filling, meridian, Pi.single_apply, apply_ite]
  intro _
  decide

theorem sign_meridian (i : Fin k) : signChar (meridian (d := d) i) = -1 := by
  change (-1 : Circle) ^ (∑ j, (Pi.single i (3 : ℤ) : Fin k → ℤ) j) = -1
  simp [Pi.single_apply]
  apply Circle.ext
  simp [Circle.coe_pow]
  norm_num

theorem filling_span {x : Exterior k d} (hx : filling x = 0) :
    ∃ a : Fin k → ℤ, x = ∑ i, a i • meridian i := by
  have he (i : Fin k) : (3 : ℤ) ∣ x.1 i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    exact congrFun (congrArg Prod.fst hx) i
  choose a ha using he
  refine ⟨a,?_⟩
  apply Prod.ext
  · ext i
    simp [Prod.fst_sum, meridian, Finset.sum_apply, Pi.single_apply, ha, mul_comm]
  · have h : x.2 = 0 := congrArg Prod.snd hx
    simp [Prod.snd_sum, meridian, h]

variable {χ : AddChar (Exterior k d) Circle}

theorem trivial_ker (h : ∀ i, χ (meridian i) = 1) {x : Exterior k d} (hx : filling x = 0) :
    χ x = 1 := by
  obtain ⟨a,rfl⟩ := filling_span hx
  suffices ∀ s : Finset (Fin k), χ (∑ i ∈ s, a i • meridian i) = 1 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, AddChar.map_zero_eq_one]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow, h i,
      one_zpow, ih, mul_one]

theorem descends_iff : Descends χ ↔ ∀ i, χ (meridian i) = 1 := by
  constructor
  · rintro ⟨ρ,rfl⟩ i
    change ρ (filling (meridian i)) = _
    rw [filling_meridian, AddChar.map_zero_eq_one]
  · intro h
    choose g hg using (filling_onto (k := k) (d := d))
    have hc (x y : Exterior k d) (he : filling x = filling y) : χ x = χ y := by
      have hh := trivial_ker h (x := x - y) (by rw [map_sub, he, sub_self])
      rwa [AddChar.map_sub_eq_div, div_eq_one] at hh
    let ρ : AddChar (Filled k d) Circle := {
      toFun := fun x => χ (g x)
      map_zero_eq_one' := trivial_ker h (hg 0)
      map_add_eq_mul' := fun x y => (hc _ (g x + g y)
        (by rw [hg, map_add, hg, hg])).trans (χ.map_add_eq_mul _ _) }
    exact ⟨ρ, DFunLike.ext _ _ fun x => hc _ (g (filling x)) (hg _).symm⟩

theorem suppressed_iff : Suppressed χ ↔ ∀ i, χ (meridian i) = -1 := by
  unfold Suppressed
  apply forall_congr'
  intro i
  rw [twist_criterion _ (Circle.norm_coe _), not_not]
  exact ⟨fun h => Circle.ext (by rw [Circle.coe_neg, Circle.coe_one]; exact h),
    fun h => by rw [h, Circle.coe_neg, Circle.coe_one]⟩

theorem meridian_criterion : MeridianCriterion := by
  intro k d χ
  rw [suppressed_iff]
  constructor
  · intro h
    have hh : Descends (χ / signChar) := descends_iff.mpr fun i => by
      rw [AddChar.div_apply', h, sign_meridian, div_self']
    obtain ⟨ρ,hρ⟩ := hh
    exact ⟨ρ, by rw [← hρ, mul_div_cancel]⟩
  · rintro ⟨ρ,rfl⟩ i
    have h : Descends (ρ.compAddMonoidHom (filling (k := k) (d := d))) := ⟨ρ,rfl⟩
    rw [mul_apply, sign_meridian, descends_iff.mp h, mul_one]

theorem descended_negative (h : Descends χ) (i : Fin k) : Negative (χ (meridian i)) := by
  rw [descends_iff.mp h i, Circle.coe_one, twist_criterion _ (norm_one : ‖(1 : ℂ)‖ = 1)]
  norm_num

theorem odd_negative {z : Circle} {m : ℕ} (hm : Odd m) (hz : z ^ m = 1) : Negative z := by
  rw [twist_criterion _ (Circle.norm_coe _)]
  intro h
  have he := congrArg Subtype.val hz
  change (↑(z ^ m) : ℂ) = ↑(1 : Circle) at he
  rw [Circle.coe_pow, Circle.coe_one, h, hm.neg_one_pow] at he
  norm_num at he

end FiniteGLR.Collar
end
