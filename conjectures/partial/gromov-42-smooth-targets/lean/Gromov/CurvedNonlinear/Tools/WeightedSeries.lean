module

public import Gromov.CurvedNonlinear.Tools.SeriesDivision

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open MvPowerSeries
open scoped Classical

variable {ι R F : Type} [CommRing R] [Field F] {w : (ι →₀ ℕ) →+ ℕ} {p : R →+* F} {c : R}

def stretch (w : (ι →₀ ℕ) →+ ℕ) (c : R) (f : MvPowerSeries ι R) : MvPowerSeries ι R :=
  fun n => c ^ w n * coeff n f

def dilation (w : (ι →₀ ℕ) →+ ℕ) (c : R) : MvPowerSeries ι R →+* MvPowerSeries ι R where
  toFun := stretch w c
  map_zero' := by
    ext n
    exact show c ^ w n * coeff n (0 : MvPowerSeries ι R) = _ by simp
  map_one' := by
    ext n
    change c ^ w n * coeff n (1 : MvPowerSeries ι R) = _
    by_cases h : n = 0 <;> simp [h,coeff_one]
  map_add' := by
    intro f g
    ext n
    rw [map_add]
    change c ^ w n * coeff n (f + g) = c ^ w n * coeff n f + c ^ w n * coeff n g
    rw [map_add,mul_add]
  map_mul' := by
    intro f g
    ext n
    rw [coeff_mul]
    change c ^ w n * coeff n (f*g) = _
    rw [coeff_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    change _ = c ^ w b.1 * coeff b.1 f * (c ^ w b.2 * coeff b.2 g)
    rw [← Finset.mem_antidiagonal.mp hb,map_add,pow_add,mul_mul_mul_comm]

lemma coeff_dilation (f : MvPowerSeries ι R) (n) :
    coeff n (dilation w c f) = c ^ w n * coeff n f := rfl

lemma dilation_C (a : R) : dilation w c (C a) = C a := by
  ext n
  by_cases h : n = 0 <;> simp [coeff_dilation,h,coeff_C]

def undoWeight (p : R →+* F) (w : (ι →₀ ℕ) →+ ℕ) (c : R) :
    MvPowerSeries ι R →+* MvPowerSeries ι F :=
  (dilation w (p c)⁻¹).comp (MvPowerSeries.map p)

lemma undo_C (d : R) : undoWeight p w c (C d) = C (p d) := by
  rw [undoWeight,RingHom.comp_apply,map_C,dilation_C]

lemma undo_coeff (f : MvPowerSeries ι R) (n) :
    coeff n (undoWeight p w c f) = (p c)⁻¹ ^ w n * p (coeff n f) := by
  rw [undoWeight,RingHom.comp_apply,coeff_dilation,coeff_map]

lemma undo_dilation (hc : p c ≠ 0) (f : MvPowerSeries ι R) :
    undoWeight p w c (dilation w c f) = MvPowerSeries.map p f := by
  ext n
  rw [undo_coeff,coeff_dilation,coeff_map,map_mul,map_pow,← mul_assoc,← mul_pow,inv_mul_cancel₀ hc,
    one_pow,one_mul]

lemma dilation_mod (hw : ∀ a, a ≠ 0 → 0 < w a) (c : R) (f : MvPowerSeries ι R) :
    ∃ B, dilation w c f = C (constantCoeff f) + C c * B := by
  let B : MvPowerSeries ι R := fun n => if n = 0 then 0 else c^(w n-1) * coeff n f
  refine ⟨B,?_⟩
  ext n
  rw [coeff_dilation,map_add,coeff_C,coeff_C_mul]
  change _ = _ + c * (if n = 0 then 0 else c^(w n-1) * coeff n f)
  by_cases hn : n = 0
  · simp [hn]
  rw [ite_eq_right hn,ite_eq_right hn,zero_add,← mul_assoc,← pow_succ',Nat.sub_add_cancel (hw n hn)]

lemma normalize_weight {a : ι →₀ ℕ} (f : MvPowerSeries ι R)
    (hw : ∀ n, n ≠ a → p (coeff n f) ≠ 0 → w a < w n) (hc : p c ≠ 0)
    (hd : coeff a f ∣ c) (k : ℕ) (hk : w a < k) :
    ∃ (g : MvPowerSeries ι R) (d : R), leading w a g ∧
      C (p c)^k * undoWeight p w c g = C (p d) * MvPowerSeries.map p f := by
  obtain ⟨t,ht⟩ := hd
  let g : MvPowerSeries ι R := fun n =>
    if n = a then 1 else if w a < w n then c^(w n-(w a+1))*t*coeff n f else 0
  have he (n) : coeff n g = if n = a then 1 else if w a < w n then
      c^(w n-(w a+1))*t*coeff n f else 0 := rfl
  refine ⟨g,c^(k-(w a+1))*t,⟨by simp [he],?_⟩,?_⟩
  · intro n hn h
    by_contra hl
    simp [he,hn,hl] at h
  have he' (n) : c^(w a+1) * coeff n g = c^w n * t * coeff n f ∨
      coeff n g = 0 ∧ p (coeff n f) = 0 := by
    by_cases hn : n = a
    · left;rw [hn,he,ite_eq_left rfl,mul_one,pow_succ,mul_assoc,mul_comm t,← ht]
    by_cases hl : w a < w n
    · left
      rw [he,ite_eq_right hn,ite_eq_left hl,← mul_assoc,← mul_assoc,← pow_add,
        Nat.add_sub_of_le hl]
    right
    exact ⟨by simp [he,hn,hl],Classical.byContradiction fun hz => hl (hw _ hn hz)⟩
  ext n
  rw [← map_pow,coeff_C_mul,undo_coeff,coeff_C_mul,coeff_map,map_mul,map_pow]
  rcases he' n with he|⟨he,hz⟩
  · have hh := congrArg p he
    simp only [map_mul,map_pow] at hh
    rw [show (p c)^k = (p c)^(k-(w a+1))*(p c)^(w a+1) by
      rw [← pow_add,Nat.sub_add_cancel hk],mul_assoc,mul_left_comm _ ((p c)⁻¹^_),hh]
    rw [mul_assoc ((p c)^w n),← mul_assoc ((p c)⁻¹^w n),← mul_pow,inv_mul_cancel₀ hc,
      one_pow,one_mul,mul_assoc]
  rw [he,hz,map_zero,mul_zero,mul_zero,mul_zero]

end Gromov.CurvedNonlinear.Characteristic.Simple
end
