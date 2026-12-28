module

public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Completion
public import Gromov.CurvedNonlinear.Tools.MonotonePlace
public import Gromov.CurvedNonlinear.Tools.OrderCut

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open scoped Classical NNReal
open UniformSpace

variable {Γ A : Type} [LinearOrderedCommGroupWithZero Γ] [CommRing A] {t x y : Γ}

def cutExp (r : ℝ) : ℝ≥0 := ⟨Real.exp r, (Real.exp_pos _).le⟩

def cutNorm (t x : Γ) : ℝ≥0 := if scaledFinite t x then cutExp (-cutOrder t x) else 0

lemma cutNorm_zero (ht : 0 < t) : cutNorm t 0 = 0 := by
  apply ite_eq_right
  rintro ⟨k,hk⟩
  exact (pow_pos ht k).not_ge hk

lemma cutNorm_one (ht : 0 < t) (ht' : t < 1) : cutNorm t 1 = 1 := by
  have hh : scaledFinite t 1 := ⟨0,by simp⟩
  have he : cutOrder t 1 = 0 := by
    have hu := cut_le ht ht' (le_refl 1) (m := 0) (n := 1) (by decide) (by simp)
    have hl := le_cut ht ht' hh (m := 0) (n := 1) (by decide) (by simp)
    simpa using le_antisymm hu hl
  simp only [cutNorm,ite_eq_left hh,he,neg_zero]
  exact NNReal.eq Real.exp_zero

lemma cutNorm_small (ht : 0 < t) (ht' : t < 1) :
    0 < cutNorm t t ∧ cutNorm t t < 1 := by
  have hh : scaledFinite t t := ⟨1,by simp⟩
  have hl := le_cut ht ht' hh (m := 1) (n := 1) (by decide) (by simp)
  have he : 0 < cutOrder t t := by simp at hl; exact zero_lt_one.trans_le hl
  rw [cutNorm,ite_eq_left hh]
  exact ⟨NNReal.coe_pos.mp (Real.exp_pos _),
    NNReal.coe_lt_coe.mp (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he))⟩

lemma cutNorm_mul (ht : 0 < t) (ht' : t < 1) (hx : x ≤ 1) (hy : y ≤ 1) :
    cutNorm t (x*y) = cutNorm t x * cutNorm t y := by
  by_cases hf : scaledFinite t x
  · by_cases hg : scaledFinite t y
    · simp only [cutNorm,ite_eq_left hf,ite_eq_left hg,ite_eq_left (hf.mul hg)]
      apply NNReal.eq
      exact show Real.exp (-cutOrder t (x*y)) =
        Real.exp (-cutOrder t x) * Real.exp (-cutOrder t y) by
        rw [cut_product ht ht' hx hy hf hg,neg_add,Real.exp_add]
    have hn : ¬scaledFinite t (x*y) :=
      fun h => hg (h.mono (mul_le_of_le_one_left zero_le hx))
    simp [cutNorm,hg,hn]
  have hn : ¬scaledFinite t (x*y) :=
    fun h => hf (h.mono (mul_le_of_le_one_right zero_le hy))
  simp [cutNorm,hf,hn]

lemma cutNorm_mono (ht : 0 < t) (ht' : t < 1) (hy : y ≤ 1) (hl : x ≤ y) :
    cutNorm t x ≤ cutNorm t y := by
  by_cases hf : scaledFinite t x
  · simp only [cutNorm,ite_eq_left hf,ite_eq_left (hf.mono hl)]
    exact NNReal.coe_le_coe.mp (Real.exp_le_exp.mpr (neg_le_neg (cut_mono ht ht' hy hf hl)))
  simp [cutNorm,hf]

def realValue (v : Valuation A Γ) (hv : ∀ a, v a ≤ 1) (ht : 0 < t) (ht' : t < 1) :
    Valuation A ℝ≥0 where
  toFun x := cutNorm t (v x)
  map_zero' := by rw [map_zero,cutNorm_zero ht]
  map_one' := by rw [map_one,cutNorm_one ht ht']
  map_mul' := by intro x y;rw [map_mul,cutNorm_mul ht ht' (hv x) (hv y)]
  map_add_le_max' := by
    intro x y
    rcases le_total (v x) (v y) with h|h
    · exact le_max_of_le_right (cutNorm_mono ht ht' (hv y) ((v.map_add _ _).trans (max_le h le_rfl)))
    exact le_max_of_le_left (cutNorm_mono ht ht' (hv x) ((v.map_add _ _).trans (max_le le_rfl h)))

lemma valuation_field (w : Valuation A ℝ≥0) :
    ∃ (K : Type) (_ : NormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (p : A →+* K), ∀ x, ‖p x‖ = w x := by
  obtain ⟨L,hL,q,v,_,_,hv⟩ := valued_fraction w
  have he (x y) : (v (x+y):ℝ) ≤ max (v x : ℝ) (v y : ℝ) := by
    rw [← NNReal.coe_max,NNReal.coe_le_coe];exact v.map_add _ _
  let f : AbsoluteValue L ℝ :=
    { toFun := fun x => v x
      nonneg' := fun x => (v x).val_nonneg
      eq_zero' := by intro x;rw [NNReal.coe_eq_zero,v.zero_iff]
      map_mul' := by intro x y;rw [map_mul,NNReal.coe_mul]
      add_le' := fun x y => (he x y).trans
        (max_le_add_of_nonneg (v x).val_nonneg (v y).val_nonneg) }
  let _ := f.toNormedField
  have : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mpr he
  have : IsUltrametricDist (Completion L) := by
    apply IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mpr
    intro x y
    refine Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro a b
    simpa only [← Completion.coe_add,Completion.norm_coe] using
      IsUltrametricDist.norm_add_le_max a b
  refine ⟨Completion L,inferInstance,inferInstance,inferInstance,
    Completion.coeRingHom.comp q,fun x => ?_⟩
  change ‖(q x : Completion L)‖ = _
  rw [Completion.norm_coe]
  exact congrArg (fun r : ℝ≥0 => (r:ℝ)) (hv x)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
