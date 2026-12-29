module

public import Fusion.Transport.Variation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest

variable {S : Cell} {F : Flux S} {k θ : ℝ} {v : Flow S}

namespace Marks

def uniform (S : Cell) (t : ℝ) : Marks S :=
  ((ContinuousMap.const _ t, ContinuousMap.const _ t),
   (ContinuousMap.const _ t, ContinuousMap.const _ t))

def restrict (S : Cell) {u : Test} (hu : Continuous u) : Marks S :=
  ((⟨fun y => u (S.R,y), hu.comp (continuous_const.prodMk continuous_subtypeVal)⟩,
    ⟨fun y => u (-S.R,y), hu.comp (continuous_const.prodMk continuous_subtypeVal)⟩),
   (⟨fun x => u (x,S.Q), hu.comp (continuous_subtypeVal.prodMk continuous_const)⟩,
    ⟨fun x => u (x,-S.Q), hu.comp (continuous_subtypeVal.prodMk continuous_const)⟩))

theorem below (f : Marks S) : uniform S (-‖f‖) ≤ f := by
  have he {r : ℝ} (g : Side r) (hg : ‖g‖ ≤ ‖f‖) (x : Segment r) : -‖f‖ ≤ g x :=
    (abs_le.mp (by simpa only [Real.norm_eq_abs] using (g.norm_coe_le_norm x).trans hg)).1
  exact ⟨⟨he _ ((norm_fst_le f.1).trans (norm_fst_le f)),
    he _ ((norm_snd_le f.1).trans (norm_fst_le f))⟩,
    ⟨he _ ((norm_fst_le f.2).trans (norm_snd_le f)),
    he _ ((norm_snd_le f.2).trans (norm_snd_le f))⟩⟩

theorem exp_mono {f g : Marks S} (h : f ≤ g) : f.exponential ≤ g.exponential :=
  ⟨⟨fun y => Real.exp_le_exp.mpr (h.1.1 y), fun y => Real.exp_le_exp.mpr (h.1.2 y)⟩,
   ⟨fun x => Real.exp_le_exp.mpr (h.2.1 x), fun x => Real.exp_le_exp.mpr (h.2.2 x)⟩⟩

end Marks

namespace Flux

theorem score_const (hs : F.movingSteady k θ v) (t : ℝ) :
    F.score (Marks.uniform S t) = t := F.moving_const hs t

theorem score_restrict (F : Flux S) {u : Test} (hu : Continuous u) :
    F.score (Marks.restrict S hu) = F.output u := rfl

theorem score_scale (F : Flux S) (a : ℝ) (f : Marks S) :
    F.score (a • f) = a*F.score f := by
  simp only [score, read, Prod.smul_fst, Prod.smul_snd, smul_apply, smul_eq_mul,
    integral_const_mul, mul_add]

theorem side_int {r : ℝ} (f : Side r) (μ : FiniteMeasure (Segment r)) :
    Integrable f (μ : Measure (Segment r)) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem score_add (F : Flux S) (f g : Marks S) :
    F.score (f+g) = F.score f+F.score g := by
  simp only [score,read,Prod.fst_add,Prod.snd_add,add_apply,
    integral_add (side_int _ _) (side_int _ _)]
  ring

theorem score_mono (F : Flux S) {f g : Marks S} (h : f ≤ g) :
    F.score f ≤ F.score g :=
  add_le_add (add_le_add (add_le_add
    (integral_mono (side_int _ _) (side_int _ _) h.1.1)
    (integral_mono (side_int _ _) (side_int _ _) h.1.2))
    (integral_mono (side_int _ _) (side_int _ _) h.2.1))
    (integral_mono (side_int _ _) (side_int _ _) h.2.2)

end Flux

end Fusion.Transport
