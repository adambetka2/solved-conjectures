module

public import Fusion.Transport.CurvedTrace

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Gate Geometry Set

abbrev Parameters := (ℝ × ℝ) × (ℝ × ℝ)

def domain (R Q Θ : ℝ) : Set Parameters :=
  (Icc 0 ((1/2)/(R+Q)) ×ˢ Icc 0 Θ) ×ˢ (Icc (-R) R ×ˢ Icc (-Q) Q)

def cap (R Q ρ : ℝ) : Test := fun z => Gate.cutoff (R*Q) ρ (z.1*z.2)

def testCost (R Q ρ σ : ℝ) (z : Parameters) : ℝ :=
  |perpendicular z.1.1 (test R Q ρ σ z.1.1 z.1.2) z.2.1 z.2.2|

def capCost (R Q ρ : ℝ) (z : Parameters) : ℝ :=
  |perpendicular z.1.1 (cap R Q ρ) z.2.1 z.2.2|

def loadCost (R Q ρ : ℝ) (z : Parameters) : ℝ :=
  max (capCost R Q ρ z)
    (max (testCost R Q ρ 0 z) (max (testCost R Q ρ 1 z) (testCost R Q ρ (-1) z)))

def peakCost (R Q Θ ρ : ℝ) : ℝ := max 0 (sSup (loadCost R Q ρ '' domain R Q Θ))

def occupationCap (R Q Θ : ℝ) : ℝ := (1+Θ*(R^2+Q^2))^2*(R^2+Q^2)/2

def charge (R Q Θ ρ : ℝ) : ℝ := (2*peakCost R Q Θ ρ/ρ)*occupationCap R Q Θ

variable {R Q Θ k θ x y ρ σ : ℝ} {S : Cell}

theorem cap_eq (S : Cell) (ρ : ℝ) : cap S.R S.Q ρ = carriedCut S ρ :=
  funext fun z => (cut_value S ρ z.1 z.2).symm

theorem cap_smooth (R Q ρ : ℝ) : ContDiff ℝ 2 (cap R Q ρ) :=
  (cutoff_smooth _ _).comp (contDiff_fst.mul contDiff_snd)

theorem load_continuous (hr : 0 < R) (hq : 0 < Q) (hρ : 0 < ρ) : Continuous (loadCost R Q ρ) := by
  have ht (σ : ℝ) : Continuous (testCost R Q ρ σ) := by
    have hu : ContDiff ℝ 2 (Function.uncurry (fun z : Parameters => test R Q ρ σ z.1.1 z.1.2)) :=
      fraction_smooth hr hq hρ σ contDiff_fst.fst.fst contDiff_fst.fst.snd
        contDiff_snd.fst contDiff_snd.snd
    exact (perpendicular_continuous hu contDiff_snd.fst contDiff_snd.snd continuous_fst.fst).abs
  have hc : Continuous (capCost R Q ρ) :=
    (perpendicular_continuous (f := fun _ : Parameters => cap R Q ρ)
      ((cap_smooth R Q ρ).comp contDiff_snd) contDiff_snd.fst contDiff_snd.snd continuous_fst.fst).abs
  exact hc.max ((ht 0).max ((ht 1).max (ht (-1))))

theorem peak_bound (hr : 0 < R) (hq : 0 < Q) (hρ : 0 < ρ) (hk : 0 ≤ k)
    (hc : k*(R+Q) ≤ 1/2) (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hx : |x| ≤ R) (hy : |y| ≤ Q) :
    |perpendicular k (cap R Q ρ) x y| ≤ peakCost R Q Θ ρ ∧
    ∀ σ, branch σ → |perpendicular k (test R Q ρ σ k θ) x y| ≤ peakCost R Q Θ ρ := by
  have hb : IsCompact (domain R Q Θ) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hz : ((k,θ),(x,y)) ∈ domain R Q Θ :=
    ⟨⟨⟨hk,(le_div_iff₀ (add_pos hr hq)).mpr hc⟩,hθ,ht⟩,abs_le.mp hx,abs_le.mp hy⟩
  have hu : loadCost R Q ρ ((k,θ),(x,y)) ≤ peakCost R Q Θ ρ :=
    (le_csSup (hb.bddAbove_image (load_continuous hr hq hρ).continuousOn)
      (mem_image_of_mem _ hz)).trans (le_max_right _ _)
  simp only [loadCost,max_le_iff] at hu
  refine ⟨hu.1,fun σ hs => ?_⟩
  rcases hs with rfl | rfl | rfl
  · exact hu.2.2.1
  · exact hu.2.2.2
  · exact hu.2.1

theorem charge_nonnegative (R Q Θ : ℝ) (hρ : 0 < ρ) : 0 ≤ charge R Q Θ ρ := by
  have hp : 0 ≤ peakCost R Q Θ ρ := le_max_left _ _
  unfold charge occupationCap
  positivity

end Island

end Fusion.Transport
