module

public import Fusion.Transport.AngularAverage
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S} {k θ β e ω p t x y a b r w M C m₀ s₀ : ℝ}

variable {D A E L : ℝ} {f U : ℝ → ℝ}

abbrev Modulation (E : Type) := (E × Pose) → ℝ → ℝ

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {s : Set E₀} {m : Modulation E₀}

def Calibrated (B : FlightBox) (s : Set E₀) (m : Modulation E₀) (C : ℝ) :=
  ∀ (S : Cell) (k θ : ℝ), B.contains S k θ → 0 < S.m → S.m ≤ 1 →
    ∀ i ∈ s, Aperture S C (m (i,pose S k)) ∧
    ∀ j ∈ s, Aperture S (C*dist i j) (m (i,pose S k)-m (j,pose S k))

theorem Aperture.weaken (h : Aperture S L f) (hl : L ≤ C) : Aperture S C f :=
  ⟨h.regular,h.size.trans hl,fun x hx =>
    ⟨(h.bound x hx).1.trans hl,(h.bound x hx).2.trans hl⟩⟩

theorem calibrate (B : FlightBox) (hs : IsCompact s) (hv : Convex ℝ s)
    (hm : ContDiff ℝ 2 (Function.uncurry m)) :
    ∃ C : ℝ, 0 < C ∧ Calibrated B s m C := by
  let f : (E₀ × Pose) × ℝ → ℝ × ℝ := fun z => (m z.1 z.2,deriv (m z.1) z.2)
  have hc : ContDiff ℝ 1 f := (hm.of_le (by decide : (1:WithTop ℕ∞) ≤ 2)).prodMk
    (joint_derivative hm)
  let d := (s ×ˢ poses B) ×ˢ Icc (-B.R) B.R
  have hd : IsCompact d := (hs.prod (poses_compact B)).prod isCompact_Icc
  have hq : Convex ℝ d := (hv.prod (poses_convex B)).prod (convex_Icc _ _)
  obtain ⟨K,hK⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero hq hd
  obtain ⟨A,hA⟩ := hd.bddAbove_image hc.continuous.norm.continuousOn
  let C := max 1 (max A (K:ℝ))
  have h₁ : A ≤ C := le_max_of_le_right (le_max_left _ _)
  have h₂ : (K:ℝ) ≤ C := le_max_of_le_right (le_max_right _ _)
  have hC : 0 < C := lt_max_of_lt_left one_pos
  refine ⟨C,hC,?_⟩
  intro S k θ hb hp hu i hi
  have he (j : E₀) (hj : j ∈ s) (x : ℝ) (hx : x ∈ Source.chartInterval S) :
      ((j,pose S k),x) ∈ d := ⟨⟨hj,pose_mem hb hp hu⟩,chart_range hb hx⟩
  have hr (j : E₀) : ContDiff ℝ 1 (m (j,pose S k)) :=
    (fiber (n := 2) hm _).of_le (by decide)
  refine ⟨⟨hr i,hC.le,?_⟩,?_⟩
  · intro x hx
    have hh := (hA (mem_image_of_mem _ (he i hi x hx))).trans h₁
    simpa only [f,Prod.norm_def,Real.norm_eq_abs,max_le_iff] using hh
  intro j hj
  refine ⟨(hr i).sub (hr j),mul_nonneg hC.le dist_nonneg,?_⟩
  intro x hx
  have hh := hK.dist_le_mul _ (he i hi x hx) _ (he j hj x hx)
  rw [Prod.dist_eq (x := ((i,pose S k),x)),Prod.dist_eq (x := (i,pose S k)),
    dist_self,dist_self,max_eq_left dist_nonneg,max_eq_left dist_nonneg] at hh
  have hz := hh.trans (mul_le_mul_of_nonneg_right h₂ dist_nonneg)
  rw [deriv_sub ((hr i).differentiable one_ne_zero x) ((hr j).differentiable one_ne_zero x)]
  simpa only [f,Prod.dist_eq,Real.dist_eq,max_le_iff,Pi.sub_apply] using hz

theorem calibrate_pair (B : FlightBox) (hs : IsCompact s) (hv : Convex ℝ s)
    {g : Modulation E₀} (hm : ContDiff ℝ 2 (Function.uncurry m))
    (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    ∃ C : ℝ, 0 < C ∧ Calibrated B s m C ∧ Calibrated B s g C := by
  obtain ⟨P,hP,h⟩ := calibrate B hs hv hm
  obtain ⟨Q,_,j⟩ := calibrate B hs hv hg
  have hx {f : Modulation E₀} {r : ℝ} (hf : Calibrated B s f r) (hr : r ≤ max P Q) :
      Calibrated B s f (max P Q) := by
    intro S k θ hb hp hu i hi
    obtain ⟨h₁,h₂⟩ := hf S k θ hb hp hu i hi
    exact ⟨h₁.weaken hr,fun a ha =>
      (h₂ a ha).weaken (mul_le_mul_of_nonneg_right hr dist_nonneg)⟩
  exact ⟨max P Q,lt_max_of_lt_left hP,hx h (le_max_left _ _),hx j (le_max_right _ _)⟩

end Angular

end Fusion.Transport
