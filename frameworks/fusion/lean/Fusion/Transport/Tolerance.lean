module

public import Fusion.Transport.Thickness
public import Mathlib.Topology.Order.Monotone

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

def cutoff (f : ℝ → ℝ) (cap τ : ℝ) : ℝ :=
  sSup {z ∈ Set.Icc 0 cap | f z ≤ τ}

def radius (p : ℕ) (a R b cap τ : ℝ) : ℝ :=
  cutoff (fun d => |imbalance p a R b d|) cap τ

def thickRadius (p : ℕ) (a R b w cap τ : ℝ) : ℝ :=
  cutoff (fun d => |thick p a R b w d|) cap τ

def scaled (w : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  |z| / max w |z| * f (max w |z|)

def encloses (f : ℝ → ℝ) (C K cap τ r : ℝ) : Prop :=
  cutoff (fun z => K * f z) cap τ ≤ r ∧ r ≤ cutoff (fun z => f z / C) cap τ

def ToleranceTarget : Prop :=
  ∀ (a R b cap τ : ℝ), 0 < a → 0 < R → 0 < b → 0 ≤ cap → 0 ≤ τ →
    (∀ p : ℕ, radius p a R b cap τ ∈ Set.Icc 0 cap ∧
      ∀ d : ℝ, |d| ≤ cap → (|imbalance p a R b d| ≤ τ ↔ |d| ≤ radius p a R b cap τ)) ∧
    radius 2 a R b cap τ ≤ radius 1 a R b cap τ ∧
    encloses (transverse a R b) 2 2 cap τ (radius 1 a R b cap τ) ∧
    encloses (grazing a R b) 4 3 cap τ (radius 2 a R b cap τ) ∧
    ∀ w : ℝ, 0 < w →
      (∀ p : ℕ, thickRadius p a R b w cap τ ∈ Set.Icc 0 cap ∧
        ∀ d : ℝ, |d| ≤ cap → (|thick p a R b w d| ≤ τ ↔ |d| ≤ thickRadius p a R b w cap τ)) ∧
      thickRadius 2 a R b w cap τ ≤ thickRadius 1 a R b w cap τ ∧
      encloses (scaled w (transverse a R b)) 4 4 cap τ (thickRadius 1 a R b w cap τ) ∧
      encloses (scaled w (grazing a R b)) 8 9 cap τ (thickRadius 2 a R b w cap τ)

variable {p : ℕ} {a R b w d cap τ : ℝ}

private theorem inverse_profile {f : ℝ → ℝ} (hc : 0 ≤ cap) (hτ : 0 ≤ τ)
    (hf : Continuous f) (hf₀ : f 0 = 0)
    (hm : ∀ {d e : ℝ}, |d| ≤ |e| → f d ≤ f e) :
    cutoff f cap τ ∈ Set.Icc 0 cap ∧
    ∀ d : ℝ, |d| ≤ cap → (f d ≤ τ ↔ |d| ≤ cutoff f cap τ) := by
  let S := {z ∈ Set.Icc 0 cap | f z ≤ τ}
  have hclosed : IsClosed S := isClosed_Icc.inter (isClosed_le hf continuous_const)
  have he : S.Nonempty := ⟨0, ⟨le_rfl, hc⟩, hf₀.le.trans hτ⟩
  have hb : BddAbove S := ⟨cap, fun _ hz => hz.1.2⟩
  have hs : cutoff f cap τ ∈ S := hclosed.csSup_mem he hb
  refine ⟨hs.1, fun d hd => ⟨fun h => le_csSup hb ?_, fun h => ?_⟩⟩
  · exact ⟨⟨abs_nonneg d, hd⟩, (hm (abs_abs d).le).trans h⟩
  · exact (hm (h.trans (le_abs_self _))).trans hs.2

private theorem threshold_order {f g : ℝ → ℝ} (hc : 0 ≤ cap) (hτ : 0 ≤ τ)
    (hf : f 0 = 0) (h : ∀ z, g z ≤ f z) : cutoff f cap τ ≤ cutoff g cap τ := by
  exact csSup_le_csSup ⟨cap, fun _ hz => hz.1.2⟩
    ⟨0, ⟨le_rfl, hc⟩, hf.le.trans hτ⟩ (fun z hz => ⟨hz.1, (h z).trans hz.2⟩)

private theorem inverse_enclosure {f g : ℝ → ℝ} {C K : ℝ} (hc : 0 ≤ cap) (hτ : 0 ≤ τ)
    (hf : f 0 = 0) (hg : g 0 = 0) (h : ∀ z, f z / C ≤ g z ∧ g z ≤ K * f z) :
    encloses f C K cap τ (cutoff g cap τ) :=
  ⟨threshold_order hc hτ (by simp [hf]) (fun z => (h z).2),
    threshold_order hc hτ hg (fun z => (h z).1)⟩

theorem tolerance_bounds : ToleranceTarget := by
  intro a R b cap τ ha hR hb hc hτ
  have h₀ (p : ℕ) : |imbalance p a R b 0| = 0 := by simp [imbalance_zero]
  have hw₀ (p : ℕ) (w : ℝ) : |thick p a R b w 0| = 0 := by simp [thick_zero]
  refine ⟨fun p => inverse_profile hc hτ (imbalance_continuous p a R b).abs (h₀ p)
    (fun h => abs_imbalance_mono ha hR h),
    threshold_order hc hτ (h₀ 2) (transverse_le_grazing ha hR hb.le),
    inverse_enclosure hc hτ (by simp [transverse]) (h₀ 1) (transverse_bounds ha hR hb),
    inverse_enclosure hc hτ (by simp [grazing, angle]) (h₀ 2) (grazing_bounds ha hR hb),
    fun w hw => ?_⟩
  have hp (z : ℝ) := (thickness_bounds a R b w z ha hR hb hw).2.2
  exact ⟨fun p => inverse_profile hc hτ (thick_continuous p a R b w).abs (hw₀ p w)
      (fun h => abs_thick_mono ha hR h),
    threshold_order hc hτ (hw₀ 2 w) (thick_order ha hR hb.le hw),
    inverse_enclosure hc hτ (by simp [scaled]) (hw₀ 1 w) (fun z => ⟨(hp z).1, (hp z).2.1⟩),
    inverse_enclosure hc hτ (by simp [scaled]) (hw₀ 2 w) (fun z => (hp z).2.2)⟩

theorem imbalance_le_iff (ha : 0 < a) (hR : 0 < R) (hb : 0 < b) (hc : 0 ≤ cap)
    (hτ : 0 ≤ τ) (hd : |d| ≤ cap) :
    |imbalance p a R b d| ≤ τ ↔ |d| ≤ radius p a R b cap τ :=
  ((tolerance_bounds a R b cap τ ha hR hb hc hτ).1 p).2 d hd

theorem thick_le_iff (ha : 0 < a) (hR : 0 < R) (hb : 0 < b) (hw : 0 < w) (hc : 0 ≤ cap)
    (hτ : 0 ≤ τ) (hd : |d| ≤ cap) :
    |thick p a R b w d| ≤ τ ↔ |d| ≤ thickRadius p a R b w cap τ :=
  (((tolerance_bounds a R b cap τ ha hR hb hc hτ).2.2.2.2 w hw).1 p).2 d hd

theorem radius_nonneg (ha : 0 < a) (hR : 0 < R) (hb : 0 < b) (hc : 0 ≤ cap)
    (hτ : 0 ≤ τ) : 0 ≤ radius p a R b cap τ :=
  ((tolerance_bounds a R b cap τ ha hR hb hc hτ).1 p).1.1

theorem thickRadius_nonneg (ha : 0 < a) (hR : 0 < R) (hb : 0 < b) (hw : 0 < w)
    (hc : 0 ≤ cap) (hτ : 0 ≤ τ) : 0 ≤ thickRadius p a R b w cap τ :=
  (((tolerance_bounds a R b cap τ ha hR hb hc hτ).2.2.2.2 w hw).1 p).1.1

end Fusion.Transport
