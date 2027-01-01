module

public import Fusion.Geometry.Arms

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Real Transport Set Source

variable {D : Hardware} {S : Section} {p : Shot S} {c : Cell}
    {s z x y g θ R Q U G σ v d : ℝ}

theorem rejects (hn : σ ≠ 0) (hx : σ * x ≤ 0) :
    extendedShare θ R Q σ x y = 0 := by
  have hh : ¬ (σ = 0 ∨ 0 < σ * x) := not_or.mpr ⟨hn, not_lt.mpr hx⟩
  rw [extendedShare, ite_eq_right (fun h => hh h.2.2), share, ite_eq_right (fun h => hh h.2.2)]

theorem single_sign (hθ : 0 ≤ θ) (hσ : σ = 1 ∨ σ = -1)
    (hz : z ∈ Ioo 0 1) (hx : 0 < x) (hu : |c.d| ≤ d)
    (hd : x + c.w + d ≤ c.b * z ^ c.p) : c.extended θ σ ≤ (1 + z) / 2 := by
  let f := fun u => screen x (σ * u)
  have hc : Continuous f := by unfold f screen; fun_prop
  have he (u : ℝ) (h : |u - c.d| ≤ c.w + c.b) :
      0 ≤ extendedShare θ c.R c.Q σ u (c.sourceY u) ∧
        extendedShare θ c.R c.Q σ u (c.sourceY u) ≤ f u := by
    obtain ⟨hl,hr⟩ := extended_range (S := c) hθ σ (c.in_cell h).1 (c.in_cell h).2
    refine ⟨hl, ?_⟩
    rcases le_total 0 (σ * u) with ha | ha
    · rw [show f u = 1 from screen_pass hx ha]
      exact hr
    rw [rejects (by rcases hσ with rfl | rfl <;> norm_num) ha]
    exact (screen_range _ _).1
  have hv (u r : ℝ) (hu : x ≤ u) (hr : r ≤ -x) : (f u + f r) / 2 ≤ 1 / 2 := by
    unfold f
    rcases hσ with rfl | rfl
    · rw [one_mul, one_mul, screen_stop hx hr]
      linarith [(screen_range x u).2]
    · rw [neg_one_mul, neg_one_mul, screen_stop hx (neg_le_neg hu)]
      linarith [(screen_range x (-r)).2]
  have hi := arm_mean hc (fun _ => screen_range _ _) hz hv hu hd
  refine (c.extended_compare hθ σ continuous_const hc he).2.trans ?_
  linarith

theorem combined_sign (hc : D.matchesCell S p.m p.A p.Z p.u c)
    (hh : D.headroom S x s) (hx : 0 < x) (hs : s ∈ Ioc 0 1)
    (hz : z ∈ Ioo 0 1) (hu : |c.d| ≤ d) (hd : x + c.w + d < c.b * z ^ c.p) :
    (1 - z) * s ≤ D.extended p.m c 0 := by
  let v := c.b * z ^ c.p - c.w - d
  let f := fun u : ℝ => screen (v - x) (x - |u|)
  have hp : 0 < v - x := by unfold v; linarith
  have hθ : 0 ≤ 1 / (layer D.ℓ p.m) ^ 2 := by positivity
  have ht : Continuous f := by unfold f screen; fun_prop
  have hv (u r : ℝ) (hu : v ≤ u) (hr : r ≤ -v) : (f u + f r) / 2 ≤ 0 := by
    have hu' : x - |u| ≤ -(v - x) := by linarith [le_abs_self u]
    have hr' : x - |r| ≤ -(v - x) := by linarith [neg_le_abs r]
    unfold f
    rw [screen_stop hp hu', screen_stop hp hr']
    norm_num
  have hi := arm_mean ht (fun _ => screen_range _ _) hz hv hu
    (by unfold v; linarith : v + c.w + d ≤ c.b * z ^ c.p)
  have he (u : ℝ) (h : |u - c.d| ≤ c.w + c.b) :
      s * (1 - f u) ≤ extendedShare (1 / (layer D.ℓ p.m) ^ 2) c.R c.Q 0 u (c.sourceY u) ∧
        extendedShare (1 / (layer D.ℓ p.m) ^ 2) c.R c.Q 0 u (c.sourceY u) ≤ 1 := by
    obtain ⟨hl,hr⟩ := extended_range (S := c) hθ 0 (c.in_cell h).1 (c.in_cell h).2
    refine ⟨?_, hr⟩
    rcases le_total |u| x with ha | ha
    · rw [show f u = 1 from screen_pass hp (sub_nonneg.mpr ha), sub_self, mul_zero]
      exact hl
    exact (mul_le_of_le_one_right hs.1.le
      (sub_le_self _ (screen_range _ _).1)).trans (selected_mass hc hh hx hs ha h (Or.inl rfl))
  have hg : Continuous (fun u => s * (1 - f u)) := by fun_prop
  have hj := (c.extended_compare hθ 0 hg continuous_const he).1
  rw [c.incident_scale, c.incident_sub continuous_const ht, c.incident_const] at hj
  refine le_trans ?_ hj
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (by linarith) _) hs.1.le

theorem opposite_zero (hθ : 0 ≤ θ) (hd : c.w + c.b ≤ |c.d|) :
    c.extended θ 1 ≤ 0 ∨ c.extended θ (-1) ≤ 0 := by
  have hv (σ : ℝ) (hσ : σ ≠ 0) (hs : ∀ x, |x - c.d| ≤ c.w + c.b → σ * x ≤ 0) :
      c.extended θ σ ≤ 0 := by
    have he := (c.extended_compare hθ σ (continuous_const (y := (0 : ℝ)))
      (continuous_const (y := (0 : ℝ))) fun x hx => by
        rw [rejects hσ (hs x hx)]
        exact ⟨le_rfl, le_rfl⟩).2
    rwa [c.incident_const] at he
  rcases le_total c.d 0 with hn | hp
  · rw [abs_of_nonpos hn] at hd
    exact Or.inl (hv 1 one_ne_zero (fun x hx => by linarith [abs_le.mp hx]))
  · rw [abs_of_nonneg hp] at hd
    exact Or.inr (hv (-1) (by norm_num) (fun x hx => by linarith [abs_le.mp hx]))

theorem hot_sign (hc : D.matchesCell S p.m p.A p.Z p.u c)
    (hh : D.headroom S x s) (hx : 0 < x) (hs : s ∈ Ioc 0 1)
    (hd : c.w + c.b + x ≤ |c.d|) : s ≤ D.extended p.m c 1 ∨ s ≤ D.extended p.m c (-1) := by
  have hv (σ : ℝ) (hf : ∀ u, |u - c.d| ≤ c.w + c.b → x ≤ |u| ∧ 0 < σ * u) :
      s ≤ D.extended p.m c σ := by
    have hθ : 0 ≤ 1 / (layer D.ℓ p.m) ^ 2 := by positivity
    have he := (c.extended_compare hθ σ (continuous_const (y := s))
      (continuous_const (y := (1 : ℝ))) fun u hu =>
      ⟨selected_mass hc hh hx hs (hf u hu).1 hu (.inr (hf u hu).2),
       (extended_range (S := c) hθ σ (c.in_cell hu).1 (c.in_cell hu).2).2⟩).1
    rwa [c.incident_const] at he
  rcases le_total 0 c.d with hp | hn
  · rw [abs_of_nonneg hp] at hd
    apply Or.inl
    apply hv
    intro u hu
    constructor <;> linarith [abs_le.mp hu, le_abs_self u]
  · rw [abs_of_nonpos hn] at hd
    apply Or.inr
    apply hv
    intro u hu
    constructor <;> linarith [abs_le.mp hu, neg_le_abs u]

end Fusion.Geometry.Hardware
