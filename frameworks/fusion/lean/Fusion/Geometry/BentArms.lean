module

public import Fusion.Geometry.OddsFloor

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport Source

variable {K k A Z u x z s₀ s σ t E : ℝ} {S : Section} {D : Hardware} {c : Cell}

theorem close_geometry (hc : D.bendMatch S A Z u c) (hd : D.safeMotion S K x z E) :
    x + D.distortion K + c.w + E < c.b * z ^ c.p := by
  obtain ⟨_,_,_,hw,hb,hp⟩ := bend_sizing hc
  rw [hw,hb,hp]
  exact hd.2

theorem single_curved (hb : D.bendFits S K) (hk : k ∈ Ioc 0 K)
    (ht : S.state S.M A Z) (hu : |u| ≤ S.I) (hc : D.bendMatch S A Z u c)
    (hσ : σ = 1 ∨ σ = -1) (hx : 0 < x) (hz : z ∈ Ioo 0 1)
    (hd : D.safeMotion S K x z E) (he : |c.d| ≤ E) :
    c.curvedReference k (D.coefficient S) σ ≤ (1 + z) / 2 := by
  let f (t : ℝ) := screen x (σ * t + D.distortion K)
  have ha := admissible_bend hb hk ht hu hc
  have hs : branch σ := hσ.imp_right Or.inl
  have hf : Continuous f := by unfold f screen; fun_prop
  have hv (r t : ℝ) (hr : x + D.distortion K ≤ r) (ht' : t ≤ -(x + D.distortion K)) :
      (f r + f t) / 2 ≤ 1 / 2 := by
    unfold f
    rcases hσ with rfl|rfl
    · rw [one_mul,one_mul,screen_stop hx (show t + D.distortion K ≤ -x by linarith)]
      linarith [(screen_range x (r + D.distortion K)).2]
    · rw [neg_one_mul,neg_one_mul,screen_stop hx (show -r + D.distortion K ≤ -x by linarith)]
      linarith [(screen_range x (-t + D.distortion K)).2]
  have hi := arm_mean hf (fun _ => screen_range _ _) hz hv he (close_geometry hc hd).le
  refine (c.curved_compare ha σ hs (continuous_const (y := (0 : ℝ))) hf ?_).2.trans (by linarith)
  intro t hy
  obtain ⟨hl,hr⟩ := c.curved_at ha σ hs t hy
  refine ⟨hl,?_⟩
  rcases le_total 0 (σ * t + D.distortion K) with hp|hp
  · rw [show f t = 1 from screen_pass hx hp]
    exact hr
  have hn : σ ≠ 0 := by rcases hσ with rfl|rfl <;> norm_num
  have hu' : σ * bentX k t (c.sourceY t) ≤ 0 := by
    have hh := abs_le.mp (input_bend hc hk hy)
    rcases hσ with rfl|rfl <;> unfold bentX <;> linarith
  rw [curvedShare, ite_eq_right (fun h => (not_or.mpr ⟨hn,not_lt.mpr hu'⟩) h.2.2)]
  exact (screen_range _ _).1

theorem both_curved (hb : D.bendFits S K) (hk : k ∈ Ioc 0 K)
    (ht : S.state S.M A Z) (hu : |u| ≤ S.I) (hc : D.bendMatch S A Z u c)
    (hf : D.farFloor S K x s₀ s) (hz : z ∈ Ioo 0 1)
    (hd : D.safeMotion S K x z E) (he : |c.d| ≤ E) :
    (1-z)*s ≤ c.curvedReference k (D.coefficient S) 0 := by
  let v := c.b * z ^ c.p - c.w - E
  let a := v - (x + D.distortion K)
  let f (t : ℝ) := screen a (x + D.distortion K - |t|)
  have hp : 0 < a := by unfold a v; linarith [close_geometry hc hd]
  have ha := admissible_bend hb hk ht hu hc
  have hσ : branch 0 := Or.inr (Or.inr rfl)
  have ht' : Continuous f := by unfold f screen; fun_prop
  have hs := hf.2.2.2.2.1.1.le
  have hf' : Continuous (fun t => s * (1 - f t)) := by fun_prop
  have hv (r t : ℝ) (hr : v ≤ r) (hl : t ≤ -v) : (f r + f t) / 2 ≤ 0 := by
    have hu' : x + D.distortion K - |r| ≤ -a := by unfold a; linarith [le_abs_self r]
    have hv' : x + D.distortion K - |t| ≤ -a := by unfold a; linarith [neg_le_abs t]
    unfold f
    rw [screen_stop hp hu',screen_stop hp hv']
    norm_num
  have hi := arm_mean ht' (fun _ => screen_range _ _) hz hv he
    (by unfold v; linarith : v + c.w + E ≤ c.b * z ^ c.p)
  have he' : c.incident (fun t => s * (1 - f t)) ≤ c.curvedReference k (D.coefficient S) 0 := by
    refine (c.curved_compare ha 0 hσ hf' (continuous_const (y := (1:ℝ))) ?_).1
    intro t hy
    obtain ⟨hl,hr⟩ := c.curved_at ha 0 hσ t hy
    refine ⟨?_,hr⟩
    rcases le_total |t| (x + D.distortion K) with hj|hj
    · rw [show f t = 1 from screen_pass hp (sub_nonneg.mpr hj),sub_self,mul_zero]
      exact hl
    have h₀ : x ≤ |bentX k t (c.sourceY t)| := by
      unfold bentX
      have h := abs_sub_abs_le_abs_sub t (t + bend k t (c.sourceY t))
      rw [show t - (t + bend k t (c.sourceY t)) = -bend k t (c.sourceY t) by ring,abs_neg] at h
      linarith [input_bend hc hk hy]
    exact (mul_le_of_le_one_right hs (sub_le_self _ (screen_range _ _).1)).trans
      (far_share hb hk ht hu hc hf hσ hy h₀ (.inl rfl))
  rw [c.incident_scale,c.incident_sub continuous_const ht',c.incident_const] at he'
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (by linarith only [hi]) _) hs).trans he'

theorem curved_single_exit (hb : D.bendFits S K) (hk : k ∈ Ioc 0 K)
    (ht : S.state S.M A Z) (hu : |u| ≤ S.I) (hc : D.bendMatch S A Z u c)
    (hf : D.farFloor S K x s₀ s) (hd : c.b + c.w + D.distortion K + x ≤ |c.d|) :
    s ≤ c.curvedReference k (D.coefficient S) 1 ∨ s ≤ c.curvedReference k (D.coefficient S) (-1) := by
  have hx := hf.2.2.1
  have ha := admissible_bend hb hk ht hu hc
  have he (σ : ℝ) (hσ : branch σ) (ht' : ∀ t, |t - c.d| ≤ c.w + c.b →
      x ≤ |bentX k t (c.sourceY t)| ∧ 0 < σ * bentX k t (c.sourceY t)) :
      s ≤ c.curvedReference k (D.coefficient S) σ := by
    have hi := (c.curved_compare ha σ hσ (continuous_const (y := s))
      (continuous_const (y := (1:ℝ))) fun t hh =>
      ⟨far_share hb hk ht hu hc hf hσ hh (ht' t hh).1 (.inr (ht' t hh).2),
        (c.curved_at ha σ hσ t hh).2⟩).1
    rwa [c.incident_const] at hi
  rcases le_total 0 c.d with h|h
  · rw [abs_of_nonneg h] at hd
    refine Or.inl (he _ (.inl rfl) ?_)
    intro t hh
    have hh' := abs_le.mp (input_bend hc hk hh)
    unfold bentX
    constructor <;> linarith [abs_le.mp hh,le_abs_self (t + bend k t (c.sourceY t))]
  · rw [abs_of_nonpos h] at hd
    refine Or.inr (he _ (.inr (.inl rfl)) ?_)
    intro t hh
    have hh' := abs_le.mp (input_bend hc hk hh)
    unfold bentX
    constructor <;> linarith [abs_le.mp hh,neg_le_abs (t + bend k t (c.sourceY t))]

end Fusion.Geometry.Hardware
