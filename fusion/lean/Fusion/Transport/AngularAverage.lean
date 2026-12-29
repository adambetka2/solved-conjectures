module

public import Fusion.Transport.AngularPrice

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S} {k θ β e ω p t x y a b r w M C m₀ s₀ : ℝ}

variable {D A E L : ℝ} {f U : ℝ → ℝ}

def scaleFee (B : FlightBox) (A E : ℝ) := A+4*E+A*B.R

variable {q : ℝ → ℝ}

theorem reading_cont (hq : Continuous q) (hf : Continuous f) (p t : ℝ) :
    Continuous (reading q f p t) := hf.mul (Real.continuous_sin.comp ((continuous_const.mul hq).add continuous_const))

theorem Tariff.primitive_bound (a : Tariff S q p D A E U) (hf : Aperture S L f)
    (t : ℝ) (hx : x ∈ Source.chartInterval S) :
    |D*primitive q f p t x| ≤ A*L := by
  rw [primitive,abs_mul,abs_neg,abs_mul,abs_mul,abs_of_pos a.scale]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)) a.scale.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (a.bound x hx).2.2 (hf.bound x hx).1 (abs_nonneg _) a.edgeCost

theorem Track.integral (h : Track B S k e r m₀ s₀)
    (g : Tariff S (track B S k e r) p D A E U) (hf : Aperture S L f) (t : ℝ)
    (hab : a ≤ b) (hi : Icc a b ⊆ Source.chartInterval S) :
    |D*(∫ x in a..b, reading (track B S k e r) f p t x)| ≤ 2*scaleFee B A E*L := by
  let q := track B S k e r
  let v := reading q f p t
  let u := primitive q f p t
  have hh : ContDiff ℝ 2 q := track_smooth _ _ _ _ _
  have hv : Continuous v := reading_cont hh.continuous hf.regular.continuous _ _
  have hu : ContDiff ℝ 1 u := primitive_reg hh hf.regular g.frequency _
  have hd := g.scale
  have hl := hf.size
  have hk := g.edgeCost
  have hs : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hg : Continuous (deriv U) := g.regular.continuous_deriv le_rfl
  have hb : ∀ x ∈ Icc a b, |D*(v x-deriv u x)| ≤ L*(4*deriv U x+A) := by
    intro x hx
    obtain ⟨_,h₁,h₂⟩ := g.bound x (hi hx)
    rw [abs_mul,abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left (h.local_loss hf g.frequency t (hi hx)) hd.le).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    linarith only [h₁,h₂]
  have hc : Continuous (fun x => D*(v x-deriv u x)) := by fun_prop
  have hr : Continuous (fun x => L*(4*deriv U x+A)) := by fun_prop
  have he : |∫ x in a..b, D*(v x-deriv u x)| ≤ ∫ x in a..b, L*(4*deriv U x+A) :=
    (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (intervalIntegral.integral_mono_on hab (hc.abs.intervalIntegrable _ _)
        (hr.intervalIntegrable _ _) hb)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hv.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hu.differentiable one_ne_zero x)
      (hs.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hg.const_mul 4 |>.intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => g.regular.differentiable one_ne_zero x)
      (hg.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul] at he
  have ha := hi (left_mem_Icc.mpr hab)
  have hc' := hi (right_mem_Icc.mpr hab)
  have hp := abs_le.mp (g.primitive_bound hf t ha)
  have hq := abs_le.mp (g.primitive_bound hf t hc')
  have ho : b-a ≤ 2*B.R := by
    obtain ⟨hu₁,_⟩ := abs_le.mp (S.in_cell (Source.inside_iff.mp ha)).1
    obtain ⟨_,hu₂⟩ := abs_le.mp (S.in_cell (Source.inside_iff.mp hc')).1
    linarith only [hu₁,hu₂,h.span]
  have hn := mul_le_mul_of_nonneg_right ho (mul_nonneg hk hl)
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp (g.bound a ha).1).1 hl
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp (g.bound b hc').1).2 hl
  change |D*(∫ x in a..b, v x)| ≤ _
  rw [abs_le]
  rw [abs_le] at he
  unfold u at he
  unfold scaleFee
  constructor <;> linarith only [hn,h₃,h₄,hp,hq,he]

theorem Track.spread (h : Track B S k e r m₀ s₀)
    (g : Tariff S (track B S k e r) p D A E U) (hf : Aperture S L f) (t : ℝ)
    (hy : |y-S.d| ≤ S.b) :
    |S.w*D*jitter (reading (track B S k e r) f p t) S.w y| ≤ 2*scaleFee B A E*L := by
  have hw := h.aperture
  have he : Icc (y-S.w) (y+S.w) ⊆ Source.chartInterval S := by
    intro x hx
    rw [Source.inside_iff,abs_le]
    constructor <;> linarith only [abs_le.mp hy,hx.1,hx.2]
  rw [jitter,mul_comm S.w,mul_assoc,← smul_eq_mul S.w,intervalIntegral.smul_integral_comp_add_mul,
    mul_neg_one,mul_one,← sub_eq_add_neg]
  exact h.integral g hf t (by linarith) he

theorem Track.average (h : Track B S k e r m₀ s₀)
    (g : Tariff S (track B S k e r) p D A E U) (hf : Aperture S L f) (t : ℝ) :
    let v := reading (track B S k e r) f p t
    S.w*D*|S.incident v| ≤ scaleFee B A E*L := by
  intro v
  have hv : Continuous v :=
    reading_cont (track_smooth B S k e r).continuous hf.regular.continuous _ _
  have hc : Continuous (fun x => S.w*D*arms S v x) :=
    continuous_const.mul (arms_continuous S hv)
  have he : ∀ x ∈ Icc (0:ℝ) 1, |S.w*D*arms S v x| ≤ scaleFee B A E*L := by
    intro x hx
    have hu := mul_nonneg S.width.le (pow_nonneg hx.1 S.p)
    have hw := mul_le_of_le_one_right S.width.le (pow_le_one₀ hx.1 hx.2 (n := S.p))
    have hj : |S.d+S.b*x^S.p-S.d| ≤ S.b := by rw [add_sub_cancel_left,abs_of_nonneg hu]; exact hw
    have hk : |S.d-S.b*x^S.p-S.d| ≤ S.b := by
      rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hu]
      exact hw
    have hl := abs_le.mp (h.spread g hf t hj)
    have hr := abs_le.mp (h.spread g hf t hk)
    rw [abs_le,arms]
    unfold v
    constructor <;> linarith only [hl,hr]
  rw [incident_arms S hv,← abs_of_pos (mul_pos h.aperture g.scale),← abs_mul,
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using
    (intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hc.abs.intervalIntegrable _ _)
      intervalIntegrable_const he)

theorem Aperture.trivial (hf : Aperture S L f) (hq : Continuous q) (p t : ℝ) :
    |S.incident (reading q f p t)| ≤ L := by
  have hv := reading_cont hq hf.regular.continuous p t
  rw [abs_le]
  exact ⟨S.incident_floor hv (fun x hx => (abs_le.mp (hf.read q p t (Source.inside_iff.mpr hx))).1),
    (S.incident_compare hv continuous_const
      (fun x hx => (abs_le.mp (hf.read q p t (Source.inside_iff.mpr hx))).2)).trans_eq
      (S.incident_const _)⟩

theorem Track.charged (h : Track B S k e r m₀ s₀)
    (g : Tariff S (track B S k e r) p D (edgeCost s₀) (centerCost B m₀ s₀) U)
    (hf : Aperture S L f) (t : ℝ) :
    |S.incident (reading (track B S k e r) f p t)| ≤
      unitCost B m₀ s₀*L*(1/max 1 (S.w*D)) := by
  have hc := unit_cost_one B h.tilt h.level
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (lt_max_of_lt_left one_pos),mul_comm]
  rw [max_mul_of_nonneg _ _ (abs_nonneg _),max_le_iff,one_mul]
  refine ⟨(hf.trivial (track_smooth _ _ _ _ _).continuous _ _).trans
    (le_mul_of_one_le_left hf.size hc), (h.average g hf t).trans
      (mul_le_mul_of_nonneg_right ?_ hf.size)⟩
  unfold scaleFee unitCost
  linarith

def ProfileRate (S : Cell) (k s₀ p D : ℝ) :=
  D = fold S.w p ∨ (separated S k s₀ ∧ D = straight S.w p)

theorem ProfileRate.positive (h : ProfileRate S k s₀ p D) : 0 < D := by
  rcases h with h|⟨_,h⟩ <;> rw [h] <;> exact div_pos one_pos (lt_max_of_lt_left one_pos)

theorem Track.rate (h : Track B S k e r m₀ s₀)
    (hd : ProfileRate S k s₀ p D) (hf : Aperture S L f) (hp : 0 < p) (t : ℝ) :
    |S.incident (reading (track B S k e r) f p t)| ≤ unitCost B m₀ s₀*L*D := by
  rcases hd with hd|⟨hs,hd⟩
  · obtain ⟨_,hh⟩ := h.fold_price hp
    rw [hd,fold,abs_of_pos hp]
    exact h.charged hh hf t
  obtain ⟨_,hh⟩ := h.straight_price hp hs
  rw [hd,straight,abs_of_pos hp]
  exact h.charged hh hf t

def mixed (q f g : ℝ → ℝ) (p t x : ℝ) :=
  f x*sin (p*q x+t)+g x*cos (p*q x+t)

theorem Track.mixed {g : ℝ → ℝ} (h : Track B S k e r m₀ s₀)
    (hd : ProfileRate S k s₀ p D) (hf : Aperture S L f) (hg : Aperture S L g)
    (hp : 0 < p) (t : ℝ) :
    |S.incident (Angular.mixed (track B S k e r) f g p t)| ≤ 2*unitCost B m₀ s₀*L*D := by
  have hc := (track_smooth B S k e r).continuous
  have he : Angular.mixed (track B S k e r) f g p t =
      fun x => reading (track B S k e r) f p t x + reading (track B S k e r) g p (t+π/2) x := by
    funext x
    simp only [Angular.mixed,reading,← add_assoc,sin_add_pi_div_two]
  rw [he,S.incident_add (reading_cont hc hf.regular.continuous _ _)
    (reading_cont hc hg.regular.continuous _ _)]
  exact (abs_add_le ..).trans ((add_le_add (h.rate hd hf hp t) (h.rate hd hg hp (t+π/2))).trans_eq
    (by ring))

end Angular

end Fusion.Transport
