module

public import Fusion.Geometry.CenteredExit

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Beam

open Set Real Transport Island

open MeasureTheory CellTest Probe

variable {B : FlightBox} {c : Cell} {F G : Flux c}
    {k θ β e ω ω' x y u v p b t h δ C q s m : ℝ}

def tariff (B : FlightBox) : ℝ :=
  streamCost B.R B.Q B.K + B.K/(B.R^2+B.Q^2) + 4*diffusionCap B.R B.Q B.K+1

theorem tariff_pos (B : FlightBox) : 0 < tariff B := by
  have := B.layer
  unfold tariff streamCost diffusionCap
  positivity

theorem field_cost (hc : B.contains c k θ) (hb : 1 ≤ β)
    (hs : |b| *c.a ≤ q*√β) (z : Rect c) :
    -(b*(2*k^2*c.a^2*(z.1.val+z.2.val)^2)) ≤
      q*β*(B.K/(B.R^2+B.Q^2))*(z.1.val^2+z.2.val^2) := by
  have hp := zero_lt_one.trans_le hb
  have ha := c.layer
  have hq : 0 ≤ q := nonneg_of_mul_nonneg_left
    ((mul_nonneg (abs_nonneg _) ha.le).trans hs) (sqrt_pos.mpr hp)
  have hr : 4*k^2*c.a ≤ B.K/(B.R^2+B.Q^2) := by
    rw [← hc.1,← hc.2.1,div_eq_mul_inv]
    change 4*k^2*c.a ≤ B.K*c.diameterSq⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (size_pos c)]
    linarith only [mul_le_mul_of_nonneg_right (size_small hc.2.2.2.1) ha.le,hc.2.2.1]
  have hi := hs.trans (mul_le_mul_of_nonneg_left
    (sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩) hq)
  have hu : (z.1.val+z.2.val)^2 ≤ 2*(z.1.val^2+z.2.val^2) := by
    linarith only [sq_nonneg (z.1.val-z.2.val)]
  refine (neg_le_abs _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*k^2*c.a^2*(z.1.val+z.2.val)^2)]
  have he := mul_le_mul hi hr (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ z.1.val^2+z.2.val^2),
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ |b| *(2*k^2*c.a^2))]

theorem square_charge (hb : 1 ≤ β) (hq : q ≤ 1) (hs : |p| ≤ q*√β) :
    p^2 ≤ q*β ∧ |p| ≤ q*β := by
  have hp := zero_lt_one.trans_le hb
  have hq' := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hs) (sqrt_pos.mpr hp)
  have hi := pow_le_pow_left₀ (abs_nonneg p) hs 2
  rw [sq_abs,mul_pow,sq_sqrt hp.le] at hi
  exact ⟨hi.trans (mul_le_mul_of_nonneg_right (by nlinarith) hp.le),
    hs.trans (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩) hq')⟩

theorem tilt_bill (hc : B.contains c k θ) (he : |e| = 1) (hb : 1 ≤ β)
    (hq : q ≤ 1) (hs : |b| *c.a ≤ q*√β) (hp : |p| ≤ q*√β)
    (t : ℝ) (z : Rect c) :
    -(b*(2*k^2*c.a^2*(z.1.val+z.2.val)^2)) - p*(e*streamRate c k θ z.1 z.2)
      + dissipation k θ (tiltField c e p b t) z ≤
      q*tariff B*β*(z.1.val^2+z.2.val^2) := by
  have ha := hc.2.2.2.1
  have hr := stream_cost ha hc.2.2.1 z
  rw [show streamCost c.R c.Q B.K = streamCost B.R B.Q B.K by rw [hc.1,hc.2.1]] at hr
  have hg := neg_le_abs (p*(e*streamRate c k θ z.1 z.2))
  rw [abs_mul,abs_mul,he,one_mul] at hg
  have hu := square_charge hb hq hp
  have hi := hg.trans (mul_le_mul hu.2 hr (abs_nonneg _) ((abs_nonneg _).trans hu.2))
  have hd := tilt_noise ha (le_refl c.a) he p b t z
  rw [show diffusionCap c.R c.Q c.a = diffusionCap B.R B.Q c.a by rw [hc.1,hc.2.1]] at hd
  have hy : |b*c.a| ≤ q*√β := by rwa [abs_mul,abs_of_pos c.layer]
  have hw := (square_charge hb hq hy).1
  rw [mul_pow,mul_comm (b^2)] at hw
  have hc' : diffusionCap B.R B.Q c.a ≤ diffusionCap B.R B.Q B.K :=
    add_le_add le_rfl (pow_le_pow_left₀ c.layer.le hc.2.2.1 2)
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ) ≤ 4)) hu.1
    (sq_nonneg p) (by unfold diffusionCap; positivity)
  have hd' := hd.trans (mul_le_mul_of_nonneg_right (add_le_add ht hw) (by positivity))
  unfold tariff
  linarith only [field_cost hc hb hs z,hi,hd']

end Fusion.Geometry.Beam
