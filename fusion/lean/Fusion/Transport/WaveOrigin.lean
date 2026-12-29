module

public import Fusion.Transport.WaveFactor
public import Fusion.Transport.StreamScale
public import Fusion.Transport.DriftSpread

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

variable {U V : Bundle} {C e : ℝ} {d : Flight.DriveRange} {v : Flow S}

open Filter Topology

theorem moving_germ (ha : Island.admissible S k θ) {u t : Test}
    (hu : ContDiff ℝ 2 u) (ht : ContDiff ℝ 2 t) (v : Flow S) (z : Rect S)
    (he : u =ᶠ[𝓝 (point z)] t) : moving k θ v u z = moving k θ v t z := by
  have hh (e : ℝ) : IsLocalMin (e • u + (-e) • t) (point z) := by
    filter_upwards [he] with x hx
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx,he.eq_of_nhds]
    ring_nf
    exact le_rfl
  have hl (e : ℝ) : 0 ≤ moving k θ v (e • u + (-e) • t) z := moving_floor ha v ((cmp_scale hu e).add (cmp_scale ht (-e))) z (hh e)
  simp_rw [moving_add k θ v (cmp_scale hu _) (cmp_scale ht _),moving_scale k θ v hu,
    moving_scale k θ v ht] at hl
  linarith only [hl 1,hl (-1)]

theorem unshifted (ha : Island.admissible S k θ) (q r b p t : ℝ) (v : Flow S) (z : Rect S)
    (hz : z.1.val*z.2.val < B.l^2/4) :
    moving k θ v (response B q r b k θ p t) z = moving k θ v (carried (sine p t)) z := by
  refine moving_germ ha (response_smooth _ _ _ _ _ _ _ _) (carried_smooth (sine_smooth p t)) v z ?_
  have hc : Continuous (fun x : ℝ × ℝ => x.1*x.2) := continuous_fst.mul continuous_snd
  have hh : (point z).1*(point z).2 < B.l^2/4 := hz
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with x he
  simp [response,magnitude,angleShift,integral,Flight.primitive,Flight.window_shut (le_of_lt he),
    carried,sine]

def rawPrice (a k p : ℝ) (d : Flight.DriveRange) :=
  |p*d.ω|+|p| *d.ζ+4*k^2*|a^2*p|+a^2*p^2

theorem raw_bound (hb : B.contains S k θ) (hd : d.valid) (hv : d.fits k θ v) (p t : ℝ)
    (z : Rect S) :
    |moving k θ v (carried (sine p t)) z| ≤
      rawPrice S.a k p d*(z.1.val^2+z.2.val^2) := by
  have hj := current_abs k (hv.transverse hb.2.2.2.1 hd) z
  have hm := shape_cap hb z
  have hh : |sine p t (z.1.val*z.2.val)| ≤ 1 := abs_sin_le_one _
  have hc : |cosine p t (z.1.val*z.2.val)| ≤ 1 := abs_cos_le_one _
  have h₁ := mul_le_mul hj (mul_le_mul_of_nonneg_right hc (abs_nonneg p)) (by positivity)
    (mul_nonneg (add_nonneg hd.nonneg (by positivity)) (by positivity))
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hm (sq_nonneg S.a))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (abs_nonneg p)) (abs_nonneg p))
    (by positivity) (by positivity)
  rw [carried_run k θ v (sine_smooth p t),sine_curve,sine_slope]
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg S.a),rawPrice]
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold Flight.DriveRange.net
  ring_nf
  simp only [sq_abs]

def curveLimit (B : FlightBox) := 1/2/(B.R+B.Q)

def rawCap (B : FlightBox) (M : ℝ) :=
  1+2*M+4*curveLimit B^2*(1+B.K^2*M)

def slowCap (B : FlightBox) := 1+B.Ω+4*curveLimit B^2*B.K^2+B.K^2

theorem curve_limit (hb : B.contains S k θ) : k^2 ≤ curveLimit B^2 :=
  pow_le_pow_left₀ hb.2.2.2.1.1.le
    (Flight.domain_mem hb (abs_of_pos S.span).le (abs_of_pos S.depth).le).1.1.2 2

theorem near_rate (hb : B.contains S k θ) (h : Tuning S.a d.β d.ω p q r b)
    (hd : d.valid) (hv : d.fits k θ v) (hu : 1 ≤ d.β) (hm : 0 ≤ M)
    (ha : S.a^2*p^2 ≤ M*d.β) (hr : |p*d.ω| ≤ M*d.β) (t : ℝ)
    (z : Rect S) (hz : z.1.val*z.2.val < B.l^2/4) :
    |moving k θ v (response B q r b k θ p t) z| ≤ rawCap B M*expense d p B.l z := by
  have he := (h.limits (pow_le_pow_left₀ S.layer.le hb.2.2.1 2) hu ha hr).2.2
  have hh : |S.a^2*p| ≤ d.β*(1+B.K^2*M) := by
    rw [← h.skew,abs_mul,abs_of_pos h.positive]
    exact mul_le_mul_of_nonneg_left he h.positive.le
  have hl := mul_le_mul (curve_limit hb) hh (abs_nonneg _) (sq_nonneg _)
  have hn := hd.2.2.1
  have hw := hd.2.2.2
  have ht := burden_pos hd p
  have hp := h.positive
  have h₀ : rawPrice S.a k p d ≤ rawCap B M*(burden d p+d.β) := by
    have hs : 1 ≤ rawCap B M := by
      unfold rawCap
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    have hg := mul_le_mul_of_nonneg_right hs ht.le
    unfold burden rawPrice rawCap at *
    linarith only [hg,hr,hl,ha,hn,hw,hp]
  rw [unshifted hb.2.2.2.1 q r b p t v z hz]
  refine (raw_bound hb hd hv p t z).trans
    ((mul_le_mul_of_nonneg_right h₀ (by positivity)).trans_eq ?_)
  rw [expense,Flight.small,ite_eq_left (by linarith only [hz,sq_nonneg B.l]),mul_assoc,add_mul]

theorem slow_bound (hb : B.contains S k θ) (hd : d.valid) (hw : |d.ω| ≤ B.Ω) (hp : |p| ≤ 1) :
    rawPrice S.a k p d ≤ slowCap B*(1+|p| *d.ζ) := by
  have ha := pow_le_pow_left₀ S.layer.le hb.2.2.1 2
  have h₁ := mul_le_mul hp hw (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul (curve_limit hb) (mul_le_mul ha hp (abs_nonneg _) (sq_nonneg _))
    (by positivity) (sq_nonneg _)
  have h₃ : p^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hp
  have h₄ := mul_le_mul ha h₃ (sq_nonneg _) (sq_nonneg _)
  have ht := B.drive
  have hz := hd.2.2.2
  have hh : 1 ≤ slowCap B := by
    unfold slowCap
    linarith [sq_nonneg B.K,mul_nonneg (sq_nonneg (curveLimit B)) (sq_nonneg B.K)]
  have he := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ |p| *d.ζ)
  simp only [rawPrice,abs_mul,abs_of_nonneg (sq_nonneg S.a)]
  unfold slowCap at *
  linarith only [h₁,h₂,h₄,he]

end Wave

end Fusion.Transport
