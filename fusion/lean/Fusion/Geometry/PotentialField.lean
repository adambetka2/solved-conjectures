module

public import Fusion.Geometry.ElectricError
public import Fusion.Geometry.ElectricSignal

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Transport Island

namespace Magnet

theorem chart_skew (B : Magnet) (x y u v s : ℝ) :
    let a := B.chartRate x y (1,0)
    let b := B.chartRate x y (0,1)
    B.chartRate x y (s * (-(u*b.1 + v*b.2)), s * (u*a.1 + v*a.2)) =
      (-(s*(1+B.m^2)*B.h x y)*v,s*(1+B.m^2)*B.h x y*u) := by
  ext <;> simp only [chartRate] <;> ring

end Magnet

namespace Drive

variable {D : Drive} {c : Cell} {e : ℝ} (p : ℝ) {Φ : ℝ → ℝ}

theorem chart_values (h : D.valid c) (z : Rect c) :
    let x := D.B.backX z.1 z.2
    let y := D.B.backY z.1 z.2
    D.B.h x y = √(heightSq D.B.k z.1 z.2) ∧
    D.ℓ ^ 2 / D.norm x y = strength D.B.k D.θ z.1 z.2 := by
  intro x y
  obtain ⟨hx,hy,hb⟩ := image h z
  have hh := D.B.cosine_sq x y h.1
  have hs := D.B.strength_eq x y h.1 D.length
  change D.B.X x y = _ at hx
  change D.B.Y x y = _ at hy
  rw [hx,hy] at hh hs
  rw [← hh,sqrt_sq hb.le,θ,hs,Magnet.attenuation,norm]
  exact ⟨rfl,by rw [add_comm _ (D.ℓ^2),←add_assoc]⟩

theorem potential_rate (hk : 0 < D.B.k) (hΦ : Differentiable ℝ Φ)
    {f g : ℝ → ℝ} {a b t : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    let X := D.B.X (f t) (g t)
    let Y := D.B.Y (f t) (g t)
    let q := deriv Φ (X * Y)
    let w := D.B.chartRate (f t) (g t) (a,b)
    deriv (fun s => D.imposed p Φ (f s) (g s)) t =
      (p * X + q * Y) * w.1 + (q * X - p * Y) * w.2 := by
  intro X Y q w
  obtain ⟨hx,hy⟩ := D.B.chart_deriv hk hf hg
  have ht := ((((hx.pow 2).sub (hy.pow 2)).const_mul p).div_const 2).add
    ((hΦ _).hasDerivAt.comp t (hx.mul hy))
  refine ht.deriv.trans ?_
  simp only [Pi.mul_apply, q, X, Y, w]
  ring

theorem planar_physical (hk : 0 < D.B.k) (hΦ : Differentiable ℝ Φ) (e x y : ℝ) :
    let X := D.B.X x y
    let Y := D.B.Y x y
    let q := deriv Φ (X * Y)
    let s := e * D.scale * (D.ℓ ^ 2 / D.norm x y) * D.metric * D.B.h x y
    D.B.chartRate x y (D.velocity e (D.planar p Φ) x y) =
      (s * (p*Y-q*X),s * (p*X+q*Y)) := by
  intro X Y q s
  have hx := potential_rate p hk hΦ (hasDerivAt_id' x) (hasDerivAt_const x y)
  have hy := potential_rate p hk hΦ (hasDerivAt_const y x) (hasDerivAt_id' y)
  have hs : e * D.C / (D.κ * D.G * D.norm x y) * D.ℓ =
      e * D.scale * (D.ℓ ^ 2 / D.norm x y) := by
    have := D.length
    unfold scale
    field_simp
  have he := D.B.chart_skew x y (p * X + q * Y) (q * X - p * Y)
    (e * D.scale * (D.ℓ ^ 2 / D.norm x y))
  simp only [velocity,planar, mul_zero,sub_zero,zero_sub,mul_neg,neg_neg,hx,hy]
  refine Eq.trans (congrArg (D.B.chartRate x y) ?_) (he.trans ?_)
  · ext <;> simp only [q,X,Y,←hs] <;> ring
  · ext <;> simp only [s,metric]
    ring

theorem planar_point (h : D.valid c) (hΦ : Differentiable ℝ Φ) (e : ℝ) (z : Rect c) :
    let ω := D.scale * D.metric * p
    let q := D.scale * D.metric * deriv Φ (z.1.val * z.2.val)
    let r := strength D.B.k D.θ z.1 z.2
    let b := √(heightSq D.B.k z.1 z.2)
    D.flow c e (D.planar p Φ) z =
      (e * b * r * (ω * z.2 - q * z.1), e * b * r * (ω * z.1 + q * z.2)) := by
  obtain ⟨hx,hy,_⟩ := image h z
  obtain ⟨hb,hr⟩ := chart_values h z
  simp only [coordinates h, planar_physical p h.1 hΦ, hx, hy, hb, hr]
  ext <;> ring

theorem planar_class (h : D.valid c) (he : |e| = 1) (hΦ : Differentiable ℝ Φ) :
    let v := D.flow c e (D.planar p Φ)
    let ω := D.scale * D.metric * p
    Island.transverse (v - crossed c D.B.k D.θ (e*ω)) 0 ∧
    ∀ z : Rect c,
      let q := D.scale * D.metric * deriv Φ (z.1.val * z.2.val)
      let r := strength D.B.k D.θ z.1 z.2
      let b := √(heightSq D.B.k z.1 z.2)
      v z = (e * b * r * (ω * z.2 - q * z.1), e * b * r * (ω * z.1 + q * z.2)) ∧
        (v z).1^2 + (v z).2^2 = b^2 * r^2 * (ω^2 + q^2) * (z.1.val^2 + z.2.val^2) := by
  intro v ω
  refine ⟨⟨le_rfl,?_⟩,?_⟩
  · intro z
    simp only [v,across,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,zero_mul,abs_nonpos_iff,
      planar_point p h hΦ, crossed,ω]
    ring
  intro z q r b
  have hp := planar_point p h hΦ e z
  refine ⟨hp,?_⟩
  change v z = (e*b*r*(ω*z.2-q*z.1),e*b*r*(ω*z.1+q*z.2)) at hp
  rw [hp]
  simp only [mul_pow,polarity he, one_mul]
  ring

end Drive

end Fusion.Geometry
