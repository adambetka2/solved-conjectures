module

public import Fusion.Transport.WaveOperator
public import Fusion.Transport.RoughStream

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

structure Tuning (a β ω p q r b : ℝ) : Prop where
  positive : 0 < β
  noise : β*q = a^2*p^2
  push : β*r = p*ω
  skew : β*b = a^2*p

theorem tuned (a ω p : ℝ) (hβ : 0 < β) :
    Tuning a β ω p (a^2*p^2/β) (p*ω/β) (a^2*p/β) :=
  ⟨hβ,mul_div_cancel₀ _ hβ.ne',mul_div_cancel₀ _ hβ.ne',mul_div_cancel₀ _ hβ.ne'⟩

theorem Tuning.balance {a : ℝ} (h : Tuning a β ω p q r b) :
    β*b*r = q*ω ∧ β*b*b = q*a^2 := by
  constructor
  · apply mul_left_cancel₀ h.positive.ne'
    rw [← mul_assoc β q,h.noise,mul_left_comm β (β*b),h.push,h.skew]
    ring
  · apply mul_left_cancel₀ h.positive.ne'
    rw [← mul_assoc β q,h.noise,mul_left_comm β (β*b),h.skew]
    ring

theorem Tuning.limits {a K : ℝ} (h : Tuning a β ω p q r b) (ha : a^2 ≤ K^2)
    (hu : 1 ≤ β) (hn : a^2*p^2 ≤ M*β) (hw : |p*ω| ≤ M*β) :
    q ∈ Set.Icc (0:ℝ) M ∧ |r| ≤ M ∧ |b| ≤ 1+K^2*M := by
  have hq : q ∈ Set.Icc (0:ℝ) M := by
    constructor
    · exact nonneg_of_mul_nonneg_right (h.noise.symm ▸ (by positivity : 0 ≤ a^2*p^2)) h.positive
    · apply le_of_mul_le_mul_left _ h.positive
      rw [h.noise,mul_comm β]
      exact hn
  have hr : |r| ≤ M := by
    apply le_of_mul_le_mul_left _ h.positive
    rw [← abs_of_pos h.positive,← abs_mul,abs_of_pos h.positive,h.push,mul_comm β]
    exact hw
  refine ⟨hq,hr,?_⟩
  have hb : b^2 ≤ M*K^2 := calc
    b^2 ≤ β*b^2 := le_mul_of_one_le_left (sq_nonneg _) hu
    _ = q*a^2 := by rw [sq b,← mul_assoc,h.balance.2]
    _ ≤ M*K^2 := mul_le_mul hq.2 ha (sq_nonneg _) (hq.1.trans hq.2)
  linarith only [hb,sq_nonneg (|b|-1/2),sq_abs b]

theorem reduced (h : Tuning S.a β ω p q r b) (B : FlightBox) (k θ : ℝ) (z : ℝ × ℝ) :
    β*b*gradient k (angleShift B q r b (k,θ)) z =
      q*(ω*gradient k (integral B radial (k,θ)) z+
        S.a^2*gradient k (integral B (skew B q) (k,θ)) z) := by
  rw [gradient_shift,mul_add,← mul_assoc,h.balance.1,← mul_assoc (β*b),h.balance.2]
  ring

theorem factor_split (h : Tuning S.a β ω p q r b) (k θ e b' w' : ℝ)
    {U : Test} (hu : ContDiff ℝ 2 U) (V : Test) (z : Rect S) :
    let g := Island.gain k θ z.1 z.2
    factor k θ (swirl S k θ 1 b' w') p e U V z =
      moving k θ (swirl S k θ 1 0 ω) U z+
        (b'-β)*g*run U (point z)+(w'-ω)*g*channel U (point z)+
        e*p*(w'-ω)*g*(z.1.val^2+z.2.val^2)*V (point z)+β*rest k θ q r b e U V (point z) := by
  have hd := hu.differentiable (by decide)
  have he : swirl S k θ 1 b' w' z = swirl S k θ 1 0 ω z +
      (b'*Island.gain k θ z.1 z.2) • (z.1.val,-z.2.val) +
      ((w'-ω)*Island.gain k θ z.1 z.2) • (z.2.val,z.1.val) := by
    rw [swirl_form,swirl_form]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_mk,smul_eq_mul] <;> ring
  simp only [factor,moving,Drive.drift_operator _ hd,he,map_add,map_smul,smul_eq_mul,
    swirl_across,rest,point,run,channel]
  rw [← h.noise,← h.skew]
  linear_combination -e*Island.gain k θ z.1 z.2*(z.1.val^2+z.2.val^2)*V (z.1,z.2)*h.push

end Wave

end Fusion.Transport
