module

public import Fusion.Geometry.Electric

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Transport CellTest

namespace Magnet

variable (B : Magnet)

def chartRate (x y : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let a := p.1 + B.m * p.2
  let b := p.2 - B.m * p.1
  let d := (B.h x y - 1) * (a + b) / 2
  (a + d, b + d)

theorem chart_deriv {f g : ℝ → ℝ} {a b t : ℝ}
    (hk : 0 < B.k) (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => B.X (f s) (g s)) (B.chartRate (f t) (g t) (a,b)).1 t ∧
    HasDerivAt (fun s => B.Y (f s) (g s)) (B.chartRate (f t) (g t) (a,b)).2 t := by
  have hx : HasDerivAt (fun s => B.X₀ (f s) (g s)) (a + B.m * b) t :=
    (((hf.add (hg.const_mul B.m)).add_const B.A).add_const (B.m * B.Z)).sub_const B.u
  have hy : HasDerivAt (fun s => B.Y₀ (f s) (g s)) (b - B.m * a) t :=
    (((hg.sub (hf.const_mul B.m)).add_const (B.m * (B.A - 0))).sub_const B.Z).add_const B.u
  have hs := hx.add hy
  have ht := (((hs.const_mul B.k).sin.div_const B.k).sub hs).div_const 2
  simp only [Pi.add_apply] at ht
  constructor
  · convert hx.add ht using 1
    · rfl
    · simp only [chartRate, h]
      field_simp
  · convert hy.add ht using 1
    · rfl
    · simp only [chartRate, h]
      field_simp

theorem chart_line (hk : 0 < B.k) (x y : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun t => B.X (x + t*p.1) (y + t*p.2)) (B.chartRate x y p).1 0 ∧
    HasDerivAt (fun t => B.Y (x + t*p.1) (y + t*p.2)) (B.chartRate x y p).2 0 := by
  simpa only [one_mul, zero_mul, add_zero, Prod.mk.eta] using
    B.chart_deriv hk (((hasDerivAt_id' (0:ℝ)).mul_const p.1).const_add x)
      (((hasDerivAt_id' (0:ℝ)).mul_const p.2).const_add y)

theorem chart_dot (hk : 0 < B.k) (x y : ℝ) (p : ℝ × ℝ) :
    B.Y x y * (B.chartRate x y p).1 + B.X x y * (B.chartRate x y p).2 =
      (1 + B.m ^ 2) * (B.U x y * p.2 - B.V x y * p.1) := by
  obtain ⟨hu,hv⟩ := B.velocity x y hk
  simp only [chartRate]
  linear_combination -(p.2 - B.m*p.1) * hu + (p.1+B.m*p.2) * hv

theorem chart_norm (x y : ℝ) (p : ℝ × ℝ) :
    (B.chartRate x y p).1 ^ 2 + (B.chartRate x y p).2 ^ 2 ≤
      (1 + B.m ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by
  have hh : B.h x y ^ 2 ≤ 1 := by
    rw [h, cos_sq']
    exact sub_le_self _ (sq_nonneg _)
  simp only [chartRate]
  linear_combination ((p.1+B.m*p.2+(p.2-B.m*p.1))^2/2) * hh

theorem chart_sub (x y : ℝ) (p q : ℝ × ℝ) :
    B.chartRate x y p - B.chartRate x y q = B.chartRate x y (p - q) := by
  ext <;> simp only [chartRate, Prod.fst_sub, Prod.snd_sub] <;> ring

end Magnet

namespace Drive

variable {D : Drive} {c : Cell}

theorem image (h : D.valid c) (z : Rect c) :
    let x := D.B.backX z.1 z.2
    let y := D.B.backY z.1 z.2
    D.B.X x y = z.1.val ∧ D.B.Y x y = z.2.val ∧ 0 < D.B.h x y := by
  apply D.B.back_chart h.1
  rw [abs_mul,abs_of_pos h.1]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (abs_le.mpr z.1.property) (abs_le.mpr z.2.property))) h.1.le).trans h.2

theorem coordinates (h : D.valid c) (e : ℝ) (E : ElectricField) (z : Rect c) :
    let x := D.B.backX z.1 z.2
    let y := D.B.backY z.1 z.2
    D.flow c e E z = D.B.chartRate x y (D.velocity e E x y) := by
  intro x y
  obtain ⟨hx,hy⟩ := D.B.chart_line h.1 x y (D.velocity e E x y)
  exact Prod.ext hx.deriv hy.deriv

end Drive

end Fusion.Geometry
