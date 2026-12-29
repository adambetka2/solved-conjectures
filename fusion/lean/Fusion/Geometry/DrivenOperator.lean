module

public import Fusion.Geometry.ElectricChart

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Transport CellTest

namespace Drive

variable {D : Drive} {c : Cell} {e : ℝ} (E : ElectricField)

theorem scale_pos (D : Drive) : 0 < D.scale :=
  div_pos D.capacity (mul_pos (mul_pos D.conduction D.gradient) D.length)

theorem metric_pos (D : Drive) : 0 < D.metric := by unfold metric; positivity

theorem norm_pos (D : Drive) (x y : ℝ) : 0 < D.norm x y := by
  have := D.length
  unfold norm
  positivity

theorem turn {f : Test} (hf : Differentiable ℝ f) (x y i : ℝ) :
    deriv (Island.diagonal x y i f) 0 = fderiv ℝ f (x,y) (1,i) := by
  have ht := ((hasDerivAt_id' (0:ℝ)).const_add x).prodMk
    (((hasDerivAt_id' (0:ℝ)).const_mul i).const_add y)
  simp only [mul_one] at ht
  exact ((hf _).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)).deriv

theorem drift_operator (v : Island.Flow c) {f : Test} (hf : Differentiable ℝ f) (z : Rect c) :
    Island.advection v f z = fderiv ℝ f (z.1,z.2) (v z) := by
  rw [Island.advection, turn hf, turn hf]
  have hv : (((v z).1 + (v z).2) / 2) • ((1:ℝ),(1:ℝ)) +
      (((v z).1 - (v z).2) / 2) • ((1:ℝ),(-1:ℝ)) = v z := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_mk,smul_eq_mul] <;> ring
  apply Eq.trans _ (congrArg (fderiv ℝ f (z.1,z.2)) hv)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem driven (h : D.valid c) (e : ℝ) {a₀ : ℝ} (ha : 0 < a₀) (hc : c.a = layer a₀ D.B.m)
    {f : Test} (hf : ContDiff ℝ 2 f) (z : Rect c) :
    let x := D.B.backX z.1 z.2
    let y := D.B.backY z.1 z.2
    D.B.walk D.ℓ a₀ (D.B.lift f) x y + D.action e E (D.B.lift f) x y =
      Island.moving D.B.k D.θ (D.flow c e E) f z := by
  intro x y
  have hf' := hf.differentiable (by decide)
  obtain ⟨hx,hy,_⟩ := image h z
  have hh := D.B.chart_line h.1 x y (D.velocity e E x y)
  have he := ((hf' (z.1,z.2)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hh.1.prodMk hh.2)
    (by simp only [zero_mul,add_zero,x,y,hx,hy])).deriv
  simp only [x,y,physical_operator D.B h.1 _ _ D.length ha f hf,hx,hy,Island.moving,
    Island.generator,hc,drift_operator _ hf',coordinates h]
  exact congrArg (_ + ·) he

theorem current_component (h : D.valid c) (e : ℝ) (z : Rect c) :
    let x := D.B.backX z.1 z.2
    let y := D.B.backY z.1 z.2
    let v := D.flow c e E
    z.2.val * (v z).1 + z.1.val * (v z).2 = e * D.scale * D.metric * D.ℓ * D.component E x y := by
  intro x y v
  obtain ⟨hx,hy,_⟩ := image h z
  have ht := D.B.chart_dot h.1 x y (D.velocity e E x y)
  change D.B.X x y = _ at hx
  change D.B.Y x y = _ at hy
  rw [hx,hy,← coordinates h e E z] at ht
  refine ht.trans ?_
  have h₁ := D.conduction
  have h₂ := D.gradient
  have h₃ := D.length
  have h₄ := D.norm_pos x y
  simp only [velocity,scale,metric,component]
  field_simp
  unfold norm
  ring

end Drive

end Fusion.Geometry
