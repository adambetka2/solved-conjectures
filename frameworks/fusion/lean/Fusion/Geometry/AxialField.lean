module

public import Fusion.Geometry.PotentialField
public import Fusion.Transport.IslandMetric

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Transport Island

namespace Magnet

theorem chart_axial (B : Magnet) (hk : 0 < B.k) (x y u : ℝ) :
    let a := B.k^2 * (B.X x y + B.Y x y)^3 / 2
    B.chartRate x y (u * (-B.V x y),u * B.U x y) =
      (u * (B.Y x y-a),u * (B.X x y-a)) := by
  intro a
  obtain ⟨hu,hv⟩ := B.velocity x y hk
  have hh := B.cosine_sq x y hk
  unfold heightSq at hh
  have ha : u * (-B.V x y) + B.m * (u * B.U x y) =
      -u * ((B.X x y - B.Y x y - B.h x y * (B.X x y + B.Y x y))/2) := by
    linear_combination -u*hv
  have hb : u * B.U x y - B.m * (u * (-B.V x y)) =
      u * ((B.X x y - B.Y x y + B.h x y * (B.X x y + B.Y x y))/2) := by
    linear_combination u*hu
  simp only [chartRate,ha,hb,a]
  ext <;> linear_combination (u*(B.X x y + B.Y x y)/2)*hh

end Magnet

namespace Drive

variable {D : Drive} {c : Cell} {e : ℝ} (g : ℝ)

theorem axial_point (h : D.valid c) (e : ℝ) (z : Rect c) :
    let v := D.flow c e (axialField g)
    let ω := D.scale * g / D.ℓ
    let a := D.B.k ^ 2 * (z.1.val + z.2.val)^3 / 2
    let r := strength D.B.k D.θ z.1 z.2
    v z = (e * ω * r * (z.2 - a), e * ω * r * (z.1 - a)) ∧
      across v z = e * ω * r * normSq D.B.k z.1 z.2 := by
  intro v ω a r
  let x := D.B.backX z.1 z.2
  let y := D.B.backY z.1 z.2
  obtain ⟨hx,hy,_⟩ := image h z
  have hp := (chart_values h z).2
  have hm : e * D.C / (D.κ * D.G * D.norm x y) * g = e * ω * r := by
    have := D.length
    unfold r ω scale
    rw [←hp]
    change e * D.C / (D.κ * D.G * D.norm x y) * g =
      e * (D.C / (D.κ * D.G * D.ℓ) * g / D.ℓ) * (D.ℓ ^ 2 / D.norm x y)
    field_simp
  have hu : D.velocity e (axialField g) x y =
      (e*ω*r * (-D.B.V x y),e*ω*r * D.B.U x y) := by
    rw [←hm]
    ext <;> simp only [velocity,axialField] <;> ring
  have hv : v z = (e * ω * r * (z.2 - a), e * ω * r * (z.1 - a)) := by
    rw [show v z = D.B.chartRate x y (D.velocity e (axialField g) x y) from
      coordinates h e _ z,hu,D.B.chart_axial h.1]
    simp only [x,y,hx,hy,a]
  refine ⟨hv,?_⟩
  simp only [across,hv,normSq,a]
  ring

end Drive

end Fusion.Geometry
