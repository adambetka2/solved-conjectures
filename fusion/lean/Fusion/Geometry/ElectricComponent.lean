module

public import Fusion.Geometry.ElectricSignal
public import Fusion.Geometry.ElectricError

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Transport Island

namespace Drive

variable {D : Drive} {c : Cell} {e : ℝ} (E : ElectricField)

theorem signed_across (h : D.valid c) (he : |e| = 1) (ω : ℝ) (z : Rect c) :
    let x := D.B.backX z.1 z.2
    let y := D.B.backY z.1 z.2
    let r := strength D.B.k D.θ z.1 z.2
    let b := √(heightSq D.B.k z.1 z.2)
    let s := z.1.val^2 + z.2.val^2
    |across (D.flow c e E - crossed c D.B.k D.θ (e*ω)) z| =
      |D.scale * D.metric * D.ℓ * D.component E x y - ω*b*r*s| := by
  intro x y r b s
  rw [←one_mul |D.scale * D.metric * D.ℓ * D.component E x y - ω*b*r*s|, ←he, ←abs_mul]
  congr 1
  simp only [across,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,crossed,r,b,s,x,y]
  linear_combination current_component E h e z

theorem planar_null (h : D.valid c) (he : |e| = 1)
    (hz : ∀ z : Rect c, (E (D.B.backX z.1 z.2) (D.B.backY z.1 z.2)).2.2 = 0) :
    Island.transverse (D.flow c e E) 0 ↔
      ∀ z : Rect c,
        let x := D.B.backX z.1 z.2
        let y := D.B.backY z.1 z.2
        D.B.U x y * (E x y).1 + D.B.V x y * (E x y).2.1 = 0 := by
  have he' : e ≠ 0 := by intro h₀; simp [h₀] at he
  simp only [Island.transverse, le_refl, true_and, zero_mul, abs_nonpos_iff]
  apply forall_congr'
  intro z
  let x := D.B.backX z.1 z.2
  let y := D.B.backY z.1 z.2
  have hn := (D.norm_pos x y).ne'
  simp only [across,current_component E h e z,component,hz z,zero_sub,mul_zero,add_zero,
    mul_eq_zero,he',D.scale_pos.ne',D.metric_pos.ne',D.length.ne',neg_eq_zero,div_eq_zero_iff,
    show D.norm (D.B.backX z.1 z.2) (D.B.backY z.1 z.2) ≠ 0 from hn,false_or,or_false]

end Drive

theorem electric_component : ComponentTarget := by
  intro D c e h he E
  refine ⟨?_,Drive.planar_null E h he⟩
  intro ω η
  unfold Island.transverse
  exact and_congr_right fun _ => forall_congr' fun z => by rw [Drive.signed_across E h he ω z]

end Fusion.Geometry
