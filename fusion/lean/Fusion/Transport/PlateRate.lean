module

public import Fusion.Transport.PlateGate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K l x y R Q a r q t B A : ℝ}

def plateSlope (t B l : ℝ) : ℝ := t*l/(4*B)
def sideSlope (t B q : ℝ) : ℝ := t/(16*B*q^2)
def sideWidth (S : Cell) (e : ℝ) : ℝ := if e = 1 then S.Q else S.R
def clearance (t B l : ℝ) : ℝ := exp (-(t*l^2/(16*B)))
def pilot (e t B q l : ℝ) : Test :=
  axial e (plateGate (plateSlope t B l) l) (fun y => -1*sideGate (sideSlope t B q) q y)

theorem pilot_smooth (e t B q l : ℝ) : ContDiff ℝ 2 (pilot e t B q l) :=
  axial_smooth _ (plate_smooth _ _) (contDiff_const.mul (side_smooth _ _))

theorem side_width (e : ℝ) (S : Cell) :
    0 < sideWidth S e ∧ min S.R S.Q ≤ sideWidth S e := by
  unfold sideWidth
  split
  · exact ⟨S.depth,min_le_right _ _⟩
  exact ⟨S.span,min_le_left _ _⟩

theorem side_scale (t : ℝ) (hb : 0 < B) (hq : 0 < q) :
    16*B*sideSlope t B q*q^2 = t := by unfold sideSlope; field_simp

theorem exponent_match (t l : ℝ) (hb : 0 < B) (hq : 0 < q) :
    exp (-(sideSlope t B q*q^2*l^2)) = clearance t B l := by
  unfold sideSlope clearance
  congr 1
  field_simp

theorem paid_distance (ht : 0 ≤ t) (hb : 0 < B) (hl : 0 < l) (hq : 2*l ≤ q)
    (hx : l ≤ x) (hy : l ≤ y) (hy' : y+l ≤ q) :
    1-4*clearance t B l ≤ plateGate (plateSlope t B l) l x - sideGate (sideSlope t B q) q y := by
  have hp : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hc : 0 ≤ sideSlope t B q := by unfold sideSlope; positivity
  have hd : 0 ≤ plateSlope t B l := by unfold plateSlope; positivity
  have he : exp (-plateSlope t B l*(l/2)) ≤ clearance t B l := by
    refine exp_le_exp.mpr ?_
    unfold plateSlope
    field_simp
    linarith only [ht]
  have hv := side_small hc (pad_square hl hy hy')
  rw [exponent_match _ _ hb hp] at hv
  linarith only [plate_full hd hl hx,hv,he]

theorem pilot_input (ht : 0 ≤ t) (hb : 0 < B) (hl : 0 < l)
    (e : ℝ) (hp : S.insidePad k l) :
    1-4*clearance t B l ≤ bentInput S k (fun x y => pilot e t B (sideWidth S e) l (x,y)) := by
  refine (S.incident_const _).symm.le.trans (S.incident_compare continuous_const
    ((pilot_smooth e t B (sideWidth S e) l).continuous.comp (S.bent_continuous k)) ?_)
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp x hx
  simp only [pilot,sideWidth,axial]
  split <;> simp only [neg_one_mul,← sub_eq_add_neg]
  · exact paid_distance ht hb hl (by linarith only [h₃,h₄]) h₁ h₃ h₄
  · exact paid_distance ht hb hl (by linarith only [h₁,h₂]) h₃ h₁ h₂

theorem pad_width (hp : S.insidePad k l) (e : ℝ) : 2*l ≤ sideWidth S e := by
  have hh : |S.d-S.d| ≤ S.w+S.b := by
    rw [sub_self,abs_zero]
    exact add_nonneg S.thickness S.width.le
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp S.d hh
  unfold sideWidth
  split <;> linarith only [h₁,h₂,h₃,h₄]

theorem pilot_rate (ha : admissible S k θ) (ht : θ ≤ Θ) (hk : S.a ≤ K)
    (hf : F.turns k θ e β ω Ω) (hl : 0 < l)
    (hc : 8*plateCost S.R S.Q Ω K ≤ β*gainFloor S.R S.Q Θ*l^2)
    (hp : 2*l ≤ q) (h : inBox S x y) (hy : |y| ≤ q) :
    let t := β*gainFloor S.R S.Q Θ
    let B := diffusionCap S.R S.Q K
    let A := plateCost S.R S.Q Ω K
    let f := plateGate (plateSlope t B l) l
    let g := sideGate (sideSlope t B q) q
    (-(4*sideSlope t B q*clearance t B l*A))*(x^2+y^2) ≤
      axisRate k θ S.a e β ω f x y+axisRate k θ S.a e (-β) ω (fun z => -1*g z) y x := by
  intro t B A f g
  have hx := S.span
  have hq := S.depth
  have hh := add_pos hx hq
  have ho := (abs_nonneg _).trans hf.2.2.1
  have hr := gain_floor_pos S.R S.Q (ha.2.2.1.trans ht)
  have hn : 0 ≤ t := mul_nonneg hf.2.1 hr.le
  have hv : 0 ≤ velocityCap S.R S.Q Ω K := by unfold velocityCap; positivity
  have hb : 0 < B := by unfold B diffusionCap; positivity
  have hu : 0 < A := by change 0 < 3*B+velocityCap S.R S.Q Ω K*(S.R+S.Q); positivity
  have hm : 0 < q := lt_of_lt_of_le (by positivity) hp
  have hm' : 0 ≤ sideSlope t B q := by unfold sideSlope; positivity
  have hg (r z : ℝ) (hz : inBox S r z) : t ≤ β*gain k θ r z :=
    mul_le_mul_of_nonneg_left ((hz.regular ha ht).1.trans (hz.regular ha ht).2.1) hf.2.1
  have h₁ : 0 ≤ axisRate k θ S.a e β ω f x y := by
    refine plate_generator (by unfold plateSlope; positivity) (h.cap ha hk).1 ?_
    intro hxx
    have hz : l ≤ 2*(S.R+S.Q) := by
      linarith only [h.extent.1,hxx,le_abs_self x,abs_nonneg y]
    have h₀ : velocityCap S.R S.Q Ω K ≤ t*l/4 := by
      apply le_of_mul_le_mul_right _ hl
      change 8*(3*B+velocityCap S.R S.Q Ω K*(S.R+S.Q)) ≤ t*l^2 at hc
      linarith only [hc,hb,mul_le_mul_of_nonneg_left hz hv,mul_nonneg hv hh.le]
    have h₂ := mul_le_mul (hg x y h) hxx (by positivity) (hn.trans (hg x y h))
    have h₃ := (abs_le.mp (h.residual ha hk hf.1 hf.2.2.1)).1
    have h₄ := mul_le_mul_of_nonneg_right (h.cap ha hk).2
      (show 0 ≤ plateSlope t B l by unfold plateSlope; positivity)
    have h₅ : B*plateSlope t B l = t*l/4 := by unfold plateSlope; field_simp
    change _ ≤ B*plateSlope t B l at h₄
    unfold axisSpeed
    linarith only [h₀,h₂,h₃,h₄,h₅]
  have h₂ : 3*B+axisSpeed k θ S.a e (-β) ω y x*y ≤ A-t*y^2 := by
    have hw := (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul (h.flip.residual ha hk hf.1 hf.2.2.1)
        ((le_add_of_nonneg_left (abs_nonneg x)).trans h.extent.1) (abs_nonneg _) hv))
    change _ ≤ 3*B+velocityCap S.R S.Q Ω K*(S.R+S.Q)-t*y^2
    unfold axisSpeed
    linarith only [hw,mul_le_mul_of_nonneg_right (hg y x h.flip) (sq_nonneg y)]
  have h₃ : axisRate k θ S.a e (-β) ω g y x ≤ 4*sideSlope t B q*y^2*clearance t B l*A := by
    have hi := side_generator hn (h.flip.cap ha hk).1 (h.flip.cap ha hk).2 hm'
      (side_scale t hb hm) h₂ hu.le hl hp hy hc
    rw [exponent_match _ _ hb hm] at hi
    exact hi
  rw [axis_scale _ _ _ _ _ _ (show ContDiff ℝ 2 g from side_smooth _ _)]
  have h₄ : 0 ≤ 4*sideSlope t B q*clearance t B l*A*x^2 := by unfold clearance; positivity
  linarith only [h₁,h₃,h₄]

end Island

end Fusion.Transport
