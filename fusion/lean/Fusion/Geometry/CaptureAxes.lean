module

public import Fusion.Geometry.CaptureRate
public import Fusion.Geometry.SideMoment

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {c : Cell} {F : Flux c} {d : DriveRange} {v : Flow c} {M : Margins}
    {k θ β ω e b w x y q r : ℝ}

theorem oriented_run {f g : ℝ → ℝ} (he : |e| = 1) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (z : Rect c) (h : v z = swirl c k θ e b w z) :
    let p := axes e (point z)
    moving k θ v (Island.axial e f g) z =
      axisRate k θ c.a e b w f p.1 p.2+axisRate k θ c.a e (-b) w g p.2 p.1 := by
  have hh : moving k θ v (Island.axial e f g) z = moving k θ (swirl c k θ e b w) (Island.axial e f g) z := by
    simp only [moving,advection,h]
  rw [hh]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl | rfl
  · simp only [axes,Island.axial,ite_true,coordinate_run _ _ _ _ _ hf hg,point,one_mul]
  simp only [axes,Island.axial,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1),point,Prod.swap_prod_mk]
  rw [show (fun p : ℝ × ℝ => f p.2+g p.1) = fun p => g p.1+f p.2 from funext fun _ => add_comm _ _,
    coordinate_run _ _ _ _ _ hg hf,neg_one_mul,neg_neg,add_comm]

theorem oriented_frame (e : ℝ) (z : Rect c) :
    let p := axes e (point z)
    inBox c p.1 p.2 ∧ |p.1| ≤ reach c e ∧ |p.2| ≤ sideWidth c e ∧
    p.2^2+p.1^2 = z.1.val^2+z.2.val^2 := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  by_cases h : e = 1 <;> simp only [axes,point,reach,sideWidth,h,ite_false,ite_true,Prod.swap_prod_mk]
  · exact ⟨Or.inl ⟨hx,hy⟩,hx,hy,add_comm _ _⟩
  exact ⟨Or.inr ⟨hy,hx⟩,hy,hx,trivial⟩

def Margins.primary (M : Margins) (d : DriveRange) : Test :=
  Island.axial d.e (inlet M.α M.n) (fun _ => 0)

def Margins.flank (M : Margins) (c : Cell) (d : DriveRange) : Test :=
  Island.axial d.e (fun _ => 0) (sideTest M.m (sideWidth c d.e))

theorem capture_motion (ha : admissible c k θ) (hd : d.valid) (hm : M.valid)
    (hc : M.ready c d k θ) (hv : d.fits k θ v) (z : Rect c) :
    0 ≤ moving k θ v (M.primary d) z ∧ moving k θ v (M.flank c d) z ≤
      M.fee c d k*(z.1.val^2+z.2.val^2) := by
  obtain ⟨b,w,hb,hw,hh⟩ := hv z
  obtain ⟨h,hx,hy,he⟩ := oriented_frame d.e z
  have h₀ (s x y : ℝ) : axisRate k θ c.a d.e s w (fun _ => 0) x y = 0 := by simp [axisRate]
  unfold Margins.primary Margins.flank
  rw [oriented_run hd.1 (inlet_smooth hm.1 M.n) contDiff_const z hh,
    oriented_run hd.1 contDiff_const (side_regular M.m _) z hh]
  simp only [h₀,add_zero,zero_add]
  rw [← he]
  exact ⟨inlet_rate ha hd hm hc hb hw h hy,side_rate ha hd hm hc hb hw h.flip hx⟩

end Fusion.Geometry.Flight
