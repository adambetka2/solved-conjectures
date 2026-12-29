module

public import Fusion.Transport.FaceReadings
public import Fusion.Transport.PlateLoss

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {k θ β e ω Ω Θ K l x y R Q a : ℝ} {f g : ℝ → ℝ}

def inBox (S : Cell) (x y : ℝ) : Prop :=
  (|x| ≤ S.R ∧ |y| ≤ S.Q) ∨ (|x| ≤ S.Q ∧ |y| ≤ S.R)

theorem inBox.flip (h : inBox S x y) : inBox S y x := by
  rcases h with h | h
  · exact Or.inr h.symm
  exact Or.inl h.symm

theorem inBox.extent (h : inBox S x y) : |x|+|y| ≤ S.R+S.Q ∧ x^2+y^2 ≤ S.diameterSq := by
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact ⟨add_le_add hx hy,radius_span hx hy⟩
  rw [add_comm,add_comm (x^2)]
  exact ⟨add_le_add hy hx,radius_span hy hx⟩

def alongRate (k θ x y : ℝ) : ℝ := heightSq k x y*strength k θ x y

def axisNoise (k θ a x y : ℝ) : ℝ :=
  alongRate k θ x y*x^2+a^2*(1-k^2*(x+y)^2/2)

def axisResidual (k θ a e ω x y : ℝ) : ℝ :=
  (alongRate k θ x y+change k θ x y)*x+e*ω*gain k θ x y*y-a^2*k^2*(x+y)

def axisSpeed (k θ a e β ω x y : ℝ) : ℝ :=
  β*gain k θ x y*x+axisResidual k θ a e ω x y

def axisRate (k θ a e β ω : ℝ) (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  axisNoise k θ a x y*deriv (deriv f) x+axisSpeed k θ a e β ω x y*deriv f x

def axial (e : ℝ) (f g : ℝ → ℝ) : Test :=
  if e = 1 then fun z => f z.1+g z.2 else fun z => f z.2+g z.1

theorem axial_smooth (e : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (axial e f g) := by
  unfold axial
  split
  · exact (hf.comp contDiff_fst).add (hg.comp contDiff_snd)
  exact (hf.comp contDiff_snd).add (hg.comp contDiff_fst)

theorem axis_flip (k θ x y : ℝ) :
    alongRate k θ y x = alongRate k θ x y ∧
    gain k θ y x = gain k θ x y ∧ change k θ y x = -change k θ x y := by
  have hh : heightSq k y x = heightSq k x y := by rw [heightSq,heightSq,add_comm y x]
  have hr : strength k θ y x = strength k θ x y := by
    unfold strength Geometry.normSq
    rw [add_comm y x,add_comm (y^2)]
  simp only [alongRate,gain,change,hh,hr,true_and]
  ring

theorem coordinate_run (k θ e β ω : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (z : Rect S) :
    moving k θ (swirl S k θ e β ω) (fun p => f p.1+g p.2) z =
      axisRate k θ S.a e (e*β) ω f z.1 z.2+axisRate k θ S.a e (-(e*β)) ω g z.2 z.1 := by
  have he : (fun p : ℝ × ℝ => f p.1+g p.2) =
      tensor f (fun _ => 1) + tensor (fun _ => 1) g := by funext p; simp [tensor]
  obtain ⟨hl,hu,hc⟩ := axis_flip k θ z.1 z.2
  rw [he,moving_add k θ _ (tensor_smooth hf contDiff_const) (tensor_smooth contDiff_const hg)]
  simp only [moving,generator_tensor k θ hf contDiff_const,generator_tensor k θ contDiff_const hg,
    tensor_advection _ hf contDiff_const,tensor_advection _ contDiff_const hg,
    operate,deriv_const',swirl_form,axisRate,axisNoise,axisSpeed,axisResidual,hl,hu,hc]
  unfold alongRate
  ring

theorem axial_lower (k θ β ω : ℝ) (he : |e| = 1) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (z : Rect S) :
    ∃ x y : ℝ, inBox S x y ∧ x^2+y^2 = z.1.val^2+z.2.val^2 ∧
      moving k θ (swirl S k θ e β ω) (axial e f g) z =
      axisRate k θ S.a e β ω f x y+axisRate k θ S.a e (-β) ω g y x := by
  have hh : inBox S z.1 z.2 := Or.inl ⟨abs_le.mpr z.1.property,abs_le.mpr z.2.property⟩
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl | rfl
  · exact ⟨_,_,hh,rfl,by simp only [axial,ite_true,coordinate_run k θ _ _ _ hf hg,one_mul]⟩
  refine ⟨_,_,hh.flip,add_comm _ _,?_⟩
  rw [axial,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1),
    show (fun p : ℝ × ℝ => f p.2+g p.1) = fun p => g p.1+f p.2 from funext fun _ => add_comm _ _,
    coordinate_run _ _ _ _ _ hg hf,neg_one_mul,neg_neg,add_comm]

end Island

end Fusion.Transport
