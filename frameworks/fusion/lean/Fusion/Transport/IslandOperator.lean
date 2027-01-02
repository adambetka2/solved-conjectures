module

public import Fusion.Transport.IslandRegularity

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {u v : Test} {k θ : ℝ} {f g : ℝ → ℝ}

theorem orbit_smooth (hu : ContDiff ℝ 2 u) (x y : ℝ) : ContDiff ℝ 2 (orbit x y u) :=
  hu.comp ((contDiff_const.mul contDiff_id.exp).prodMk (contDiff_const.mul contDiff_id.neg.exp))

theorem diagonal_smooth (hu : ContDiff ℝ 2 u) (x y i : ℝ) : ContDiff ℝ 2 (diagonal x y i u) :=
  hu.comp ((contDiff_const.add contDiff_id).prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_id)))

private theorem path_add (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    deriv (f+g) 0 = deriv f 0 + deriv g 0 ∧
    deriv (deriv (f+g)) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 := by
  have he : deriv (f+g) = deriv f + deriv g := funext fun t =>
    deriv_add (hf.differentiable (by decide) t) (hg.differentiable (by decide) t)
  rw [he]
  exact ⟨rfl,deriv_add ((deriv_smooth hf).differentiable one_ne_zero 0)
    ((deriv_smooth hg).differentiable one_ne_zero 0)⟩

private theorem path_scale (hf : ContDiff ℝ 2 f) (c : ℝ) :
    deriv (c • f) 0 = c * deriv f 0 ∧
    deriv (deriv (c • f)) 0 = c * deriv (deriv f) 0 := by
  have he : deriv (c • f) = fun t => c * deriv f t := funext fun t =>
    deriv_const_mul c (hf.differentiable (by decide) t)
  rw [he]
  exact ⟨rfl,deriv_const_mul c ((deriv_smooth hf).differentiable one_ne_zero 0)⟩

theorem generator_add (k θ : ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (z : Rect S) :
    generator k θ (u+v) z = generator k θ u z + generator k θ v z := by
  have ho : orbit z.1 z.2 (u+v) = orbit z.1 z.2 u + orbit z.1 z.2 v := rfl
  have hd (i : ℝ) : diagonal z.1 z.2 i (u+v) = diagonal z.1 z.2 i u + diagonal z.1 z.2 i v := rfl
  have ha := path_add (orbit_smooth hu z.1 z.2) (orbit_smooth hv z.1 z.2)
  have he (i : ℝ) := path_add (diagonal_smooth hu z.1 z.2 i) (diagonal_smooth hv z.1 z.2 i)
  simp only [generator,parallel,perpendicular,ho,hd,ha.2,ha.1,(he _).2,(he _).1]
  ring

theorem generator_scale (k θ : ℝ) (hu : ContDiff ℝ 2 u) (c : ℝ) (z : Rect S) :
    generator k θ (c • u) z = c * generator k θ u z := by
  have ho : orbit z.1 z.2 (c • u) = c • orbit z.1 z.2 u := rfl
  have hd (i : ℝ) : diagonal z.1 z.2 i (c • u) = c • diagonal z.1 z.2 i u := rfl
  have ha := path_scale (orbit_smooth hu z.1 z.2) c
  have he (i : ℝ) := path_scale (diagonal_smooth hu z.1 z.2 i) c
  simp only [generator,parallel,perpendicular,ho,hd,ha.2,ha.1,(he _).2,(he _).1]
  ring

theorem generator_const (k θ c : ℝ) (z : Rect S) : generator k θ (fun _ => c) z = 0 := by
  have ho : orbit z.1 z.2 (fun _ => c) = fun _ => c := rfl
  have hd (i : ℝ) : diagonal z.1 z.2 i (fun _ => c) = fun _ => c := rfl
  simp [generator,parallel,perpendicular,ho,hd]

theorem generator_floor (ha : admissible S k θ) (hu : ContDiff ℝ 2 u) (z : Rect S)
    (h : IsLocalMin u (point z)) : 0 ≤ generator k θ u z := by
  have ho : IsLocalMin (orbit z.1 z.2 u) 0 := by
    let l (t : ℝ) := (z.1.val * exp t,z.2.val * exp (-t))
    have hc : Continuous l := by unfold l; fun_prop
    rw [show point z = l 0 by simp [l,point]] at h
    exact h.comp_continuous hc.continuousAt
  have hd (i : ℝ) : IsLocalMin (diagonal z.1 z.2 i u) 0 := by
    let l (t : ℝ) := (z.1.val+t,z.2.val+i*t)
    have hc : Continuous l := by unfold l; fun_prop
    rw [show point z = l 0 by simp [l,point]] at h
    exact h.comp_continuous hc.continuousAt
  have hs := directional_min (orbit_smooth hu z.1 z.2).continuous ho
  have ht (i : ℝ) := directional_min (diagonal_smooth hu z.1 z.2 i).continuous (hd i)
  obtain ⟨hh,hp,_⟩ := metric_range ha.1.le ha.2.1 ha.2.2.1
    (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)
  have hr : 0 < strength k θ z.1 z.2 := one_div_pos.mpr hp
  simp only [generator,parallel,perpendicular,hs.1,(ht 1).1,mul_zero,add_zero,sub_zero]
  exact add_nonneg (mul_nonneg (mul_pos hh hr).le hs.2) (mul_nonneg (sq_nonneg _)
    (div_nonneg (add_nonneg (ht _).2 (mul_nonneg hh.le (ht _).2)) (by norm_num)))

end Island

end Fusion.Transport
