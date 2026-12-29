module

public import Fusion.Transport.BentSource

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {u : Test} {k θ : ℝ}

theorem derivatives_at_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (fun z => deriv (f z) 0) ∧ Continuous (fun z => deriv (deriv (f z)) 0) := by
  let g (p : E × ℝ) (t : ℝ) := f p.1 t
  have hg : ContDiff ℝ 2 (Function.uncurry g) :=
    hf.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  have he : ContDiff ℝ 1 (Function.uncurry (fun z => deriv (f z))) :=
    hg.fderiv_apply contDiff_snd (contDiff_const (c := (1:ℝ))) le_rfl
  exact ⟨he.continuous.comp (continuous_id.prodMk continuous_const),
    (he.fderiv_apply (contDiff_const (c := (0:ℝ))) (contDiff_const (c := (1:ℝ)))
      (n := 0) (by simp)).continuous⟩

theorem perpendicular_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Test} {x y k : E → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hk : Continuous k) :
    Continuous (fun z => perpendicular (k z) (f z) (x z) (y z)) := by
  have hd (i : ℝ) : ContDiff ℝ 2
      (Function.uncurry fun z => diagonal (x z) (y z) i (f z)) :=
    hf.comp (contDiff_fst.prodMk (((hx.comp contDiff_fst).add contDiff_snd).prodMk
      ((hy.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))))
  obtain ⟨h₁,h₂⟩ := derivatives_at_zero (hd 1)
  have h₃ := (derivatives_at_zero (hd (-1))).2
  have hh : Continuous (fun z => heightSq (k z) (x z) (y z)) :=
    continuous_const.sub ((hk.pow 2).mul ((hx.continuous.add hy.continuous).pow 2))
  exact ((h₃.add (hh.mul h₂)).div_const _).sub
    (((hk.pow 2).mul (hx.continuous.add hy.continuous)).mul h₁)

theorem generator_continuous (ha : admissible S k θ) (hu : ContDiff ℝ 2 u) :
    Continuous (generator (S := S) k θ u) := by
  have hp : Continuous (@point S) := continuous_fst.subtypeVal.prodMk continuous_snd.subtypeVal
  have hd : ContDiff ℝ 2
      (Function.uncurry fun z : ℝ × ℝ => orbit z.1 z.2 u) :=
    hu.comp ((contDiff_fst.fst.mul contDiff_snd.exp).prodMk
      (contDiff_fst.snd.mul contDiff_snd.neg.exp))
  obtain ⟨h₁,h₂⟩ := derivatives_at_zero hd
  have he := perpendicular_continuous (f := fun _ : ℝ × ℝ => u) (k := fun _ => k)
    (hu.comp contDiff_snd) contDiff_fst contDiff_snd continuous_const
  have hx : Continuous (fun z : Rect S => z.1.val) := continuous_fst.subtypeVal
  have hy : Continuous (fun z : Rect S => z.2.val) := continuous_snd.subtypeVal
  have hh : Continuous (fun z : Rect S => heightSq k z.1 z.2) :=
    continuous_const.sub (continuous_const.mul ((hx.add hy).pow 2))
  have hr : Continuous (fun z : Rect S => strength k θ z.1 z.2) := by
    refine continuous_const.div ?_ fun z => (metric_range ha.1.le ha.2.1 ha.2.2.1
      (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)).2.1.ne'
    unfold Geometry.normSq
    fun_prop
  have hb := (hx.pow 2).sub (hy.pow 2)
  have hc : Continuous (fun z : Rect S => change k θ z.1 z.2) :=
    ((continuous_const.mul hb).mul hr).sub
      (((continuous_const.mul (hr.pow 2)).mul (hh.pow 2)).mul hb)
  exact (((hh.mul hr).mul (h₂.comp hp)).add (hc.mul (h₁.comp hp))).add
    (continuous_const.mul (he.comp hp))

end Island

end Fusion.Transport
