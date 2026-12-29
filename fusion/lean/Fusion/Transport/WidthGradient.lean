module

public import Fusion.Transport.HingeWidth

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {v : Flow S} {k θ β Ω R Q K ρ l x y ε : ℝ}

theorem thick_path (S : Cell) (ρ ε x y i : ℝ) :
    deriv (diagonal x y i (thickening S ρ ε)) 0 =
      2*ρ*inset S (x,y)*((-4*x^3)*pad S.Q y + pad S.R x*(-4*y^3*i)) := by
  have hh := (diagonal_smooth (inset_smooth S) x y i).differentiable (by decide)
  have he := ((((hh 0).hasDerivAt.fun_pow 2).const_mul ρ).const_add ε).deriv
  have hx := ((pad_smooth S.R).differentiable (by decide) (x+0)).hasDerivAt.comp 0
    ((hasDerivAt_id' 0).const_add x)
  have hy := ((pad_smooth S.Q).differentiable (by decide) (y+i*0)).hasDerivAt.comp 0
    (((hasDerivAt_id' 0).const_mul i).const_add y)
  have hd : deriv (diagonal x y i (inset S)) 0 =
      (-4*x^3)*pad S.Q y + pad S.R x*(-4*y^3*i) := by
    refine (hx.fun_mul hy).deriv.trans ?_
    simp only [Function.comp_apply,pad_first,mul_zero,add_zero,mul_one]
  rw [hd,show diagonal x y i (inset S) 0 = inset S (x,y) by simp [diagonal]] at he
  refine he.trans ?_
  norm_num
  ring

theorem inset_gradient (hx : |x| ≤ R) (hy : |y| ≤ Q) :
    4*x^2*pad Q y ≤ insetSlope R Q := by
  have hh := mul_le_mul (sq_le_sq.mpr (hx.trans (le_abs_self _))) (pad_range hy).2
    (pad_range hy).1 (sq_nonneg _)
  unfold insetSlope
  linarith only [hh,show 0 ≤ Q^2*R^4 by positivity]

theorem thick_gentle (hp : 0 < ρ) (hs : 8*ρ*insetCap S.R S.Q*insetSlope S.R S.Q ≤ 1)
    (ε : ℝ) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    gentle (thickening S ρ ε) x y := by
  let A := 2*ρ*inset S (x,y)*(4*x^2*pad S.Q y)
  let B := 2*ρ*inset S (x,y)*(4*y^2*pad S.R x)
  obtain ⟨hl,hu⟩ := inset_range hx hy
  have h₁ := (pad_range hx).1
  have h₂ := (pad_range hy).1
  have h₃ : 4*y^2*pad S.R x ≤ insetSlope S.R S.Q := by
    simpa only [insetSlope,add_comm] using inset_gradient hy hx
  have hc : 0 ≤ 2*ρ*insetCap S.R S.Q := by unfold insetCap; positivity
  have ha : A ≤ 1/4 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*ρ))
      (inset_gradient hx hy) (by positivity) hc).trans (by linarith only [hs])
  have hb : B ≤ 1/4 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*ρ))
      h₃ (by positivity) hc).trans (by linarith only [hs])
  have ha' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold A; positivity) ha 2) (sq_nonneg x)
  have hb' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold B; positivity) hb 2) (sq_nonneg y)
  have he (i : ℝ) : deriv (diagonal x y i (thickening S ρ ε)) 0 = -A*x-B*i*y := by
    rw [thick_path]
    unfold A B
    ring
  rw [gentle,he,he]
  linarith only [ha',hb',sq_nonneg x,sq_nonneg y]

theorem thick_run (k θ ρ ε : ℝ) (v : Flow S) (z : Rect S) :
    moving k θ v (thickening S ρ ε) z =
      ρ*(2*inset S (point z)*moving k θ v (inset S) z + 2*dissipation k θ (inset S) z) := by
  let f (x : ℝ) := x^2
  have hf : ContDiff ℝ 2 f := contDiff_id.pow 2
  have hh : deriv f = fun x => 2*x := by funext x; simp [f]
  have hu : ContDiff ℝ 2 (fun p => f (inset S p)) := hf.comp (inset_smooth S)
  have ht : thickening S ρ ε = (fun _ => ε) + ρ • (fun p => f (inset S p)) := rfl
  rw [ht,moving_add _ _ _ contDiff_const (cmp_scale hu ρ),moving_const,zero_add,
    moving_scale _ _ _ hu,moving_profile _ _ _ (inset_smooth S) hf,hh]
  simp


theorem thick_budget (ha : admissible S k θ) (hv : limited v (β+Ω)) (hp : 0 < ρ)
    (he : 0 < ε) (hh : ε ≤ ρ*(insetCap S.R S.Q)^2)
    (hc : 16*ρ^2*(insetCap S.R S.Q)^3*capacity S (β+Ω) ≤ S.a^2) (z : Rect S) :
    -(S.a^2/4)*(z.1.val^2+z.2.val^2) ≤
      thickening S ρ ε (point z)*moving k θ v (thickening S ρ ε) z := by
  let G := inset S (point z)
  let I := insetCap S.R S.Q
  let s := z.1.val^2+z.2.val^2
  let M := capacity S (β+Ω)
  let W := thickening S ρ ε (point z)
  have hg := inset_range (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)
  have h₀ : 0 ≤ G := hg.1
  have h₁ : G ≤ I := hg.2
  have hi := h₀.trans h₁
  have hw : 0 < W := thick_pos S hp he _
  have hw' : W ≤ 2*ρ*I^2 := by
    change ε+ρ*G^2 ≤ _
    change ε ≤ ρ*I^2 at hh
    linarith only [hh,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2) hp.le]
  have hz : 0 ≤ s := by unfold s; positivity
  have hm : 0 < M := capacity_positive S hv.1
  have hl : -M*s ≤ moving k θ v (inset S) z := inset_lower ha hv z
  have hs : W*G ≤ 2*ρ*I^2*I := mul_le_mul hw' h₁ h₀ (by positivity)
  have hd := diffusion_positive ha (inset S) z
  change 16*ρ^2*I^3*M ≤ S.a^2 at hc
  rw [thick_run]
  change -(S.a^2/4)*s ≤ W*(ρ*(2*G*moving k θ v (inset S) z+2*dissipation k θ (inset S) z))
  linarith only [mul_le_mul_of_nonneg_right hc hz,
    mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ ρ*M*s),
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ W*ρ*G),
    mul_nonneg (by positivity : 0 ≤ W*ρ) hd]

theorem thick_rate (ha : admissible S k θ) (hv : limited v (β+Ω)) {ζ : ℝ} (hz : transverse v ζ)
    (hp : 0 < ρ) (he : 0 < ε) (hh : ε ≤ ρ*(insetCap S.R S.Q)^2)
    (hs : 8*ρ*insetCap S.R S.Q*insetSlope S.R S.Q ≤ 1)
    (hc : 16*ρ^2*(insetCap S.R S.Q)^3*capacity S (β+Ω) ≤ S.a^2) (t : ℝ) (z : Rect S) :
    -hingeRate S k ζ*(z.1.val^2+z.2.val^2) ≤
      moving k θ v (expandHinge t (thickening S ρ ε)) z :=
  expanded_floor ha hz (thick_smooth _ _ _) (thick_pos S hp he) z
    (thick_gentle hp hs ε (abs_le.mpr z.1.property) (abs_le.mpr z.2.property))
    (thick_budget ha hv hp he hh hc z) t

end Island

end Fusion.Transport
