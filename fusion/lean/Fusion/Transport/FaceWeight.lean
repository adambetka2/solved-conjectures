module

public import Fusion.Transport.MergedReport
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry Filter Topology Set

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K l x y R Q : ℝ} {f g : ℝ → ℝ}

def leading (l x : ℝ) : ℝ := smoothTransition ((2*x-l)/l)

def inner (Q l y : ℝ) : ℝ := smoothTransition (gapSq Q y/l^2)

def forward (Q l : ℝ) : Test := tensor (leading l) (inner Q l)

def upward (R l : ℝ) : Test := tensor (inner R l) (leading l)

theorem leading_smooth (l : ℝ) : ContDiff ℝ 2 (leading l) :=
  smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)

theorem inner_smooth (Q l : ℝ) : ContDiff ℝ 2 (inner Q l) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow _)).div_const _)

theorem leading_zero (hl : 0 < l) (hx : x ≤ 0) : leading l x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx,hl]) hl.le)

theorem inner_zero (l : ℝ) (hx : x = Q ∨ x = -Q) : inner Q l x = 0 := by
  rcases hx with rfl | rfl <;> simp [inner,gapSq]

theorem leading_one (hl : 0 < l) (hx : l ≤ x) : leading l x = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ hl).mpr (by linarith only [hx]))

theorem inner_one (hl : 0 < l) (hy : l ≤ y) (hy' : y+l ≤ Q) : inner Q l y = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).mpr
    (by simpa only [one_mul] using pad_square hl hy hy'))

theorem leading_flat (hl : 0 < l) (hx : x < l/2) :
    leading l x = 0 ∧ deriv (leading l) x = 0 ∧ deriv (deriv (leading l)) x = 0 := by
  have he : leading l =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hx] with z hz
    exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith only [show z < l/2 from hz]) hl.le)
  exact ⟨he.eq_of_nhds,he.deriv_eq.trans (by simp),he.deriv.deriv_eq.trans (by simp)⟩

theorem leading_increases (hl : 0 < l) (x : ℝ) : 0 ≤ x*deriv (leading l) x := by
  rcases le_or_gt 0 x with hx | hx
  · have hm : Monotone (leading l) := fun _ _ h => smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith only [h]) hl.le)
    exact mul_nonneg hx hm.deriv_nonneg
  rw [(leading_flat hl (by linarith only [hl,hx] : x < l/2)).2.1,mul_zero]

theorem inner_decreases (Q l y : ℝ) : y*deriv (inner Q l) y ≤ 0 := by
  have hs : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 2)).differentiable (by decide)
  have he : HasDerivAt (fun z => gapSq Q z/l^2) (-(2*y)/l^2) y := by
    convert (((hasDerivAt_id' y).pow 2).const_sub (Q^2)).div_const (l^2) using 1
    all_goals norm_num [gapSq]
  have hd := ((hs _).hasDerivAt.comp y he).deriv
  change y*deriv (smoothTransition ∘ fun z => gapSq Q z/l^2) y ≤ 0
  rw [hd]
  have hu : 0 ≤ deriv smoothTransition (gapSq Q y/l^2) := smoothTransition.monotone.deriv_nonneg
  have hp := mul_nonneg hu (div_nonneg (sq_nonneg y) (sq_nonneg l))
  simp only [div_eq_mul_inv] at hp ⊢
  linarith only [hp]

theorem pad_forward (hl : 0 < l) (hp : S.insidePad k l) :
    bentInput S k (fun x y => forward S.Q l (x,y)) = 1 ∧
    bentInput S k (fun x y => upward S.R l (x,y)) = 1 := by
  have hu := tensor_smooth (leading_smooth l) (inner_smooth S.Q l)
  have hv := tensor_smooth (inner_smooth S.R l) (leading_smooth l)
  constructor
  · refine (S.incident_congr (hu.continuous.comp (S.bent_continuous k))
      (continuous_const (y := 1)) ?_).trans (S.incident_const _)
    intro x hx
    obtain ⟨h₁,_,h₂,h₃⟩ := hp x hx
    simp only [Function.comp_apply,tensor,leading_one hl h₁,inner_one hl h₂ h₃,one_mul]
  · refine (S.incident_congr (hv.continuous.comp (S.bent_continuous k))
      (continuous_const (y := 1)) ?_).trans (S.incident_const _)
    intro x hx
    obtain ⟨h₁,h₂,h₃,_⟩ := hp x hx
    simp only [Function.comp_apply,tensor,inner_one hl h₁ h₂,leading_one hl h₃,one_mul]

theorem leading_bound (l x : ℝ) : 0 ≤ leading l x ∧ leading l x ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem inner_bound (Q l y : ℝ) : 0 ≤ inner Q l y ∧ inner Q l y ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem leading_output (hl : 0 < l) (F : Flux S) :
    F.output (forward S.Q l) ≤ load F.plus ∧ F.output (upward S.R l) ≤ load F.high := by
  have hh (r : ℝ) : leading l r ≤ 1 := (leading_bound l r).2
  have hy (r : ℝ) := (inner_smooth r l).continuous
  have hb (x y r : ℝ) : leading l x*inner r l y ≤ 1 :=
    (mul_le_of_le_one_left (inner_bound r l y).1 (hh x)).trans (inner_bound _ _ _).2
  have he (r : ℝ) : inner r l r = 0 := inner_zero l (Or.inl rfl)
  have he' (r : ℝ) : inner r l (-r) = 0 := inner_zero l (Or.inr rfl)
  simp only [Flux.output,forward,upward,tensor,leading_zero hl (neg_nonpos.mpr S.span.le),
    leading_zero hl (neg_nonpos.mpr S.depth.le),he,he',mul_zero,zero_mul,trace_const,add_zero,zero_add]
  constructor
  · have h := trace_mono F.plus (f := fun z => leading l S.R*inner S.Q l z)
      (continuous_const.mul (hy _)) (continuous_const (y := 1)) (fun _ _ => hb _ _ _)
    rwa [trace_const,mul_one] at h
  · have h := trace_mono F.high (f := fun z => inner S.R l z*leading l S.Q)
      ((hy _).mul continuous_const) (continuous_const (y := 1))
      (fun z _ => (mul_comm _ _).le.trans (hb _ _ _))
    rwa [trace_const,mul_one] at h

def orientRate (f g : ℝ → ℝ) (x y : ℝ) : ℝ :=
  x*deriv f x*g y-y*deriv g y*f x

theorem forward_rate (Q : ℝ) (hl : 0 < l) (x y : ℝ) :
    0 ≤ orientRate (leading l) (inner Q l) x y :=
  sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (inner_decreases Q l y) (leading_bound _ _).1).trans
    (mul_nonneg (leading_increases hl x) (inner_bound _ _ _).1))

theorem upward_rate (R : ℝ) (hl : 0 < l) (x y : ℝ) :
    orientRate (inner R l) (leading l) x y ≤ 0 := by
  simp only [orientRate,sub_nonpos]
  exact sub_nonneg.mp (forward_rate R hl y x)

end Island

end Fusion.Transport
