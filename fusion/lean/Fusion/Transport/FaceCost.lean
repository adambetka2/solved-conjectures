module

public import Fusion.Transport.FaceWeight

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry Set

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K l x y R Q : ℝ} {f g : ℝ → ℝ}

def faceJet (Ω K : ℝ) (f g : ℝ → ℝ) (z : Parameters) : ℝ :=
  let k := z.1.1
  let x := z.2.1
  let y := z.2.2
  let u := deriv f x*g y
  let v := f x*deriv g y
  let w := deriv f x*deriv g y
  let p := deriv (deriv f) x*g y
  let q := f x*deriv (deriv g) y
  |x^2*p+y^2*q-2*x*y*w+x*u+y*v| + 5*|x*u-y*v| +
    K^2*|(1-k^2*(x+y)^2/2)*(p+q)-k^2*(x+y)^2*w-k^2*(x+y)*(u+v)| +
    Ω*|y*u+x*v|

def facePeak (R Q Ω K : ℝ) (f g : ℝ → ℝ) : ℝ :=
  max 1 (sSup (faceJet Ω K f g '' domain R Q 0))

def faceScale (R Q Ω K l : ℝ) : ℝ :=
  max (facePeak R Q Ω K (leading l) (inner Q l))
      (facePeak R Q Ω K (inner R l) (leading l))/(l/2)^2

theorem face_scale_pos (R Q Ω K : ℝ) (hl : 0 < l) : 0 < faceScale R Q Ω K l := by
  unfold faceScale facePeak
  positivity

theorem face_jet_continuous (Ω K : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    Continuous (faceJet Ω K f g) := by
  have hf₀ := hf.continuous
  have hg₀ := hg.continuous
  have hf₁ := (deriv_smooth hf).continuous
  have hg₁ := (deriv_smooth hg).continuous
  have hf₂ := (deriv_smooth hf).continuous_deriv le_rfl
  have hg₂ := (deriv_smooth hg).continuous_deriv le_rfl
  unfold faceJet
  fun_prop

theorem face_jet_bound (Ω K : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ha : admissible S k θ) (z : Rect S) :
    faceJet Ω K f g ((k,0),(z.1,z.2)) ≤ facePeak S.R S.Q Ω K f g := by
  have hc : IsCompact (domain S.R S.Q 0) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have he : ((k,(0:ℝ)),(z.1.val,z.2.val)) ∈ domain S.R S.Q 0 :=
    ⟨⟨⟨ha.1.le,(le_div_iff₀ (add_pos S.span S.depth)).mpr ha.2.1⟩,le_rfl,le_rfl⟩,
      z.1.property,z.2.property⟩
  exact (le_csSup (hc.bddAbove_image (face_jet_continuous Ω K hf hg).continuousOn)
    (mem_image_of_mem _ he)).trans (le_max_right _ _)

private theorem component_bound {a t h c u v w z : ℝ} (hh : |h| ≤ 1) (hc : |c| ≤ 5)
    (ha : a^2 ≤ K^2) (ht : |t| ≤ Ω) :
    -( |u|+5*|v|+K^2*|w|+Ω*|z|) ≤ h*u+c*v+a^2*w+t*z := by
  have h₁ := mul_le_mul_of_nonneg_right hh (abs_nonneg u)
  have h₂ := mul_le_mul_of_nonneg_right hc (abs_nonneg v)
  have h₃ := mul_le_mul_of_nonneg_right ha (abs_nonneg w)
  have h₄ := mul_le_mul_of_nonneg_right ht (abs_nonneg z)
  rw [← abs_mul] at h₁ h₂ h₄
  rw [← abs_of_nonneg (sq_nonneg a),← abs_mul] at h₃
  linarith only [h₁,h₂,h₃,h₄,neg_le_abs (h*u),neg_le_abs (c*v),neg_le_abs (a^2*w),neg_le_abs (t*z)]

theorem face_gradient (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ha : admissible S k θ) (ha' : S.a ≤ K) (he : |e| = 1) (hb : 0 ≤ β) (ho : |ω| ≤ Ω)
    (h : ∀ x y, 0 ≤ e*orientRate f g x y) (z : Rect S) :
    -facePeak S.R S.Q Ω K f g ≤ moving k θ (swirl S k θ e β ω) (tensor f g) z := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have h₀ := gain_pos ha z
  have hh : |heightSq k z.1 z.2*strength k θ z.1 z.2| ≤ 1 := by
    obtain ⟨hl,hu,_,ht⟩ := metric_range ha.1.le ha.2.1 ha.2.2.1 hx hy
    have hu' : 0 < strength k θ z.1 z.2 := one_div_pos.mpr hu
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left hu'.le (height_range ha.1.le ha.2.1 hx hy).2).trans ht
  have ht : |e*ω*gain k θ z.1 z.2| ≤ Ω := by
    rw [abs_mul,abs_mul,he,one_mul,abs_of_pos h₀]
    exact (mul_le_of_le_one_right (abs_nonneg _) (gain_range ha z).2).trans ho
  have hd := mul_nonneg (mul_nonneg hb h₀.le) (h z.1 z.2)
  refine (neg_le_neg (face_jet_bound Ω K hf hg ha z)).trans ?_
  unfold faceJet
  dsimp only
  refine ((component_bound hh (shear_rate ha le_rfl z).2 (pow_le_pow_left₀ S.layer.le ha' 2) ht).trans
    (le_add_of_nonneg_right hd)).trans_eq ?_
  rw [moving,generator_tensor k θ hf hg,tensor_advection _ hf hg,swirl_form]
  unfold operate orientRate
  ring

theorem face_income (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ha : admissible S k θ) (ha' : S.a ≤ K) (hl : 0 < l) (ht : F.turns k θ e β ω Ω)
    (hm : ∀ x y, 0 ≤ e*orientRate f g x y)
    (hn : ∀ z, 0 ≤ tensor f g z)
    (hz : ∀ x y, x^2+y^2 < (l/2)^2 → tensor f g (x,y) = 0)
    (hc : facePeak S.R S.Q Ω K f g ≤ faceScale S.R S.Q Ω K l*(l/2)^2)
    (hi : bentInput S k (fun x y => tensor f g (x,y)) = 1) :
    1-F.output (tensor f g) ≤ faceScale S.R S.Q Ω K l * F.weighted := by
  have hu := tensor_smooth hf hg
  have hh (z : Rect S) : -faceScale S.R S.Q Ω K l*(z.1.val^2+z.2.val^2) ≤
      moving k θ (swirl S k θ e β ω) (tensor f g) z := by
    have hp := face_scale_pos S.R S.Q Ω K hl
    rcases lt_or_ge (z.1.val^2+z.2.val^2) ((l/2)^2) with h | h
    · refine (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (by positivity)).trans
        (moving_floor ha _ hu z ?_)
      exact Filter.Eventually.of_forall fun x => (hz _ _ h).le.trans (hn x)
    rw [neg_mul]
    exact (neg_le_neg (hc.trans (mul_le_mul_of_nonneg_left h hp.le))).trans
      (face_gradient hf hg ha ha' ht.1 ht.2.1 ht.2.2.1 hm z)
  obtain ⟨hj,ho⟩ := ht.2.2.2 (tensor f g) hu
  have he := integral_mono (F.weighted_integrable.const_mul _) hj hh
  rw [integral_const_mul] at he
  change -faceScale S.R S.Q Ω K l*F.weighted ≤ _ at he
  rw [hi] at ho
  linarith only [he,ho]

theorem leader_weight (ha : admissible S k θ) (ha' : S.a ≤ K) (hl : 0 < l)
    (hp : S.insidePad k l) (ht : F.turns k θ e β ω Ω) :
    1-F.leader e ≤ faceScale S.R S.Q Ω K l * F.weighted := by
  have he := ht.1
  have hx := leading_output hl F
  have hy := pad_forward hl hp
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl | rfl
  · rw [Flux.leader,ite_eq_left rfl]
    refine (sub_le_sub_left hx.1 _).trans (face_income (leading_smooth l) (inner_smooth S.Q l)
      ha ha' hl ht (fun x y => by rw [one_mul]; exact forward_rate _ hl x y)
      (fun z => mul_nonneg (leading_bound _ _).1 (inner_bound _ _ _).1) ?_ ?_ hy.1)
    · intro x y h
      have hh : x < l/2 := by nlinarith only [h,hl,sq_nonneg y]
      rw [tensor,(leading_flat hl hh).1,zero_mul]
    · rw [faceScale,div_mul_cancel₀ _ (by positivity)]
      exact le_max_left _ _
  · rw [Flux.leader,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1)]
    refine (sub_le_sub_left hx.2 _).trans (face_income (inner_smooth S.R l) (leading_smooth l)
      ha ha' hl ht (fun x y => by rw [neg_one_mul]; exact neg_nonneg.mpr (upward_rate _ hl x y))
      (fun z => mul_nonneg (inner_bound _ _ _).1 (leading_bound _ _).1) ?_ ?_ hy.2)
    · intro x y h
      have hh : y < l/2 := by nlinarith only [h,hl,sq_nonneg x]
      rw [tensor,(leading_flat hl hh).1,mul_zero]
    · rw [faceScale,div_mul_cancel₀ _ (by positivity)]
      exact le_max_right _ _

end Island

end Fusion.Transport
