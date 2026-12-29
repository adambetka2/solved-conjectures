module

public import Fusion.Transport.SwirlFlow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {k θ β e ω Ω Θ x y K : ℝ}

def diagonalGap : Test := fun z => z.1^2-z.2^2

def stream (S : Cell) (e : ℝ) : Test := fun z => S.diameterSq-e*diagonalGap z

def streamRate (S : Cell) (k θ x y : ℝ) : ℝ :=
  (4*heightSq k x y*strength k θ x y-2*k^2*S.a^2)*(x^2-y^2)+2*change k θ x y*(x^2+y^2)

def streamCost (R Q K : ℝ) : ℝ := 14+K^2/(R^2+Q^2)

theorem gap_regular : ContDiff ℝ 2 diagonalGap := (contDiff_fst.pow 2).sub (contDiff_snd.pow 2)

theorem stream_regular (S : Cell) (e : ℝ) : ContDiff ℝ 2 (stream S e) :=
  contDiff_const.sub (contDiff_const.mul gap_regular)

theorem gap_run (k θ : ℝ) (v : Flow S) (z : Rect S) :
    moving k θ v diagonalGap z = streamRate S k θ z.1 z.2 +
      2*(z.1.val*(v z).1-z.2.val*(v z).2) := by
  let f (t : ℝ) := t^2
  have hf : ContDiff ℝ 2 f := contDiff_id.pow _
  have hd : deriv f = fun x => 2*x := by funext x; simp [f]
  have he (x : ℝ) : deriv (deriv f) x = 2 := by rw [hd]; simp
  have ht := tensor_smooth (f := fun _ => 1) contDiff_const hf
  have hg : diagonalGap = tensor f (fun _ => 1) + (-1:ℝ) • tensor (fun _ => 1) f := by
    funext p
    simp [diagonalGap,f,tensor,sub_eq_add_neg]
  rw [hg,moving_add k θ v (tensor_smooth hf contDiff_const) (cmp_scale ht (-1)),
    moving_scale k θ v ht]
  simp only [moving,generator_tensor k θ hf contDiff_const,
    generator_tensor k θ contDiff_const hf,tensor_advection v hf contDiff_const,
    tensor_advection v contDiff_const hf,operate,he]
  simp only [hd,deriv_const',streamRate,f]
  ring

theorem stream_run (k θ β ω : ℝ) (he : |e| = 1) (z : Rect S) :
    moving k θ (swirl S k θ e β ω) (stream S e) z =
      -(e*streamRate S k θ z.1 z.2)-2*β*gain k θ z.1 z.2*(z.1.val^2+z.2.val^2) := by
  have ht : stream S e = (fun _ => S.diameterSq) + (-e) • diagonalGap := by
    funext p
    simp [stream,sub_eq_add_neg]
  have hh : e^2 = 1 := by rw [← sq_abs,he,one_pow]
  rw [ht,moving_add k θ _ contDiff_const (cmp_scale gap_regular (-e)),
    moving_scale k θ _ gap_regular,moving_const,gap_run,swirl_form]
  ring_nf
  rw [hh]
  ring

theorem stream_range (he : |e| = 1) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    0 ≤ stream S e (x,y) ∧ stream S e (x,y) ≤ 2*S.diameterSq := by
  have hd : |e*(x^2-y^2)| ≤ S.diameterSq := by
    rw [abs_mul,he,one_mul]
    exact (abs_le.mpr ⟨by linarith only [sq_nonneg x],by linarith only [sq_nonneg y]⟩ :
      |x^2-y^2| ≤ x^2+y^2).trans (radius_span hx hy)
  unfold stream diagonalGap
  constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2]

theorem stream_cost (ha : admissible S k θ) (hm : S.a ≤ K) (z : Rect S) :
    |streamRate S k θ z.1 z.2| ≤ streamCost S.R S.Q K*(z.1.val^2+z.2.val^2) := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  obtain ⟨hh,hp,_,hr⟩ := metric_range ha.1.le ha.2.1 ha.2.2.1 hx hy
  have hr' : 0 < strength k θ z.1 z.2 := one_div_pos.mpr hp
  have hu := mul_le_mul (height_range ha.1.le ha.2.1 hx hy).2 hr hr'.le zero_le_one
  have hs := size_pos S
  have h₁ : 2*k^2*S.a^2 ≤ K^2/S.diameterSq := by
    rw [le_div_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_right (size_small ha) (sq_nonneg S.a),
      pow_le_pow_left₀ S.layer.le hm 2,sq_nonneg S.a]
  have h₂ : |4*heightSq k z.1 z.2*strength k θ z.1 z.2-2*k^2*S.a^2| ≤ 4+K^2/S.diameterSq :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
      linarith only [hu,h₁])
  have h₃ : |z.1.val^2-z.2.val^2| ≤ z.1.val^2+z.2.val^2 :=
    abs_le.mpr ⟨by linarith only [sq_nonneg z.1.val],by linarith only [sq_nonneg z.2.val]⟩
  have h₄ := mul_le_mul h₂ h₃ (abs_nonneg _) (by positivity)
  have h₅ := mul_le_mul_of_nonneg_right (shear_rate ha le_rfl z).2
    (by positivity : 0 ≤ z.1.val^2+z.2.val^2)
  unfold streamRate
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (by positivity : 0 ≤ z.1.val^2+z.2.val^2)]
  unfold streamCost
  unfold Cell.diameterSq at h₄
  linarith only [h₄,h₅]

theorem stream_bound (ha : admissible S k θ) (ht : θ ≤ Θ) (hm : S.a ≤ K) (he : |e| = 1)
    (hb : 0 ≤ β) (ω : ℝ) (z : Rect S) :
    moving k θ (swirl S k θ e β ω) (stream S e) z ≤
      (streamCost S.R S.Q K-2*β*gainFloor S.R S.Q Θ)*(z.1.val^2+z.2.val^2) := by
  have hd := stream_cost ha hm z
  have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gain_floor ha ht z)
    (by positivity : 0 ≤ 2*β)) (by positivity : 0 ≤ z.1.val^2+z.2.val^2)
  rw [stream_run _ _ _ _ he,sub_mul]
  refine sub_le_sub ((le_abs_self _).trans ?_) hi
  rwa [abs_neg,abs_mul,he,one_mul]

theorem stream_deriv (S : Cell) (e x y i : ℝ) :
    deriv (diagonal x y i (stream S e)) 0 = -2*e*(x-i*y) := by
  have h₁ := ((hasDerivAt_id' (0:ℝ)).const_add x).pow 2
  have h₂ := (((hasDerivAt_id' (0:ℝ)).const_mul i).const_add y).pow 2
  have hd := (((h₁.sub h₂).const_mul e).const_sub S.diameterSq).deriv
  refine hd.trans ?_
  norm_num
  ring

theorem stream_slope (ha : admissible S k θ) (he : |e| = 1)
    (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    |slopeCost k (stream S e) x y| ≤ 4*(x^2+y^2) := by
  obtain ⟨hl,hu⟩ := stream_range he hx hy
  have hp := height_range ha.1.le ha.2.1 hx hy
  have h₁ : |1-heightSq k x y| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hp.1,hp.2]
  have h₂ : |x^2-y^2| ≤ x^2+y^2 :=
    abs_le.mpr ⟨by linarith only [sq_nonneg x],by linarith only [sq_nonneg y]⟩
  have h₃ : |2*e*(1-heightSq k x y)*(x^2-y^2)| ≤ 2*(x^2+y^2) := by
    simp only [abs_mul,he,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_one]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) h₁).trans h₂) (by norm_num)
  have h₄ : |2*k^2*(x+y)^2*stream S e (x,y)| ≤ 2*(x^2+y^2) := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*k^2*(x+y)^2),
      mul_le_mul_of_nonneg_right (size_small ha) (sq_nonneg (x+y)),sq_nonneg (x-y)]
  rw [slopeCost,stream_deriv,stream_deriv,
    show (y-x)*(-2*e*(x- -1*y))+heightSq k x y*(y+x)*(-2*e*(x-1*y)) =
      2*e*(1-heightSq k x y)*(x^2-y^2) by ring]
  exact (abs_sub _ _).trans ((add_le_add h₃ h₄).trans_eq (by ring))

end Island

end Fusion.Transport
