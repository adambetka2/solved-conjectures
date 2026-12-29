module

public import Fusion.Transport.IslandBalance
public import Fusion.Transport.CollectorBalance
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry Gate Filter Topology

variable {R Q ρ k θ x y α : ℝ}

def level (α t : ℝ) : ℝ :=
  (1-step (2*t/α-1))*α+step (2*t/α-1)*t

theorem level_smooth (α : ℝ) : ContDiff ℝ 2 (level α) := by
  have he : ContDiff ℝ 2 (fun t => step (2*t/α-1)) :=
    step_smooth.comp (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)
  exact ((contDiff_const.sub he).mul contDiff_const).add (he.mul contDiff_id)

theorem level_eq (ha : 0 < α) (hx : α ≤ x) : level α x = x := by
  have h : 1 ≤ 2*x/α-1 := by rw [le_sub_iff_add_le,le_div_iff₀ ha]; linarith
  simp [level,step_one h]

theorem level_pos (ha : 0 < α) (x : ℝ) : 0 < level α x := by
  rcases le_or_gt α x with h | h
  · rw [level_eq ha h]
    exact ha.trans_le h
  rcases le_or_gt (2*x) α with h' | h'
  · have he := sub_nonpos.mpr ((div_le_one ha).mpr h')
    simpa [level,step_zero he] using ha
  have hx : 0 < x := by linarith
  have he := mul_nonneg (sub_nonneg.mpr (step_range (2*x/α-1)).2) (sub_nonneg.mpr h.le)
  unfold level
  linarith only [hx,he]

def smoothWeight (k θ x y : ℝ) : ℝ :=
  (1+θ*Geometry.normSq k x y)/√(level (1/2) (heightSq k x y))

def length (k θ R Q ρ x y : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..(log Q - logBand R ρ y), smoothWeight k θ (x*exp (-t)) (y*exp t)

def fraction (R Q ρ σ k θ x y : ℝ) : ℝ :=
  Gate.cutoff (R*Q) ρ (x*y) * pick Q ρ σ x * length k θ R Q ρ x y /
    level (ρ/(32*(R*Q))) (length k θ R Q ρ x y + length k θ Q R ρ y x)

def test (R Q ρ σ k θ : ℝ) : Test := fun z => fraction R Q ρ σ k θ z.1 z.2

theorem weight_symm (k θ x y : ℝ) : smoothWeight k θ x y = smoothWeight k θ y x := by
  simp only [smoothWeight,heightSq,Geometry.normSq,add_comm x y,add_comm (x^2) (y^2)]

theorem weight_actual (hk : 0 ≤ k) (hc : k*(R+Q) ≤ 1/2)
    (hx : |x| ≤ R) (hy : |y| ≤ Q) (θ : ℝ) :
    smoothWeight k θ x y = lineWeight k θ x y := by
  rw [smoothWeight,lineWeight,level_eq (by norm_num) ((by norm_num : (1:ℝ)/2 ≤ 3/4).trans
    (height_range hk hc hx hy).1)]

theorem length_actual (hr : 0 < R) (hq : 0 < Q) (hk : 0 ≤ k) (hc : k*(R+Q) ≤ 1/2)
    (hρ : 0 < ρ) (hx : |x| ≤ R) (hy : |y| ≤ Q) (hy' : y ≠ 0)
    (ht : ρ ≤ 4*R*|y|) (θ : ℝ) : length k θ R Q ρ x y = curvedCrossing k θ Q x y := by
  rw [length,curvedCrossing,(logBand_near hr hρ ht).eq_of_nhds]
  refine intervalIntegral.integral_congr fun t ht' => ?_
  rw [Set.uIcc_of_le (log_distance hy hy')] at ht'
  obtain ⟨hl,hu⟩ := orbit_inside hq hx hy' ht'
  exact weight_actual hk hc hl hu θ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K T X Y : E → ℝ}

theorem weight_smooth (hk : ContDiff ℝ 2 K) (hθ : ContDiff ℝ 2 T)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) :
    ContDiff ℝ 2 (fun z => smoothWeight (K z) (T z) (X z) (Y z)) := by
  have hh : ContDiff ℝ 2 (fun z => heightSq (K z) (X z) (Y z)) :=
    contDiff_const.sub ((hk.pow 2).mul ((hx.add hy).pow 2))
  have hs : ContDiff ℝ 2 (fun z => Geometry.normSq (K z) (X z) (Y z)) := by
    unfold Geometry.normSq
    fun_prop
  have he (z : E) := level_pos (by norm_num : (0:ℝ) < 1/2) (heightSq (K z) (X z) (Y z))
  exact (contDiff_const.add (hθ.mul hs)).div
    (((level_smooth (1/2)).comp hh).sqrt (fun z => (he z).ne'))
    (fun z => (sqrt_pos_of_pos (he z)).ne')

theorem length_smooth (R Q ρ : ℝ) (hk : ContDiff ℝ 2 K) (hθ : ContDiff ℝ 2 T)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) :
    ContDiff ℝ 2 (fun z => length (K z) (T z) R Q ρ (X z) (Y z)) := by
  let d (z : E) := log Q - logBand R ρ (Y z)
  have hd : ContDiff ℝ 2 d := contDiff_const.sub ((logBand_smooth R ρ).comp hy)
  let f (z : E) (t : ℝ) := smoothWeight (K z) (T z) (X z*exp (-t)) (Y z*exp t)
  have ht : ContDiff ℝ 2 (fun p : E × ℝ => p.2*d p.1) := contDiff_snd.mul (hd.comp contDiff_fst)
  have he : ContDiff ℝ 2 (fun p : E × ℝ => f p.1 (p.2 * d p.1)) :=
    weight_smooth (hk.comp contDiff_fst) (hθ.comp contDiff_fst)
      ((hx.comp contDiff_fst).mul ht.neg.exp) ((hy.comp contDiff_fst).mul ht.exp)
  have hh : (fun z => length (K z) (T z) R Q ρ (X z) (Y z)) =
      (fun z => d z * ∫ t in (0:ℝ)..1, f z (t*d z)) := by
    funext z
    simpa only [smul_eq_mul,zero_mul,one_mul,length,f,d] using
      (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (f z) (d z)).symm
  rw [hh]
  exact hd.mul (he.parametric_intervalIntegral (n := 2))

theorem fraction_smooth (hr : 0 < R) (hq : 0 < Q) (hρ : 0 < ρ) (σ : ℝ)
    (hk : ContDiff ℝ 2 K) (hθ : ContDiff ℝ 2 T) (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) :
    ContDiff ℝ 2 (fun z => fraction R Q ρ σ (K z) (T z) (X z) (Y z)) := by
  have hb := length_smooth R Q ρ hk hθ hx hy
  have hc := length_smooth Q R ρ hk hθ hy hx
  exact ((((cutoff_smooth (R*Q) ρ).comp (hx.mul hy)).mul ((pick_smooth Q ρ σ).comp hx)).mul hb).div
    ((level_smooth _).comp (hb.add hc))
    (fun z => (level_pos (by positivity : 0 < ρ/(32*(R*Q))) _).ne')

theorem test_smooth (hr : 0 < R) (hq : 0 < Q) (hρ : 0 < ρ) (σ k θ : ℝ) :
    ContDiff ℝ 2 (test R Q ρ σ k θ) :=
  fraction_smooth hr hq hρ σ contDiff_const contDiff_const contDiff_fst contDiff_snd

end Island

end Fusion.Transport
