module

public import SquareGap.Range.QuadraticInverse


@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open Gromov.Quantum.ThermalScale (ci cp cp_pos)
open Finset MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Results.YMSquareBound.Range.Cubic
set_option maxRecDepth 8192

variable {p q r s : Tile} {e : Edge} {b : ℝ}
variable {F G : Site → ℝ}

lemma electric_symm (b : ℝ) (X Y : Site) : electric b X Y = electric b Y X := by
  have s : K b X Y = K b Y X := wilsonKernel_symm _ _ _ _ _ _
  rw [electric_eq,electric_eq,mul_right_comm (size b) (trial b Y)] at s
  exact mul_left_cancel₀ (mul_pos (mul_pos (size_pos b) (trial_pos b X)) (trial_pos b Y)).ne' s

def form (b : ℝ) (F G : Site → ℝ) := ∫ X, F X * through b G X ∂ν

lemma form_symmetric (b : ℝ) (hf : Continuous F) (hg : Continuous G) :
    form b F G = form b G F := by
  have c : Continuous (fun p : Site × Site =>
      F p.1 * (G p.2 * electric b p.1 p.2)) :=
    (hf.comp continuous_fst).mul ((hg.comp continuous_snd).mul (electric_cont b))
  unfold form through
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (ci c)]
  apply integral_congr_ae
  filter_upwards with Y
  apply integral_congr_ae
  filter_upwards with X
  rw [electric_symm,mul_left_comm]

def plus (F : Site → ℝ) (t : ℝ) (G : Site → ℝ) (X : Site) := F X + t * G X

lemma plus_cont (hf : Continuous F) (t : ℝ) (hg : Continuous G) :
    Continuous (plus F t G) := hf.add (continuous_const.mul hg)

lemma through_plus (b : ℝ) (hf : Continuous F) (t : ℝ) (hg : Continuous G) :
    through b (plus F t G) = plus (through b F) t (through b G) := by
  funext X
  have c := row_cont (k := electric b) (electric_cont b) X
  simp only [through,plus,add_mul,mul_assoc]
  rw [integral_add,integral_const_mul]
  · exact ci (hf.mul c)
  exact ci (continuous_const.mul (hg.mul c))

lemma prob_plus (b : ℝ) (hf : Continuous F) (t : ℝ) (hg : Continuous G) :
    probMean b (plus F t G) = probMean b F + t * probMean b G := by
  simp only [← prob_integral,plus]
  rw [integral_add,integral_const_mul]
  · exact ci hf
  exact ci (continuous_const.mul hg)

lemma form_plus (b : ℝ) {W : Site → ℝ} (hf : Continuous F) (t : ℝ) (hg : Continuous G)
    (hw : Continuous W) :
    form b (plus F t G) W = form b F W + t * form b G W := by
  simp only [form,plus,add_mul,mul_assoc]
  rw [integral_add,integral_const_mul]
  · exact ci (hf.mul (through_cont _ hw))
  exact ci (continuous_const.mul (hg.mul (through_cont _ hw)))

lemma plus_form (b : ℝ) (hf : Continuous F) (t : ℝ) (hg : Continuous G) :
    form b (plus F t G) (plus F t G) = form b F F + 2*t * form b F G + t^2 * form b G G := by
  rw [form_plus b hf t hg (plus_cont hf t hg),form_symmetric b hf (plus_cont hf t hg),
    form_symmetric b hg (plus_cont hf t hg),form_plus b hf t hg hf,form_plus b hf t hg hg,
    form_symmetric b hg hf]
  ring

lemma linear_square (d : ℝ) : (∫ U, linear d U * centeredSquare U ∂ν) = 0 := by
  simp only [linear,add_mul,one_mul,mul_assoc]
  rw [integral_add,integral_const_mul,square_zero,square_inner,mul_zero,add_zero]
  · exact ci square_cont
  exact ci (continuous_const.mul (continuous_spAction.mul square_cont))

lemma quadratic_bound (hb : 0 ≤ b) (d t : ℝ) (hf : Continuous F)
    (h : through b F = centeredSquare)
    (k : (∫ U, F U * centeredSquare U ∂ν) = inverseCost b) :
    2 * (1 + d * su2Mean b ^ 4 * probMean b spAction + t * probMean b centeredSquare) -
      (1 + d * (d * su2Mean b ^ 4) * 48 + t^2 * inverseCost b) ≤ normMean b := by
  have r := denominator hb (plus_cont (linear_cont d) t hf)
  change 2 * probMean b _ - form b (plus _ t F) (plus _ t F) ≤ _ at r
  rw [plus_form b (linear_cont _) t hf,through_plus b (linear_cont d) t hf,
    through_linear hb,h,prob_plus b (linear_cont _) _ square_cont,linear_prob] at r
  unfold form at r
  rw [through_linear hb,h,k,linear_square,linear_pair,mul_zero,add_zero] at r
  exact r

end Results.YMSquareBound.Range.Cubic
