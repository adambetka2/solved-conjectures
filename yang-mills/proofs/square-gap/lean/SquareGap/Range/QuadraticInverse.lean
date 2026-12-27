module

public import SquareGap.Range.JointInverse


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

def Invert (b : ℝ) (p q : Tile) (c : ℝ) := ∃ w : Site → ℝ, Continuous w ∧
  (∀ (g : GaugeRect 4 4 4) X, w (gaugeAct g X) = w X) ∧
  through b w = tilePair p q ∧ (∫ U, w U * centeredSquare U ∂ν) = c

lemma invert_of_mul {d c : ℝ} (hd : 0 < d) (h : Continuous F)
    (inv : ∀ (g : GaugeRect 4 4 4) X, F (gaugeAct g X) = F X)
    (a : ∀ X, through b F X = d * tilePair p q X)
    (k : (∫ U, F U * centeredSquare U ∂ν) = c) : Invert b p q (c / d) := by
  refine ⟨fun X => F X / d,h.div_const _,fun g X => by simp only [inv],?_,?_⟩
  · funext X
    have e := a X
    unfold through at e ⊢
    simp_rw [div_mul_eq_mul_div,integral_div,e,mul_div_cancel_left₀ _ hd.ne']
  simp_rw [div_mul_eq_mul_div,integral_div,k]

def jointCost (b : ℝ) := ((su2WilsonRatio b 2 + 3)/32) / (su2Mean b ^ 6 * su2WilsonRatio b 2)

def pairCost (b : ℝ) (p q : Tile) :=
  if p = q then (1/16) / su2WilsonRatio b 2 ^ 4
  else if (links p ∩ links q).Nonempty then jointCost b else (1/8) / su2Mean b ^ 8

lemma inverse_pair (hb : 0 < b) (hp : p ∈ faces) (hq : q ∈ faces) :
    Invert b p q (pairCost b p q) := by
  have y := second_positive hb
  have x := Sheet.mean_pos hb
  by_cases n : p = q
  · subst q
    rw [pairCost,ite_eq_left rfl]
    exact invert_of_mul (pow_pos y _) (pair_cont _ _) (pair_gauge _ _)
      (through_diagonal b hp) (same_norm hp)
  rw [pairCost,ite_eq_right n]
  by_cases h : (links p ∩ links q).Nonempty
  · rw [ite_eq_left h,jointCost]
    obtain ⟨e,he⟩ := h
    obtain ⟨a,k⟩ := mem_inter.mp he
    exact invert_of_mul (mul_pos (pow_pos x _) y) (unmix_cont _ _ (pair_cont _ _))
      (unmix_gauge b e (pair_gauge _ _)) (through_joint hb.le hp hq n a k)
      (unmix_cost b hp hq n a k)
  rw [ite_eq_right h]
  exact invert_of_mul (pow_pos x _) (pair_cont _ _) (pair_gauge _ _)
    (through_separate hb.le hp hq h) (mixed_norm hp hq n)

lemma price_sum (hb : 0 < b) :
    192 * ((1/16) / su2WilsonRatio b 2 ^ 4 + 12 * jointCost b +
      179 * ((1/8) / su2Mean b ^ 8)) = inverseCost b := by
  have y := second_positive hb
  have x := Sheet.mean_pos hb
  unfold inverseCost jointCost
  dsimp only
  field_simp
  ring

theorem square_inverse : SquareInverse := by
  intro b hb
  have h (p q : Tile) (hp : p ∈ faces) (hq : q ∈ faces) := inverse_pair hb hp hq
  unfold Invert at h
  choose! f g using h
  have c (p : Tile) (hp : p ∈ faces) (q : Tile) (hq : q ∈ faces) :=
    (g p q hp hq).1
  refine ⟨allPairs f,all_cont c,?_,?_,?_⟩
  · intro l X
    exact sum_congr rfl fun p hp => sum_congr rfl fun q hq => (g p q hp hq).2.1 l X
  · funext X
    have ce := row_cont (k := electric b) (electric_cont b) X
    have h1 : (fun U => allPairs f U * electric b X U) =
        allPairs (fun p q U => f p q U * electric b X U) := by
      funext U
      simp only [allPairs,sum_mul]
    rw [through,h1,sum_pairs (f := fun p q U => f p q U * electric b X U)
      (fun p hp q hq => (c p hp q hq).mul ce), ← pair_sum]
    exact sum_congr rfl fun p hp => sum_congr rfl fun q hq =>
      congrFun (g p q hp hq).2.2.1 X
  rw [← price_sum hb]
  apply sum_product_pairs c
  · intro p hp
    rw [(g p p hp hp).2.2.2,pairCost,ite_eq_left rfl]
  · intro p hp q hq hn k
    rw [(g p q hp hq).2.2.2,pairCost,ite_eq_right hn,ite_eq_left k]
  intro p hp q hq hn k
  rw [(g p q hp hq).2.2.2,pairCost,ite_eq_right hn,ite_eq_right k]

end Results.YMSquareBound.Range.Cubic
