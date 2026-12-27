module

public import SquareGap.Range.ElectricProduct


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

def unmix (b : ℝ) (e : Edge) (F : Site → ℝ) (X : Site) :=
  F X - (1 - su2WilsonRatio b 2) * averageLink e F X

lemma unmix_cont (b : ℝ) (e : Edge) (h : Continuous F) : Continuous (unmix b e F) :=
  h.sub (continuous_const.mul (average_cont e h))

lemma unmix_gauge (b : ℝ) (e : Edge) (h : ∀ (g : GaugeRect 4 4 4) X, F (gaugeAct g X) = F X)
    (g : GaugeRect 4 4 4) (X : Site) :
    unmix b e F (gaugeAct g X) = unmix b e F X := by
  rw [unmix,h,average_gauge e h,unmix]

lemma unmix_project (b : ℝ) (hp : p ∈ faces) (hq : q ∈ faces) (hn : p ≠ q)
    (he : e ∈ links p) (ke : e ∈ links q) (X : Site) :
    projectLink b e (unmix b e (tilePair p q)) X = su2WilsonRatio b 2 * tilePair p q X := by
  have t := split_product b hp hq hn he ke X
  have c := average_fixed e (tilePair p q)
  unfold Fixed at c
  unfold projectLink at t ⊢
  simp_rw [unmix,sub_mul (tilePair p q _),c]
  rw [integral_sub,integral_const_mul,Sheet.density_integral,t]
  · ring
  · exact ci (((pair_cont p q).comp (upd_cont _ _)).mul (Sheet.density_fixed b _))
  exact ci (continuous_const.mul (Sheet.density_fixed b _))

lemma through_joint (hb : 0 ≤ b) (hp : p ∈ faces) (hq : q ∈ faces) (hn : p ≠ q)
    (he : e ∈ links p) (ke : e ∈ links q) (X : Site) :
    through b (unmix b e (tilePair p q)) X =
      (su2Mean b ^ 6 * su2WilsonRatio b 2) * tilePair p q X := by
  have he' := mem_inter.mpr ⟨he,ke⟩
  have u := card_union_add_card_inter (links p) (links q)
  have a := common_link hp hq hn
  have c := card_pos.mpr (show (links p ∩ links q).Nonempty from ⟨e,he'⟩)
  rw [links_card hp,links_card hq] at u
  have g : ((links p ∪ links q).erase e).card = 6 := by
    rw [card_erase_of_mem (mem_union_left _ he)]
    omega
  have d (i : Edge) (hi : i ∈ univ.erase e) (Y : Site) :
      projectLink b i (tilePair p q) Y =
        (if i ∈ links p ∪ links q then su2Mean b else 1) * tilePair p q Y := by
    by_cases h : i ∈ links p ∪ links q
    · have l : i ∉ links p ∩ links q :=
        fun t => (mem_erase.mp hi).1 (card_le_one.mp a i t e he')
      rw [ite_eq_left h,active_link hb hp hq h l]
    rw [ite_eq_right h,one_mul,project_fixed (inactive_link h)]
  have cp := pair_cont p q
  rw [through_full b (unmix_cont _ _ cp) (unmix_gauge b e (pair_gauge _ _)),← insert_erase (mem_univ e),
    frozen_step (notMem_erase _ _) (unmix_cont _ _ cp) cp (unmix_project b hp hq hn he ke),
    frozen_product cp _ _ d,prod_ite_mem _ _ (fun _ => su2Mean b),erase_inter,univ_inter,prod_const,g]
  ring

lemma unmix_cost (b : ℝ) (hp : p ∈ faces) (hq : q ∈ faces) (hn : p ≠ q)
    (he : e ∈ links p) (ke : e ∈ links q) :
    (∫ U, unmix b e (tilePair p q) U * centeredSquare U ∂ν) = (su2WilsonRatio b 2 + 3)/32 := by
  simp only [unmix,sub_mul (tilePair p q _),mul_assoc]
  rw [integral_sub,integral_const_mul,mixed_norm hp hq hn,average_cost hp hq hn he ke]
  · ring
  · exact ci ((pair_cont _ _).mul square_cont)
  exact ci (continuous_const.mul ((average_cont _ (pair_cont _ _)).mul square_cont))

end Results.YMSquareBound.Range.Cubic
