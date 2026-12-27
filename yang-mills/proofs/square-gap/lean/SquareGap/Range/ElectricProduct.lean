module

public import SquareGap.Range.SharedModes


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

def frozen (b : ℝ) (s : Finset Edge) (F : Site → ℝ) (X : Site) :=
  ∫ Y, F (freeze s X Y) * bare b X Y ∂ν

lemma through_full (b : ℝ) (h : Continuous F)
    (k : ∀ (g : GaugeRect 4 4 4) X, F (gaugeAct g X) = F X) (X : Site) :
    through b F X = frozen b univ F X := by
  rw [through_gauge b h k]
  have e (Y : Site) : freeze univ X Y = Y := by funext i; simp [freeze]
  simp only [frozen,e]

lemma frozen_step {s : Finset Edge} (hn : e ∉ s) (hf : Continuous F) (hg : Continuous G)
    {d : ℝ} (h : ∀ X, projectLink b e F X = d * G X) (X : Site) :
    frozen b (insert e s) F X = d * frozen b s G X := by
  have ct (t : Finset Edge) {W : Site → ℝ} (hw : Continuous W) :
      Continuous (fun Y => W (freeze t X Y) * bare b X Y) :=
    (hw.comp (freeze_cont _ _)).mul (bare_row _ _)
  unfold frozen
  rw [integral_link e (ct (insert e s) hf),integral_link e (ct s hg),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with Y
  have k := h (freeze s X Y)
  unfold projectLink at k
  rw [show freeze s X Y e = X e by simp [freeze,hn]] at k
  simp_rw [(fun u => (freeze_update s hn X Y u).1),(fun u => (freeze_update s hn X Y u).2),
    bare_update,← mul_assoc,integral_mul_const,k,integral_const_mul,Sheet.density_integral,mul_one]
  ring

lemma frozen_product (hf : Continuous F) (s : Finset Edge) (d : Edge → ℝ)
    (h : ∀ i ∈ s, ∀ X, projectLink b i F X = d i * F X) (X : Site) :
    frozen b s F X = (∏ i ∈ s, d i) * F X := by
  induction s using Finset.induction_on with
  | empty =>
    have l (Y : Site) : freeze ∅ X Y = X := by funext i; simp [freeze]
    simp only [frozen,l,integral_const_mul,bare_one,prod_empty,mul_one,one_mul]
  | insert i s hi ih =>
    rw [frozen_step hi hf hf (h i (mem_insert_self _ _)),prod_insert hi,mul_assoc,
      ih (fun j hj => h j (mem_insert_of_mem hj))]

lemma through_support (hf : Continuous F)
    (inv : ∀ (g : GaugeRect 4 4 4) X, F (gaugeAct g X) = F X)
    (s : Finset Edge) (d : ℝ)
    (h : ∀ i ∈ s, ∀ X, projectLink b i F X = d * F X)
    (k : ∀ i ∉ s, Fixed i F) (X : Site) :
    through b F X = d ^ s.card * F X := by
  rw [through_full b hf inv, frozen_product hf univ (fun i => if i ∈ s then d else 1)]
  · rw [prod_ite_mem _ _ (fun _ => d),univ_inter,prod_const]
  intro i _ Y
  by_cases a : i ∈ s
  · rw [ite_eq_left a,h i a]
  rw [ite_eq_right a,one_mul,project_fixed (k i a)]

lemma through_diagonal (b : ℝ) (hp : p ∈ faces) (X : Site) :
    through b (tilePair p p) X = su2WilsonRatio b 2 ^ 4 * tilePair p p X := by
  rw [through_support (pair_cont _ _) (pair_gauge _ _) (links p) (su2WilsonRatio b 2)
    (fun i hi => split_diagonal b hp hi) (fun _ hi => fixed_pair hi hi),links_card hp]

lemma active_link (hb : 0 ≤ b) (hp : p ∈ faces) (hq : q ∈ faces)
    (h : e ∈ links p ∪ links q) (k : e ∉ links p ∩ links q) (X : Site) :
    projectLink b e (tilePair p q) X = su2Mean b * tilePair p q X := by
  rcases mem_union.mp h with a|a
  · exact split_single hb hp a (fun t => k (mem_inter.mpr ⟨a,t⟩)) X
  rw [swap_product]
  exact split_single hb hq a (fun t => k (mem_inter.mpr ⟨t,a⟩)) X

lemma inactive_link (h : e ∉ links p ∪ links q) : Fixed e (tilePair p q) :=
  fixed_pair (fun a => h (mem_union_left _ a)) (fun a => h (mem_union_right _ a))

lemma through_separate (hb : 0 ≤ b) (hp : p ∈ faces) (hq : q ∈ faces)
    (k : ¬(links p ∩ links q).Nonempty) (X : Site) :
    through b (tilePair p q) X = su2Mean b ^ 8 * tilePair p q X := by
  have u := card_union_add_card_inter (links p) (links q)
  rw [links_card hp,links_card hq,not_nonempty_iff_eq_empty.mp k,card_empty] at u
  rw [through_support (pair_cont _ _) (pair_gauge _ _) (links p ∪ links q) (su2Mean b)
    (fun i hi => active_link hb hp hq hi (fun a => k ⟨i,a⟩)) (fun _ hi => inactive_link hi),
    show (links p ∪ links q).card = 8 by omega]

end Results.YMSquareBound.Range.Cubic
