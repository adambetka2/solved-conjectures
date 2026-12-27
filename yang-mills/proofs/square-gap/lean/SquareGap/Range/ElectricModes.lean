module

public import SquareGap.Range.ElectricLinks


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

variable {p q : Vertex × Dir × Dir} {e : Edge} {b : ℝ}

lemma freeze_integral (hb : 0 ≤ b) (hp : p ∈ faces) (X : Site)
    (s : Finset Edge) (hs : s ⊆ links p) :
    (∫ Y, face p (freeze s X Y) * bare b X Y ∂ν) = su2Mean b ^ s.card * face p X := by
  have ct (t : Finset Edge) : Continuous (fun Y => face p (freeze t X Y) * bare b X Y) :=
    ((face_cont p).comp (freeze_cont _ _)).mul (bare_row _ _)
  induction s using Finset.induction_on with
  | empty =>
    have l (Y : Site) : freeze ∅ X Y = X := by funext e; simp [freeze]
    simp_rw [l,integral_const_mul,bare_one]
    simp
  | insert e s he ih =>
    rw [card_insert_of_notMem he,pow_succ',mul_assoc, ← ih ((subset_insert _ _).trans hs),
      integral_link e (ct (insert e s)),integral_link e (ct s),← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (freeze_link hb hp (hs (mem_insert_self _ _)) he X))

lemma face_bare (hb : 0 ≤ b) (hp : p ∈ faces) (X : Site) :
    (∫ Y, face p Y * bare b X Y ∂ν) = su2Mean b ^ 4 * face p X := by
  have h := freeze_integral hb hp X (links p) (subset_refl _)
  have e (Y : Site) : face p (freeze (links p) X Y) = face p Y := by
    have q (i) (hi : i ∈ links p) : freeze (links p) X Y i = Y i := by
      simp only [freeze,ite_eq_left hi]
    simp only [face,spPlaqHol]
    rw [q _ (by simp [links]), q _ (by simp [links]),
      q _ (by simp [links]), q _ (by simp [links])]
  simp_rw [e, links_card hp] at h
  exact h

def through (b : ℝ) (f : Site → ℝ) (X : Site) : ℝ := ∫ Y, f Y * electric b X Y ∂ν

lemma through_cont (b : ℝ) {f : Site → ℝ} (hf : Continuous f) : Continuous (through b f) :=
  cp ((hf.comp continuous_snd).mul (electric_cont b))

instance gauge_sigma : SigmaFinite gauge := by infer_instance

lemma through_gauge (b : ℝ) {f : Site → ℝ} (hf : Continuous f)
    (inv : ∀ (g : GaugeRect 4 4 4) Y, f (gaugeAct g Y) = f Y) (X : Site) :
    through b f X = ∫ Y, f Y * bare b X Y ∂ν := by
  have h (g : GaugeRect 4 4 4) :
      (∫ Y, f Y * bare b X (gaugeAct g Y) ∂ν) = ∫ Y, f Y * bare b X Y ∂ν := by
    let l (e : Edge) := g e.1
    let r (e : Edge) := (g (stepVertexRect e.1 e.2))⁻¹
    have m (Y : Site) : piMulEquiv l r Y = gaugeAct g Y := rfl
    have a := (measurePreserving_piHaar_mul l r).integral_comp' (fun Y => f Y * bare b X Y)
    simp_rw [m,inv] at a
    exact a
  have c : Continuous (fun p : Site × GaugeRect 4 4 4 => f p.1 * bare b X (gaugeAct p.2 p.1)) :=
    (hf.comp continuous_fst).mul ((bare_row b X).comp (continuous_gaugeAct_swap _ _ _))
  change (∫ Y, f Y * (∫ g, bare b X (gaugeAct g Y) ∂gauge) ∂ν) = _
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (ci c)]
  simp only [h,integral_const,probReal_univ,one_smul]

lemma through_one (b : ℝ) (X : Site) : through b (fun _ => 1) X = 1 := by
  rw [through_gauge b continuous_const (fun _ _ => rfl)]
  simp only [one_mul,bare_one]

lemma through_face (hb : 0 ≤ b) (hp : p ∈ faces) (X : Site) :
    through b (face p) X = su2Mean b ^ 4 * face p X :=
  (through_gauge b (face_cont _) (fun g X => face_gauge p X g) _).trans (face_bare hb hp _)

lemma through_action (hb : 0 ≤ b) (X : Site) :
    through b spAction X = su2Mean b ^ 4 * spAction X := by
  have c := row_cont (k := electric b) (electric_cont b) X
  unfold through
  simp_rw [← sum_faces,sum_mul]
  rw [integral_finsetSum (f := fun p Y => face p Y * electric b X Y) _
    (fun p _ => ci ((face_cont _).mul c)),Finset.mul_sum]
  exact sum_congr rfl fun _ hp => through_face hb hp X

end Results.YMSquareBound.Range.Cubic
