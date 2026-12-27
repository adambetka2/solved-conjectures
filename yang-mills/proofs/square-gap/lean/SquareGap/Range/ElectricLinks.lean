module

public import SquareGap.Range.FaceOrthogonal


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

def bare (b : ℝ) (X Y : Site) := ∏ e : Edge, Sheet.density b (X e) (Y e)

def freeze (s : Finset Edge) (X Y : Site) : Site := fun i => if i ∈ s then Y i else X i

lemma freeze_cont (s : Finset Edge) (X : Site) : Continuous (freeze s X) := by
  refine continuous_pi fun e => ?_
  unfold freeze
  by_cases h : e ∈ s
  · simp only [ite_eq_left h]
    exact continuous_apply _
  simp only [ite_eq_right h]
  exact continuous_const

lemma bare_cont (b : ℝ) : Continuous (fun p : Site × Site => bare b p.1 p.2) :=
  by
    refine continuous_finsetProd _ fun e _ => ?_
    have h : Continuous (fun X : Site => X e) := continuous_apply _
    exact (Sheet.density_cont b).comp ((h.comp continuous_fst).prodMk (h.comp continuous_snd))

lemma bare_row (b : ℝ) (X : Site) : Continuous (bare b X) :=
  row_cont (k := bare b) (bare_cont b) X

lemma bare_one (b : ℝ) (X : Site) : (∫ Y, bare b X Y ∂ν) = 1 := by
  unfold bare ν spaceHaar piHaar
  rw [integral_fintype_prod_eq_prod (fun e => Sheet.density b (X e))]
  simp only [Sheet.density_integral,prod_const_one]

lemma framed_mean {φ : SU2 → SU2} (h : Sheet.Frame φ) (hb : 0 ≤ b) (x : SU2) :
    (∫ u, SU2.normTrace (φ u) * Sheet.density b x u ∂su2Haar) =
      su2Mean b * SU2.normTrace (φ x) := by
  have r : ∀ u, Sheet.density b (φ x) (φ u) = Sheet.density b x u := by
    intro u
    rw [Sheet.density,Sheet.density,h.rigid]
  have e := h.haar (fun u => SU2.normTrace u * Sheet.density b (φ x) u)
  simp_rw [r] at e
  rw [e]
  rcases hb.eq_or_lt with h'|h'
  · subst b
    simp [Ball.mean_zero,Sheet.density,Sheet.single_zero,integral_su2Haar_normTrace]
  have m := Sheet.average_dot h' (φ x) 1
  simpa only [Sheet.average,Sheet.dot_trace,inv_one,mul_one] using m

lemma bare_update (b : ℝ) (X Y : Site) (e : Edge) (u : SU2) :
    bare b X (Function.update Y e u) =
      Sheet.density b (X e) u * ∏ d ∈ univ.erase e, Sheet.density b (X d) (Y d) := by
  rw [bare,← mul_prod_erase _ _ (mem_univ e),Function.update_self]
  congr 1
  exact prod_congr rfl fun d hd => by rw [Function.update_of_ne (mem_erase.mp hd).1]

lemma freeze_update (s : Finset Edge) (hn : e ∉ s) (X Y : Site) (u : SU2) :
    freeze (insert e s) X (Function.update Y e u) = Function.update (freeze s X Y) e u ∧
      freeze s X (Function.update Y e u) = freeze s X Y := by
  constructor <;> funext d <;> by_cases h : d = e <;> simp [h,hn,freeze]

lemma freeze_link (hb : 0 ≤ b) (hp : p ∈ faces) (he : e ∈ links p)
    {s : Finset Edge} (hn : e ∉ s) (X Y : Site) :
    (∫ u, face p (freeze (insert e s) X (Function.update Y e u)) *
      bare b X (Function.update Y e u) ∂su2Haar) =
      su2Mean b * ∫ u, face p (freeze s X (Function.update Y e u)) *
        bare b X (Function.update Y e u) ∂su2Haar := by
  have q : Function.update (freeze s X Y) e (X e) = freeze s X Y := by
    simpa only [show freeze s X Y e = X e by simp [freeze,hn]] using
      Function.update_eq_self e (freeze s X Y)
  have k := framed_mean (hol_frame hp he (freeze s X Y)) hb (X e)
  rw [q] at k
  change (∫ u, face p (Function.update (freeze s X Y) e u) *
    Sheet.density b (X e) u ∂su2Haar) = su2Mean b * face p (freeze s X Y) at k
  simp_rw [(fun u => (freeze_update s hn X Y u).1),(fun u => (freeze_update s hn X Y u).2),
    bare_update,← mul_assoc,integral_mul_const,k,integral_const_mul,Sheet.density_integral,mul_one]
  ring

end Results.YMSquareBound.Range.Cubic
