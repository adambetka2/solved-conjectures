module

public import Fusion.Transport.RapidPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Set Classical

variable {S : Cell} {F G : Flux S} {k θ β e ω β' ω' Ω Θ K l ε : ℝ} {E : Set ℝ}

def cutPower {r : ℝ} (P : FiniteMeasure (Segment r)) (x : ℝ) (E : Set ℝ) : ℝ :=
  trace P (fun z => if x*z ∈ E then 1 else 0)

theorem cut_load {r : ℝ} (P : FiniteMeasure (Segment r)) (x : ℝ) (he : MeasurableSet E) :
    0 ≤ cutPower P x E ∧ cutPower P x E ≤ load P := by
  have hh : Continuous fun t : ℝ => x*t := continuous_const.mul continuous_id
  have hi := cut_trace P he hh
  constructor
  · exact trace_nonneg P fun t => by split <;> norm_num
  have hc := trace_integrable P (continuous_const (y := (1:ℝ)))
  have ht := integral_mono hi hc (fun z => by split <;> norm_num)
  change cutPower P x E ≤ trace P (fun _ => 1) at ht
  rwa [trace_const,mul_one] at ht

theorem Flux.on_faces (F : Flux S) (E : Set ℝ) :
    F.onLabels E = cutPower F.plus S.R E+cutPower F.minus (-S.R) E+
      cutPower F.high S.Q E+cutPower F.low (-S.Q) E := by
  simp only [onLabels,output,cutPower,mul_comm _ S.Q,mul_comm _ (-S.Q)]

theorem Flux.per_face (hf : F.turns k θ e β ω Ω) (hg : G.turns k θ e β' ω' Ω)
    (hu : 1-F.leader e ≤ ε/3) (hv : 1-G.leader e ≤ ε/3)
    (hc : ∀ E : Set ℝ, MeasurableSet E → OrdConnected E → |F.onLabels E-G.onLabels E| ≤ ε/3) :
    F.perFace G ε := by
  intro E he ho
  have ht := hc E he ho
  rw [on_faces,on_faces,abs_le] at ht
  have h₁ := F.moving_total hf.2.2.2
  have h₂ := G.moving_total hg.2.2.2
  rw [total,escape] at h₁ h₂
  obtain ⟨a,a'⟩ := cut_load F.plus S.R he
  obtain ⟨b,b'⟩ := cut_load F.minus (-S.R) he
  obtain ⟨c,c'⟩ := cut_load F.high S.Q he
  obtain ⟨d,d'⟩ := cut_load F.low (-S.Q) he
  obtain ⟨p,p'⟩ := cut_load G.plus S.R he
  obtain ⟨q,q'⟩ := cut_load G.minus (-S.R) he
  obtain ⟨r,r'⟩ := cut_load G.high S.Q he
  obtain ⟨s,s'⟩ := cut_load G.low (-S.Q) he
  change |cutPower F.plus S.R E-cutPower G.plus S.R E| ≤ ε ∧
    |cutPower F.minus (-S.R) E-cutPower G.minus (-S.R) E| ≤ ε ∧
    |cutPower F.high S.Q E-cutPower G.high S.Q E| ≤ ε ∧
    |cutPower F.low (-S.Q) E-cutPower G.low (-S.Q) E| ≤ ε
  simp only [abs_le]
  unfold leader at hu hv
  split_ifs at hu hv <;> constructor <;> repeat' first | constructor | linarith

theorem separate_report : SeparateReportTarget := by
  intro R Q Θ Ω K l m₀ w₀ ε hr hq ht ho hk hl hm hw he
  obtain ⟨D,hd,h⟩ := uniform_cuts R Q Θ Ω K m₀ w₀ (ε/3) hr hq ht ho hk hm hw (by positivity)
  let A := faceScale R Q Ω K l*rapidCap R Q Θ
  let B := max D (max (rapidFloor R Q Θ K) (A/(ε/3)))
  have hb : 0 < B := hd.trans_le (le_max_left _ _)
  have hc : D ≤ B := le_max_left _ _
  have hx : rapidFloor R Q Θ K ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hy : A/(ε/3) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,hb,?_⟩
  rintro S F G k θ e β ω β' ω' rfl rfl ha hv hc' hp hm' hu hw' hf hg hb' hb''
  have hs {P : Flux S} {t o : ℝ} (hP : P.turns k θ e t o Ω) (ht' : B ≤ t) :
      1-P.leader e ≤ ε/3 := by
    refine le_of_mul_le_mul_left ((rapid_leak hv hc' ha hl hp hP (hx.trans ht')).trans ?_) (hb.trans_le ht')
    exact (div_le_iff₀ (by positivity)).mp (hy.trans ht')
  exact Flux.per_face hf hg (hs hf hb') (hs hg hb'')
    (h S F G k θ e β ω e β' ω' rfl rfl ha hv hc' hm' hu hw' hf hg (hc.trans hb') (hc.trans hb''))

end Fusion.Transport
