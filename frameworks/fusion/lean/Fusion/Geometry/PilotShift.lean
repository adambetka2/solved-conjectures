module

public import Fusion.Geometry.BiasFlow
public import Fusion.Geometry.PilotRange

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Pilot

open Set Real Transport Island

open MeasureTheory CellTest Strip

variable {W : ScanRange} {T : Rig} {D : Limits} {s : State} {p : Trial T} {F : Flux T.c}
    {β η j C L h x y z u b : ℝ} {φ ψ : ℝ → ℝ}

variable {ω K : ℝ} {B : FlightBox}

def readingBand (T : Rig) (β ω C : ℝ) (F : Flux T.c) (φ : ℝ → ℝ) : Prop :=
  |β*(Transport.trace F.plus (fun z => blend β φ (part T.c.Q z)) - base T β) -
    (response T*ω+share T φ)| ≤ C/β

theorem split_reading (β : ℝ) (F : Flux T.c) (hf : Continuous φ) :
    Transport.trace F.plus (fun z => blend β φ (part T.c.Q z)) =
      Strip.ideal F + (1/β)*Transport.trace F.plus (fun z => φ (part T.c.Q z)) := by
  have hc : Continuous (part T.c.Q) := by unfold part; fun_prop
  rw [←trace_scale,Strip.ideal,←trace_add F.plus (g := fun z => (1/β)*φ (part T.c.Q z)) hc
    (continuous_const.mul (hf.comp hc))]
  simp only [blend,div_eq_inv_mul,mul_one]

theorem scaled_cost (hβ : 0 < β) (hh : |x - (y+z/β)| ≤ C/β^2) :
    |β*(x-y)-z| ≤ C/β := by
  rw [show β*(x-y)-z = β*(x-(y+z/β)) by field_simp; ring,
    abs_mul,abs_of_pos hβ]
  exact (mul_le_mul_of_nonneg_left hh hβ.le).trans_eq (by field_simp)

theorem reading_cost (hb : B.contains T.c T.E.B.k T.E.θ)
    (ht : T.ready) (hβ : 1 ≤ β) (hw : |ω| ≤ B.Ω) (hf : T.runs 1 β ω F)
    (he : shape b L φ) (hl : 0 ≤ L) (hu : b ≤ u) (hp : 0 ≤ u)
    (hC : 0 < C) (hi : |Strip.ideal F - center T β ω| ≤ C/β^2)
    (hc : 1-load F.plus ≤ C/β^2) (hk : β*F.weighted ≤ K) :
    readingBand T β ω (C+u*C+tariff B u L*K) F φ := by
  have ha := zero_lt_one.trans_le hβ
  have hs := scaled_cost (z := response T*ω) (y := base T β) ha hi
  have hh := shift_price hb ht ha.le hw hf he hl hu
  have hh' : 0 ≤ tariff B u L :=
    mul_nonneg (add_nonneg (drift_nonneg B) (by positivity)) (mul_nonneg hp hl)
  have hc' : 1-load F.plus ≤ C/β :=
    hc.trans (div_le_div_of_nonneg_left hC.le ha (by nlinarith only [hβ]))
  have he' := hh.trans (add_le_add (mul_le_mul_of_nonneg_left hc' hp)
    (mul_le_mul_of_nonneg_left ((le_div_iff₀' ha).mpr hk) hh'))
  unfold readingBand
  rw [split_reading β F he.1.continuous]
  let q := Transport.trace F.plus (fun z => φ (part T.c.Q z))
  change |β*(Strip.ideal F+1/β*q-base T β)-(response T*ω+share T φ)| ≤ _
  rw [show β*(Strip.ideal F+1/β*q-base T β)-(response T*ω+share T φ) =
    (β*(Strip.ideal F-base T β)-response T*ω)+(q-share T φ) by field_simp; ring]
  exact (abs_add_le _ _).trans ((add_le_add hs he').trans_eq (by ring))

theorem thermal_cap (hb : B.contains T.c T.E.B.k T.E.θ)
    (ht : T.ready) (hβ : 0 < β) (hw : |ω| ≤ B.Ω) (hf : T.runs 1 β ω F)
    (hk : β*F.weighted ≤ K) (hp : 0 ≤ u) (hc : 1-load F.plus ≤ C/β)
    {μ : Landing T.c} (hg : calibrated T β u F μ φ) {t : ℝ} (hh : t ∈ Icc (0:ℝ) 1) :
    temperature μ φ t ≤ ambient T.c T.E.B.k t + (u+C+driftCost B*K)/β := by
  have he := F.moving_total hf
  have hl := captured he
  have h₁ := (thermal_power he hg hh).2.2
  have h₂ := (run_shift ht hβ.le hf hh).1
  have h₃ := mul_le_of_le_one_right (by positivity : 0 ≤ u/β) hl
  have ha : 0 ≤ F.weighted := integral_nonneg (fun _ => by positivity)
  have h₄ := mul_le_mul (advective_le hb hw) ((le_div_iff₀' hβ).mpr hk) ha (drift_nonneg B)
  rw [add_div,add_div,mul_div_assoc]
  linarith only [(abs_le.mp h₁).2,h₂,h₃,h₄,hl,hc]

theorem reference_estimate (ht : T.ready) (hβ : 0 < β)
    (h : ∀ ρ μ r, 0 ≤ ρ → calibrated T β ρ F μ r → Strip.budget T F μ r β ω ρ C) :
    1-load F.plus ≤ C/β^2 ∧ |Strip.ideal F-center T β ω| ≤ C/β^2 := by
  obtain ⟨⟨μ,hμ⟩,h₁,_⟩ := (reception T ht).2 F β 0 hβ le_rfl
  obtain ⟨hh,hp,_⟩ := h 0 μ (resistor T) le_rfl (h₁ μ hμ)
  rw [ideal_right ht hμ,zero_div,zero_add] at hp
  exact ⟨hh,hp⟩

end Fusion.Geometry.Pilot
