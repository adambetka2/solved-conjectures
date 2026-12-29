module

public import Fusion.Geometry.ShiftCharge
public import Fusion.Geometry.ExitConcentration

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Beam

open Set Real Transport Island

open MeasureTheory CellTest Probe

variable {B : FlightBox} {c : Cell} {F G : Flux c}
    {k θ β e ω ω' x y u v p b t h δ C q s m : ℝ}

def mask {c : Cell} (e : ℝ) (f : Marks c) : Marks c :=
  if e = 1 then ((0,f.1.2),f.2) else (f.1,(0,f.2.2))

theorem off_score (F : Flux c) (e : ℝ) (f : Marks c) :
    (off F e).score f = F.score (mask e f) := by
  by_cases he : e = 1 <;> simp [off,mask,he,Flux.score,Flux.read]

theorem off_power (F : Flux c) (e : ℝ) (f : Marks c) :
    F.score (power (mask e f)) = (off F e).score (power f) := by
  rw [off_score]
  congr 1
  by_cases he : e = 1 <;> apply Prod.ext <;> apply Prod.ext <;> ext x <;>
    simp [mask,power,transform,he]

theorem off_mass (F : Flux c) (ht : F.total = 1) (e : ℝ) :
    (off F e).total = 1-F.leader e := by
  unfold Flux.total Flux.escape at ht
  by_cases he : e = 1 <;>
    simp [off,Flux.leader,he,Flux.total,Flux.escape,load] <;> simp [load] at ht <;> linarith

theorem mask_power (ht : F.turns k θ e β ω B.Ω) (hc : B.contains c k θ)
    (hb : threshold B ≤ β) {f : Marks c} (hf : ‖f‖ ≤ 1) :
    F.score (power (mask e f)) ≤ leakage B*exp (-decay B*β) := by
  have he {r : ℝ} (g : Side r) (hg : ‖g‖ ≤ ‖f‖) (x : Segment r) : (g x)^2 ≤ (1 : ℝ) := by
    have hu := (g.norm_coe_le_norm x).trans (hg.trans hf)
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hi : power f ≤ Marks.uniform c 1 :=
    ⟨⟨he _ ((norm_fst_le f.1).trans (norm_fst_le f)),
      he _ ((norm_snd_le f.1).trans (norm_fst_le f))⟩,
     ⟨he _ ((norm_fst_le f.2).trans (norm_snd_le f)),
      he _ ((norm_snd_le f.2).trans (norm_snd_le f))⟩⟩
  have hj : (off F e).score (Marks.uniform c 1) = (off F e).total := by
    simp [Flux.score,Flux.read,Marks.uniform,Flux.total,Flux.escape,load,add_assoc]
  rw [off_power]
  exact ((off F e).score_mono hi).trans (hj.le.trans ((off_mass F
    (Flux.moving_total ht.2.2.2) e).le.trans (leakage_bound hc ht hb)))

end Fusion.Geometry.Beam
