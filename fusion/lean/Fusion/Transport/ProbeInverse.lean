module

public import Fusion.Transport.ProbePrice

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

namespace Probe

variable {B : FlightBox} {S : Cell} {E : Experiment} {F : Flux S}
    {k θ δ D ω ω₀ j p t h a x y u I : ℝ} {n : ℕ}

namespace Experiment

variable {T : Table S}

variable {A c : ℝ}

def resolved (E : Experiment) (S : Cell) (k θ δ D c : ℝ) (n : ℕ) :=
  let r := E.radius S.a D n
  let p := E.frequency S.a δ D n
  let P := fun u => Wave.prediction S k θ E.β u p E.t
  ∀ u v, |u| ≤ r → |v| ≤ r → u ≤ v → c*p*(v-u) ≤ E.β*(P v-P u)

theorem inverse_error (hd : E.valid B) (hD : 0 < D) (hc : 0 < c) (hδ : 0 < δ)
    (hs : E.resolved S k θ δ D c n) (hw : |ω| ≤ E.radius S.a D n)
    (he : E.β*|y-Wave.prediction S k θ E.β ω (E.frequency S.a δ D n) E.t| ≤
      c*E.frequency S.a δ D n*E.full S.a D (n+1)) :
    |ω-E.inverse S k θ δ D n y| ≤ E.full S.a D (n+1) := by
  let r := E.radius S.a D n
  let p := E.frequency S.a δ D n
  let P (u : ℝ) := Wave.prediction S k θ E.β u p E.t
  let A := insert (-r) {u : ℝ | u ∈ Set.Icc (-r) r ∧ P u ≤ y}
  let H := E.full S.a D (n+1)
  have hn : A.Nonempty := ⟨-r,Set.mem_insert _ _⟩
  have hb : BddAbove A := by
    refine ⟨r,?_⟩
    rintro u (hu|hu)
    · exact hu.le.trans (neg_le_self (abs_nonneg ω |>.trans hw))
    exact hu.1.2
  have h₀ := radius_bounds hd S.layer hD (n+1)
  have hh : 0 ≤ H := h₀.1.trans h₀.2.2
  have hp : 0 < p := (frequency_bounds hd S.layer hδ D n).1
  have hl : E.β*(P ω-y) ≤ c*p*H := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hd.fast.le) he
    rw [abs_sub_comm]
    exact le_abs_self _
  have hr : E.β*(y-P ω) ≤ c*p*H :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hd.fast.le).trans he
  have h₁ : sSup A ≤ ω+H := by
    apply csSup_le hn
    rintro u (hu|hu)
    · exact hu.le.trans ((abs_le.mp hw).1.trans (le_add_of_nonneg_right hh))
    rcases le_total u ω with ht|ht
    · exact ht.trans (le_add_of_nonneg_right hh)
    have hi : c*p*(u-ω) ≤ E.β*(P u-P ω) := hs ω u hw (abs_le.mpr hu.1) ht
    have hu' := mul_le_mul_of_nonneg_left (show P u ≤ y from hu.2) hd.fast.le
    have h₀ : u-ω ≤ H := le_of_mul_le_mul_left (by linarith only [hi,hu',hr]) (mul_pos hc hp)
    linarith only [h₀]
  have h₂ : ω-H ≤ sSup A := by
    rcases le_total (ω-H) (-r) with hi|hi
    · exact hi.trans (le_csSup hb (Set.mem_insert _ _))
    have hg : ω-H ≤ ω := sub_le_self _ hh
    have hu : |ω-H| ≤ r := abs_le.mpr ⟨hi,hg.trans (abs_le.mp hw).2⟩
    have ht : c*p*(ω-(ω-H)) ≤ E.β*(P ω-P (ω-H)) := hs _ _ hu hw hg
    have he' : P (ω-H) ≤ y := le_of_mul_le_mul_left (by linarith only [ht,hl]) hd.fast
    exact le_csSup hb (Set.mem_insert_of_mem _ ⟨abs_le.mp hu,he'⟩)
  change |ω-sSup A| ≤ H
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end Experiment

end Probe

end Fusion.Transport
