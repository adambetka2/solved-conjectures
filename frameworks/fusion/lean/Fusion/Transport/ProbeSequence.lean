module

public import Fusion.Transport.Probe
public import Fusion.Transport.ContactReport
public import Fusion.Geometry.FieldTolerance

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

theorem valid.fast (h : E.valid B) : 0 < E.β := zero_lt_one.trans_le h.1

theorem valid.field (h : E.valid B) {e : ℝ} (he : |e| = 1) (u : ℝ) :
    (E.field e u).valid :=
  ⟨he,h.fast.le,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩

theorem nominal_table (hd : E.valid B) (hb : B.contains S k θ) (ω : ℝ) :
    ∃ T : Table S, E.reference k θ ω T := by
  have hh (e j : ℝ) : ∃ F : Flux S,
      F.movingSteady k θ (swirl S k θ (if |e| = 1 then e else 1) E.β (ω+j)) :=
    (fast_flow S k θ _ E.β (ω+j) hb.2.2.2.1 (by split <;> simp_all only [abs_one])
      hd.fast.le).2.2
  choose T hT using hh
  refine ⟨T,fun e j he _ => ?_⟩
  have hf := hT e j
  rw [ite_eq_left he] at hf
  exact ⟨Flux.moving_total hf,hf⟩

theorem exact_table (hd : E.valid B) (ht : E.reference k θ ω T) : E.compatible k θ ω T := by
  have hζ := hd.2.2.2.2.2.2.2
  have hε := hd.2.2.2.2.1
  refine ⟨ω,by simpa using hζ,?_⟩
  intro e j he hj
  exact ⟨(hd.field he (ω+j)).nominal S k θ,T e j,(ht e j he hj).2,Flux.aligned_all _ _,
    by simpa using hε,fun _ _ => by simpa using hε⟩

theorem center_range (hd : E.valid B) (S : Cell) (k θ δ D : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    |E.center S k θ δ D y n| ≤ E.Ω := by
  cases n
  · rw [center,abs_zero]
    exact hd.2.1
  rw [center,update]
  split
  · rw [abs_zero]
    exact hd.2.1
  exact trim_range hd.2.1 _

def playback (E : Experiment) (k θ δ D : ℝ) (T : Table S) : ℕ → ℝ
  | 0 => 0
  | n+1 =>
      let x := E.playback k θ δ D T n
      E.update S k θ δ D n x ((T 1 (-x)).wave (E.frequency S.a δ D n) E.t)

def readings (E : Experiment) (k θ δ D : ℝ) (T : Table S) (n : ℕ) :=
  (T 1 (-E.playback k θ δ D T n)).wave (E.frequency S.a δ D n) E.t

theorem replay (E : Experiment) (k θ δ D : ℝ) (T : Table S) (n : ℕ) :
    E.center S k θ δ D (E.readings k θ δ D T) n = E.playback k θ δ D T n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [center,ih,playback]; rfl

theorem realizable (hd : E.valid B) (ht : E.compatible k θ ω T) (δ D : ℝ) (n : ℕ) :
    E.queried S k θ δ D ω (E.readings k θ δ D T) n := by
  obtain ⟨_,_,hh⟩ := ht
  have h₀ := center_range hd S k θ δ D (E.readings k θ δ D T) n
  rw [replay] at h₀
  obtain ⟨hv,G,hg,_,_,hp⟩ := hh 1 (-E.playback k θ δ D T n) abs_one
    (by rw [abs_neg]; exact h₀)
  rw [queried,replay]
  exact ⟨_,G,hv,hg,(hp _ _).trans (le_add_of_nonneg_right
    (mul_nonneg (abs_nonneg _) hd.2.2.2.2.2.1))⟩

end Experiment

end Probe

end Fusion.Transport
