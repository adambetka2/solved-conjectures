module

public import Fusion.Geometry.PlateReading
public import Fusion.Geometry.ElectricSignal

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

structure Bench where
  R : ℝ
  ℓ : ℝ
  a₀ : ℝ
  p : ℕ
  span : 0 < R
  guide : 0 < ℓ
  width : 0 < a₀

namespace Bench

variable (H : Bench)

def station : Section :=
  let R := H.R
  have h : 0 < R := H.span
  ⟨13*R/30,1/4,4*R/15+R/100,R/100,R/100,by positivity,by norm_num,by norm_num,
    by positivity,by positivity,by positivity⟩

def device : Hardware :=
  let R := H.R
  have h : 0 < R := H.span
  ⟨⟨H.p,H.a₀,R,3*R/32,R/32,H.width,h,by positivity,by positivity⟩,
    ⟨3*R,3*R,R,R/200000,R/200000,by positivity,by positivity,by positivity,
      by positivity,by linarith⟩,H.ℓ,H.guide,by dsimp; linarith⟩

def K : ℝ := 1/(50*H.R)

def θ : ℝ := H.device.coefficient H.station

def ready : Prop :=
  layer H.a₀ H.station.M ≤ H.R/100 ∧ H.θ*H.R^2 ≤ 1/40

def fit : Prop :=
  H.device.bendFits H.station H.K ∧ H.device.legFits H.station H.K 8 ∧
    H.device.planeError H.station H.K 8 < H.device.planeDistance H.station

def bank (n : ℕ) : Detector :=
  have := H.span
  ⟨n,H.R^2,H.R^2/4000,1/4000,by positivity,⟨by positivity,by nlinarith⟩,
    by constructor <;> norm_num⟩

def meter : Detector := H.bank 999

def tolerance : ℝ := H.R/100000

def setting (B : Magnet) : Prop :=
  B.k ∈ Ioc 0 H.K ∧ B.m = H.station.M ∧
    H.station.state H.station.M B.A B.Z ∧ |B.u| ≤ H.station.I

def matched (B : Magnet) (c : Cell) : Prop :=
  H.device.bendMatch H.station B.A B.Z B.u c

def surveyed (B : Magnet) (T : Survey) : Prop :=
  T.actual = B ∧ T.valid H.station H.K ∧ T.tolerance ≤ H.tolerance ∧
    |T.model.A - B.A| ≤ H.tolerance ∧ |T.model.Z - B.Z| ≤ H.tolerance ∧
      |T.model.u - B.u| ≤ H.tolerance

variable {c : Cell}

def image (B : Magnet) (F : Flux c) (q : H.meter.Counts) : Prop :=
  ∃ P : Camera c, H.surveyed B P.survey ∧ H.device.lands 8 B 1 F P.up ∧
    H.device.lands 8 B (-1) F P.down ∧
    (∀ σ, |σ| = 1 → Measurable (P.read σ) ∧ ∀ y, |P.read σ y-y| ≤ P.survey.tolerance) ∧
    H.meter.distance q (P.counts H.device H.K 8 H.meter F true) ≤ H.meter.ε

def report (B : Magnet) (v : Flow c) (F : Flux c) (q : H.meter.Counts) : Prop :=
  F.movingSteady B.k H.θ v ∧ H.image B F q

def outcome (B : Magnet) (v : Flow c) : Prop := ∃ F q, H.report B v F q

def signal (q r : H.meter.Counts) : ℝ := (H.meter.score q-H.meter.score r)/2

def decisions (k : ℝ) (v w : Flow c) (d : ℝ) : Prop :=
  (limited v (1/4000) → limited w (1/4000) → d < 7*H.R^2/4000) ∧
  (∀ ω, 1/10 ≤ ω → limited (v-crossed c k H.θ ω) (ω/5) →
    limited (w-crossed c k H.θ (-ω)) (ω/5) → 7*H.R^2/4000 < d) ∧
  (∀ ζ, Island.transverse v ζ → Island.transverse w ζ → ζ*H.R^2 ≤ c.a^2/10000 →
    d < 9*H.R^2/4000) ∧
  (∀ ω, 1/8 ≤ ω → limited v (2*ω) → limited w (2*ω) →
    Island.transverse (v-crossed c k H.θ ω) (ω/5) →
    Island.transverse (w-crossed c k H.θ (-ω)) (ω/5) → 9*H.R^2/4000 < d)

end Bench

def BenchTarget : Prop :=
  (∀ (R : ℝ) (p : ℕ), 0 < R → ∃ H : Bench, H.R = R ∧ H.p = p ∧ H.ready) ∧
  ∀ H : Bench, H.ready →
    H.fit ∧ (∀ n, (H.bank n).allowance ≤ 3*H.R^2/2000 ↔ 1000 ≤ n+1) ∧
    ∀ B, H.setting B →
      (∃ c, H.matched B c) ∧
      (∀ T, H.surveyed B T → ∀ σ, |σ| = 1 → T.bound H.device H.station H.K 8 σ ≤ H.meter.δ) ∧
      ∀ c, H.matched B c →
        Island.admissible c B.k H.θ ∧ c.reversalRange B.k H.θ ∧ B.k*c.R ≤ 1/50 ∧
        (∀ F : Flux c, ∃ q, H.image B F q) ∧
        (∀ (v : Flow c) ν, limited v ν → Continuous v → H.outcome B v) ∧
        ∀ (v w : Flow c) F G q r, H.report B v F q → H.report B w G r →
          F.reading G (H.signal q r) (3*H.R^2/2000) ∧ H.decisions B.k v w (H.signal q r)

end Fusion.Geometry
