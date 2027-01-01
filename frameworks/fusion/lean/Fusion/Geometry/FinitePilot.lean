module

public import Fusion.Geometry.PilotControl
public import Fusion.Geometry.PlateCapture

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open MeasureTheory CellTest Strip Pilot

namespace Deployment

variable (T : Rig)

def eligible : Prop :=
  T.ready ∧ T.c.reversalRange T.E.B.k T.E.θ ∧
  ∀ x, |x-T.c.d| ≤ T.c.w+T.c.b → T.c.R/6 ≤ bentX T.E.B.k x (T.c.sourceY x)

def datum : ℝ := part (T.c.R*T.c.Q) (T.c.labelInput T.E.B.k)

def field (β u : ℝ) : Flight.DriveRange := ⟨1,β,u,1,1/64⟩

def shot (β u : ℝ) (v : Flow T.c) (p : Trial T) : Prop :=
  (field β u).fits T.E.B.k T.E.θ v ∧ p.F.movingSteady T.E.B.k T.E.θ v ∧
    calibrated T β (β/10000) p.F p.μ p.r

def bounds (β u : ℝ) (p : Trial T) : Prop :=
  let q := load p.F.plus
  let a := right p.μ p.r
  let b := left p.μ p.r
  let L := response T*(|u|/8+1/50)+1/180
  0 ≤ 1-q ∧ 1-q ≤ 1/1000000 ∧ 0 ≤ a ∧ 0 ≤ b ∧ a+b = q ∧
  |β*(a-datum T)-response T*u| ≤ L ∧ |β*(b-1+datum T)+response T*u| ≤ L ∧
  ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ temperature p.μ p.r t ∧ temperature p.μ p.r t ≤ q/4 ∧
    (|u| ≤ 3/16 → temperature p.μ p.r t ≤ ambient T.c T.E.B.k t+1/400)

def readout (β ω y : ℝ) : Prop :=
  ∃ v p, shot T β ω v p ∧ |y-right p.μ p.r| ≤ 1/5000

def setting (β y : ℝ) : ℝ := -Geometry.trim (1/2) (β*(y-datum T)/response T)

def covered (β : ℝ) (p : Trial T) : Prop :=
  right p.μ p.r ≤ datum T+1/(16*β) ∧ left p.μ p.r ≤ 1-datum T+1/(16*β)

def exceeds (β ω : ℝ) (p : Trial T) : Prop :=
  (0 < ω → datum T+1/(16*β) < right p.μ p.r) ∧
  (ω < 0 → 1-datum T+1/(16*β) < left p.μ p.r)

def qualified (H : Bench) (E : Drive) : Prop :=
  H.setting E.B ∧ E.ℓ = H.ℓ ∧ H.R/5 ≤ E.B.A

end Deployment

open Deployment

def FinitePilotTarget : Prop :=
  ∀ T : Rig, eligible T → ∀ β ∈ Icc (40:ℝ) 50,
    response T ∈ Icc (1/6:ℝ) (1/3) ∧
    (∀ u, |u| ≤ 1 →
      (∃ p, shot T β u (T.drift 1 β u) p ∧ T.exactFace 1 p.F p.μ ∧ p.r = resistor T) ∧
      (∀ v, (Deployment.field β u).fits T.E.B.k T.E.θ v → Continuous v → ∃ p, shot T β u v p) ∧
      ∀ v p, shot T β u v p → Deployment.bounds T β u p) ∧
    (∀ ω, |ω| ≤ 1/2 → (∃ y, readout T β ω y) ∧ ∀ y, readout T β ω y →
      let j := Deployment.setting T β y
      |j| ≤ 1/2 ∧ |ω+j| ≤ 3/16 ∧ ∀ v p, shot T β (ω+j) v p → covered T β p) ∧
    ∀ j, |j| ≤ 1/2 → ∃ ω, |ω| = 1/2 ∧
      ∀ v p, shot T β (ω+j) v p → exceeds T β ω p

def DeploymentBenchTarget : Prop :=
  (∀ (R : ℝ) (p : ℕ), 0 < R →
    ∃ H : Bench, H.R = R ∧ H.p = p ∧ H.ready ∧
    ∀ G C κ : ℝ, 0 < G → 0 < C → 0 < κ →
      ∃ E : Drive, qualified H E ∧ E.G = G ∧ E.C = C ∧ E.κ = κ) ∧
  ∀ (H : Bench) (E : Drive), H.ready → qualified H E →
    (∃ c, H.matched E.B c) ∧ ∀ c, H.matched E.B c →
      let T : Rig := ⟨H.device,H.station,H.K,8,E,c⟩
      eligible T ∧ ∀ β ∈ Icc (40:ℝ) 50, ∀ F μ r,
        T.D.lands T.V T.E.B 1 F μ → grade r →
        (∀ y ∈ T.D.slab T.K T.V T.E.B 1, |r y - resistor T y| ≤ 1/16000) →
        calibrated T β (β/10000) F μ r

end Fusion.Geometry
