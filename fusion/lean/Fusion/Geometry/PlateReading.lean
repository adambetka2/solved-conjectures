module

public import Fusion.Geometry.Detector
public import Fusion.Transport.DriftTest

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set MeasureTheory Transport

structure Survey where
  actual : Magnet
  model : Magnet
  tolerance : ℝ

namespace Survey

variable (T : Survey) (D : Hardware) (S : Section) (K V σ : ℝ)

def valid : Prop :=
  T.actual.k ∈ Ioc 0 K ∧ T.model.k = T.actual.k ∧
  T.actual.m = S.M ∧ T.model.m = S.M ∧
  S.state S.M T.actual.A T.actual.Z ∧ |T.actual.u| ≤ S.I ∧
  S.state S.M T.model.A T.model.Z ∧ |T.model.u| ≤ S.I ∧ 0 ≤ T.tolerance

def adjusted (y : ℝ) : ℝ :=
  let Z := T.model.center D.C.D σ
  Z + max (-D.stripHeight K V) (min (D.stripHeight K V) (y-Z))

def reading (y : ℝ) : ℝ :=
  σ * D.P.R * T.model.register D.C.D D.P.R σ (T.adjusted D K V σ y)

def bound : ℝ :=
  D.P.R * D.labelError V + D.P.R * D.upperSlope S K V *
    (T.tolerance + |T.model.center D.C.D σ - T.actual.center D.C.D σ|) +
    (D.stripHeight K V + K^2 * D.phaseLength S K V ^ 3 / 3) *
      |T.model.translation - T.actual.translation|

end Survey

def PlateReadingTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (K V : ℝ), D.legFits S K V →
    D.planeError S K V < D.planeDistance S → ∀ T : Survey, T.valid S K →
      ∀ σ, |σ| = 1 →
        Continuous (T.reading D K V σ) ∧ Monotone (fun y => σ * T.reading D K V σ y) ∧
        ∀ z y y', D.reaches V T.actual σ z y → |y'-y| ≤ T.tolerance →
          |T.reading D K V σ y' - σ*D.P.R*z| ≤ T.bound D S K V σ

structure Camera (c : Cell) where
  survey : Survey
  up : Landing c
  down : Landing c
  read : ℝ → ℝ → ℝ

namespace Camera

variable {c : Cell} (P : Camera c) (D : Hardware) (S : Section) (K V : ℝ)
  (J : Detector) (F : Flux c)

def calibrated : Prop :=
  P.survey.valid S K ∧ D.lands V P.survey.actual 1 F P.up ∧
    D.lands V P.survey.actual (-1) F P.down ∧
    ∀ σ : ℝ, |σ| = 1 → P.survey.bound D S K V σ ≤ J.δ ∧
      Measurable (P.read σ) ∧ ∀ y, |P.read σ y-y| ≤ P.survey.tolerance

def counts (lids : Bool) : J.Counts :=
  J.bins P.up (fun z => P.survey.reading D K V 1 (P.read 1 z.2)) +
    J.bins P.down (fun z => P.survey.reading D K V (-1) (P.read (-1) z.2)) +
    if lids then J.bins F.high (fun z => c.Q*z.val) + J.bins F.low (fun z => -c.Q*z.val)
    else 0

def charge (lids : Bool) : ℝ :=
  J.allowance + if lids then 0 else J.span * F.escape

def report (lids : Bool) (q : J.Counts) : Prop :=
  P.calibrated D S K V J F ∧ J.distance q (P.counts D K V J F lids) ≤ J.ε

end Camera

def CameraTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (K V : ℝ), D.legFits S K V →
    D.planeError S K V < D.planeDistance S → ∀ c : Cell, c.R = D.P.R → c.Q = D.C.Q →
      ∀ F : Flux c, F.total = 1 →
        (∀ T : Survey, T.valid S K → ∀ σ, |σ| = 1 → ∃ μ, D.lands V T.actual σ F μ) ∧
        ∀ J : Detector, J.A = D.P.R * D.C.Q →
          ∀ (P : Camera c) (lids : Bool) q, P.report D S K V J F lids q →
            |J.score q - F.labelMoment| ≤ Camera.charge J F lids ∧
            ∀ G : Flux c, G.total = 1 → ∀ (P' : Camera c) (lids' : Bool) r,
              P'.report D S K V J G lids' r →
                F.reading G ((J.score q-J.score r)/2)
                  ((Camera.charge J F lids + Camera.charge J G lids')/2)

end Fusion.Geometry
