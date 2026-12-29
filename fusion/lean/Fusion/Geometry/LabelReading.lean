module

public import Fusion.Geometry.PlateReading
public import Fusion.Geometry.Calibration

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport

def ProbeClass (A : ℝ) (g : ℝ → ℝ) : Prop :=
  g 0 = 0 ∧ ∀ x y, |x| ≤ A → |y| ≤ A → |g x - g y| ≤ |x-y|

namespace Detector

variable (J : Detector)

def transform (g : ℝ → ℝ) (q : J.Counts) : ℝ := ∑ i, q i * g (J.weight i)

def compatible (q p : J.Counts) (s : ℝ) : Prop :=
  0 ≤ s ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) + s = 1 ∧ J.distance q p ≤ J.ε

def lower (g : ℝ → ℝ) (p : J.Counts) (s : ℝ) : ℝ :=
  (∑ i, p i * g (J.weight i-J.bias)) + s*g (-J.A)

def upper (g : ℝ → ℝ) (p : J.Counts) (s : ℝ) : ℝ :=
  (∑ i, p i * g (J.weight i+J.bias)) + s*g J.A

def lit (D : Hardware) (V : ℝ) (B : Magnet) (f : J.Channel → Spot) (x : ℝ) : Prop :=
  |x| ≤ D.P.R ∧ ∀ i, J.possible D V B (f i) ∧ J.optimal D B (f i).seen = i

def response (D : Hardware) (f : J.Channel → Spot) (x : ℝ) (p : J.Counts) (s : ℝ)
    (g : ℝ → ℝ) : ℝ :=
  (∑ i, p i * g (D.P.R * (f i).z)) + s*g (x*D.C.Q)

end Detector

def LabelReadingTarget : Prop :=
  (∀ A : ℝ, 0 < A → ProbeClass A (fun x => x^2/(2*A))) ∧
  ∀ (D : Hardware) (S : Section) (K V : ℝ), D.legFits S K V →
    D.planeError S K V < D.planeDistance S → ∀ c : Cell, c.R = D.P.R → c.Q = D.C.Q →
      ∀ F : Flux c, F.total = 1 → ∀ J : Detector, J.A = D.P.R * D.C.Q →
        ∀ (P : Camera c) (lids : Bool) q, P.report D S K V J F lids q →
          let p := P.counts D K V J F lids
          let s := if lids then 0 else F.escape
          J.compatible q p s ∧ ∀ g, ProbeClass J.A g →
            let m := F.output (fun z => g (z.1*z.2))
            |J.transform g q-m| ≤ Camera.charge J F lids ∧
            (Monotone g → J.lower g p s ≤ m ∧ m ≤ J.upper g p s)

def LabelCalibrationTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (K V : ℝ), D.legFits S K V →
    D.planeError S K V < D.planeDistance S → ∀ k ∈ Ioc 0 K, ∀ A Z u,
      S.state S.M A Z → |u| ≤ S.I → ∀ J : Detector, J.A = D.P.R * D.C.Q → J.δ < J.A →
        let B := Magnet.mk k S.M A Z u
        ∀ q p s, J.compatible q p s → ∀ η, 0 < η →
          ∃ f x h y, J.lit D V B f x ∧ J.lit D V B h y ∧
            ∀ g, ProbeClass J.A g → Monotone g →
              J.response D f x p s g = J.lower g p s ∧
              J.response D h y p s g ∈ Icc (J.upper g p s-η) (J.upper g p s)

end Fusion.Geometry
