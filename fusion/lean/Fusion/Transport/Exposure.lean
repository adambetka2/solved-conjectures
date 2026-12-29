module

public import Fusion.Transport.Boundary
public import Fusion.Geometry.Metric

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Cell

variable (S : Cell)

def floorWeight (g : ℝ) : ℝ := 1 - Geometry.penalty g S.R S.Q

def diameterSq : ℝ := S.R ^ 2 + S.Q ^ 2

def rawX : ℝ := S.incident fun x => x ^ 2

def rawY : ℝ := S.incident fun x => S.sourceY x ^ 2

def ceiling (g : ℝ) : ℝ := S.diameterSq / (4 * g ^ 2 * S.floorWeight g)

def uniformDefect (g : ℝ) : ℝ := 3 * S.ceiling g / S.N

def uniformBudget (g : ℝ) : ℝ := 2 * (1 + 3 * (S.N + S.M)) * S.ceiling g

def testX (k : ℝ) : ℝ := S.incident fun x => cosh (k * angle S.a x)

def testY (k : ℝ) : ℝ := S.incident fun x => cosh (k * angle S.a (S.sourceY x))

end Cell

namespace Coefficients

variable {S : Cell} (K : Coefficients S)

def normalized (g : ℝ) : Prop :=
  ∀ z : Rect S, K.weight z = Geometry.weight g z.1 z.2 ∧
    K.variation z = Geometry.variation g z.1 z.2

def growth (k : ℝ) : ℝ := k * ((1 - K.δ) * k - K.errorRate)

end Coefficients

namespace Flux

variable {S : Cell} (F : Flux S)

def exposure (g : ℝ) : ℝ :=
  ∫ z : Rect S, 1 - Geometry.weight g z.1 z.2 ∂(F.heat : Measure (Rect S))

def charge (g V : ℝ) : ℝ := 3 * F.exposure g + V / S.a * load F.heat

def momentCost (g V : ℝ) : ℝ :=
  2 * (F.exposure g + (S.N + S.M) * F.charge g V)

def records (e : ℝ) : Prop :=
  ∃ c : Certificate, c.plus = load F.plus ∧ c.minus = load F.minus ∧
    c.escape = F.escape ∧ c.D = S.ideal ∧ c.defect = e

def captures (E : ℝ) : Prop :=
  (1 - F.escape) * S.N ^ 2 ≤ S.M ^ 2 - S.difference + E ∧
  F.escape * S.M ^ 2 ≤ S.N ^ 2 + S.difference + E

def uniform (g : ℝ) : Prop :=
  F.exposure g ≤ S.ceiling g ∧ F.records (S.uniformDefect g) ∧ F.captures (S.uniformBudget g)

end Flux

def ExposureTarget : Prop :=
  ∀ (S : Cell) (g : ℝ), 0 < g →
    (∀ (vx vy : Rect S → ℝ) (V : ℝ), 0 ≤ V → (∀ z, |vx z| ≤ V ∧ |vy z| ≤ V) →
      ∃ K : Coefficients S, K.normalized g ∧ K.driftX = vx ∧ K.driftY = vy ∧ K.V = V ∧
        K.δ = Geometry.penalty g S.R S.Q ∧ K.χ = Geometry.peakVariation g S.R S.Q) ∧
    ∀ (K : Coefficients S) (F : Flux S), K.normalized g → F.steady K →
      0 ≤ F.exposure g ∧
      4 * g ^ 2 * S.floorWeight g * F.exposure g +
        (4 * S.a ^ 2 - 2 * (S.R + S.Q) * K.V) * load F.heat ≤ S.diameterSq - S.rawX - S.rawY ∧
      F.records (F.charge g K.V / S.N) ∧ F.captures (F.momentCost g K.V) ∧
      2 * load F.heat ≤ S.N ^ 2 - S.momentX + 2 * (F.exposure g + S.N * F.charge g K.V) ∧
      2 * load F.heat ≤ S.M ^ 2 - S.momentY + 2 * (F.exposure g + S.M * F.charge g K.V) ∧
      (K.V = 0 → F.uniform g)

def ResidenceTarget : Prop :=
  ∀ (S : Cell) (K : Coefficients S) (F : Flux S), F.steady K →
    ∀ k : ℝ, 0 < k → K.errorRate < (1 - K.δ) * k →
      0 < K.growth k ∧
      K.growth k * load F.heat ≤ cosh (k * S.N) - S.testX k ∧
      K.growth k * load F.heat ≤ cosh (k * S.M) - S.testY k

end Fusion.Transport
