module

public import Fusion.Geometry.ElectricRig
public import Fusion.Geometry.Peak

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set MeasureTheory Transport

structure Pixels (n : ℕ) where
  code : ℝ → Fin (n+1)
  legal : Measurable code
  cuts : ∀ i, OrdConnected {y | code y = i}

abbrev Spectrum (n : ℕ) := Fin (n+1) → ℝ

def Pixels.tally {n : ℕ} (p : Pixels n) {α : Type} [MeasurableSpace α] (μ : FiniteMeasure α)
    (x : α → ℝ) : Spectrum n := fun i => (μ : Measure α).real {z | p.code (x z) = i}

structure Faces (α : Type) where
  plus : α
  minus : α
  high : α
  low : α

abbrev Readout (n : ℕ) := Faces (Spectrum n)

namespace Readout

variable {n : ℕ} (q r : Readout n)

def unit : Prop :=
  (∀ i, 0 ≤ q.plus i ∧ 0 ≤ q.minus i ∧ 0 ≤ q.high i ∧ 0 ≤ q.low i) ∧
  (∑ i, q.plus i) + (∑ i, q.minus i) + (∑ i, q.high i) + (∑ i, q.low i) = 1

def discrepancy : ℝ :=
  ∑ i, (|q.plus i-r.plus i| + |q.minus i-r.minus i| +
    |q.high i-r.high i| + |q.low i-r.low i|)

end Readout

structure ScanRange where
  R : ℝ
  Q : ℝ
  Θ : ℝ
  aMax : ℝ
  l : ℝ
  m₀ : ℝ
  w₀ : ℝ

namespace ScanRange

variable (W : ScanRange)

def valid : Prop :=
  0 < W.R ∧ 0 < W.Q ∧ 0 ≤ W.Θ ∧ 0 < W.aMax ∧ 0 < W.l ∧ 0 < W.m₀ ∧ 0 < W.w₀

def covers (T : Rig) : Prop :=
  T.ready ∧ T.c.R = W.R ∧ T.c.Q = W.Q ∧ T.E.θ ≤ W.Θ ∧ T.c.a ≤ W.aMax ∧
  T.c.insidePad T.E.B.k W.l ∧ W.m₀ ≤ T.c.m ∧ W.w₀ ≤ T.c.w

end ScanRange

structure Query (W : ScanRange) (n : ℕ) where
  T : Rig
  e : ℝ
  banks : Faces (Pixels n)
  covered : W.covers T
  sign : |e| = 1

namespace Query

variable {W : ScanRange} {n : ℕ} (Z : Query W n)

def record (F : Flux Z.T.c) (P : Camera Z.T.c) : Readout n :=
  ⟨Z.banks.plus.tally P.up Prod.snd,Z.banks.minus.tally P.down Prod.snd,
    Z.banks.high.tally F.high Subtype.val,Z.banks.low.tally F.low Subtype.val⟩

def feasible (β ω ε : ℝ) (q : Readout n) : Prop :=
  (∃ F P, Z.T.runs Z.e β ω F ∧ Z.T.exactCamera F P) ∧
    ∀ F P, Z.T.runs Z.e β ω F → Z.T.exactCamera F P →
      Readout.discrepancy q (Z.record F P) ≤ ε

def reference (B : ℝ) (q : Readout n) : Prop :=
  Readout.unit q ∧ ∃ F P, Z.T.runs Z.e B 0 F ∧ Z.T.exactCamera F P ∧ q = Z.record F P

end Query

abbrev Catalogue (W : ScanRange) (n : ℕ) := Query W n → Readout n

def Catalogue.common {W : ScanRange} {n : ℕ} (r : Catalogue W n) (B Ω ε : ℝ) : Prop :=
  ∀ Z : Query W n, Z.reference B (r Z) ∧ ∀ β ω, B ≤ β → |ω| ≤ Ω → Z.feasible β ω ε (r Z)

def PlateScanTarget : Prop :=
  ∀ (W : ScanRange) (n : ℕ) (Ω ε : ℝ), W.valid → 0 ≤ Ω → 0 < ε →
    ∃ B, 0 < B ∧ ∃ r : Catalogue W n,
      r.common B Ω ε ∧
      (∀ β, B ≤ β → ∀ g : ℝ → Catalogue W n → ℝ, ∃ ω, |ω| = Ω ∧ Ω ≤ |g β r - ω|) ∧
      (∀ ω, |ω| ≤ Ω → |0-ω| ≤ Ω)

def ScanRigTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (X : CoilLine) (K V l : ℝ), D.peakRange S X K V →
    0 < l → D.sheltered S X K l → ∀ aMax, 0 < aMax →
      let W : ScanRange := ⟨D.P.R,D.C.Q,D.coefficient S,aMax,l,S.M,D.P.w⟩
      W.valid ∧ ∀ k ∈ Ioc 0 K, ∀ ξ u, |ξ| ≤ X.U → |u| ≤ S.I →
        ∀ a (ha : 0 < a), layer a S.M ≤ aMax →
          ∀ G C κ (hG : 0 < G) (hC : 0 < C) (hκ : 0 < κ),
            let E : Drive := ⟨X.magnet S k ξ u,D.ℓ,G,C,κ,D.guide,hG,hC,hκ⟩
            ∃ c, W.covers ⟨D.narrow a ha,S,K,V,E,c⟩

end Fusion.Geometry
