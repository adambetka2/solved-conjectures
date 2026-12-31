module

public import Fusion.Geometry.PlateScan
public import Fusion.Geometry.IdealCamera
public import Fusion.Geometry.SpotArrival

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open MeasureTheory

namespace Imaging

abbrev Frame := Faces (FiniteMeasure ℝ)

abbrev Bank := Faces (ℝ → ℝ)

def unit (q : Frame) : Prop := load q.plus+load q.minus+load q.high+load q.low = 1

def bounded (f : Bank) (M : ℝ) : Prop :=
  Measurable f.plus ∧ Measurable f.minus ∧ Measurable f.high ∧ Measurable f.low ∧
  (∀ x, |f.plus x| ≤ M) ∧ (∀ x, |f.minus x| ≤ M) ∧ (∀ x, |f.high x| ≤ M) ∧ (∀ x, |f.low x| ≤ M)

def sensitive (f : Bank) (L : NNReal) : Prop :=
  LipschitzWith L f.plus ∧ LipschitzWith L f.minus ∧ LipschitzWith L f.high ∧ LipschitzWith L f.low

def tally (q : Frame) (f : Bank) : ℝ :=
  (∫ y, f.plus y ∂(q.plus : Measure ℝ)) + (∫ y, f.minus y ∂(q.minus : Measure ℝ)) +
  (∫ x, f.high x ∂(q.high : Measure ℝ)) + ∫ x, f.low x ∂(q.low : Measure ℝ)

def near (q r : Frame) (ε ρ : ℝ) : Prop :=
  ∀ (M : ℝ) (L : NNReal) (f : Bank), 0 ≤ M → bounded f M → (ρ = 0 ∨ sensitive f L) →
    |tally q f-tally r f| ≤ M*ε+(L:ℝ)*ρ

def send (f : Bank) (q : Frame) : Frame :=
  ⟨q.plus.map f.plus,q.minus.map f.minus,q.high.map f.high,q.low.map f.low⟩

def ideal {c : Cell} (F : Flux c) : Frame :=
  ⟨F.plus.map (fun y => c.R*y.val),F.minus.map (fun y => -c.R*y.val),
    F.high.map (fun x => c.Q*x.val),F.low.map (fun x => -c.Q*x.val)⟩

def raw {c : Cell} (F : Flux c) (P : Camera c) : Frame :=
  ⟨P.up.map Prod.snd,P.down.map Prod.snd,F.high.map Subtype.val,F.low.map Subtype.val⟩

def image (T : Rig) (F : Flux T.c) (P : Camera T.c) : Frame :=
  ⟨P.up.map (fun z => P.survey.reading T.D T.K T.V 1 (P.read 1 z.2)),
    P.down.map (fun z => P.survey.reading T.D T.K T.V (-1) (P.read (-1) z.2)),
    (ideal F).high,(ideal F).low⟩

def recovery (T : Rig) : ℝ :=
  max (1/(T.c.R*T.D.lowerSlope T.S T.K T.V)) (1/T.c.Q)

def calibrated (T : Rig) (F : Flux T.c) (P : Camera T.c) (ρ : ℝ) : Prop :=
  P.survey.valid T.S T.K ∧ P.survey.actual = T.E.B ∧
  T.D.lands T.V T.E.B 1 F P.up ∧ T.D.lands T.V T.E.B (-1) F P.down ∧
  ∃ r : ℝ → ℝ, load F.plus*r 1+load F.minus*r (-1) ≤ ρ ∧
    ∀ σ, |σ| = 1 → 0 ≤ r σ ∧ P.survey.bound T.D T.S T.K T.V σ ≤ r σ ∧
    Measurable (P.read σ) ∧ ∀ y, |P.read σ y-y| ≤ P.survey.tolerance

end Imaging

open Imaging

def CameraSpaceTarget : Prop :=
  ∀ T : Rig, T.ready → 0 < recovery T ∧
    ∃ ψ : Imaging.Bank, sensitive ψ (recovery T).toNNReal ∧
      ∀ F : Flux T.c, F.total = 1 →
        unit (ideal F) ∧ (∃ P, T.exactCamera F P) ∧
        (∀ P, T.exactCamera F P → Imaging.image T F P = ideal F ∧ send ψ (ideal F) = raw F P ∧
          ∀ (ε ρ : ℝ) (D : Frame), 0 ≤ ε → 0 ≤ ρ → unit D → near D (ideal F) ε ρ →
            unit (send ψ D) ∧ near (send ψ D) (raw F P) ε (recovery T*ρ)) ∧
        ∀ (ε ρ : ℝ) (P : Camera T.c), 0 ≤ ε → 0 ≤ ρ → calibrated T F P ρ →
          unit (Imaging.image T F P) ∧
          ∀ D, unit D → near D (Imaging.image T F P) ε 0 → near D (ideal F) ε ρ

end Fusion.Geometry
