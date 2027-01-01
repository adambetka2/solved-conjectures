module

public import Fusion.Geometry.CameraSpace
public import Fusion.Geometry.ExitStability
public import Fusion.Transport.ProbeReports

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open MeasureTheory Probe

namespace Imaging

abbrev Schedule := ℝ → ℝ → Frame

def sine (p t : ℝ) : Bank :=
  let f := fun x => sin (p*(x-t))
  ⟨f,f,f,f⟩

def reported (T : Rig) (E : Experiment) (ω e j : ℝ) (q : Frame) : Prop :=
  unit q ∧ ∃ (v : Flow T.c) (F : Flux T.c),
    (E.field e (ω+j)).fits T.E.B.k T.E.θ v ∧ F.movingSteady T.E.B.k T.E.θ v ∧
    near q (ideal F) E.ε E.ρ

def reference (T : Rig) (E : Experiment) (ω : ℝ) (A : Schedule) : Prop :=
  ∀ e j, |e| = 1 → |j| ≤ E.Ω →
    unit (A e j) ∧ ∃ F, T.runs e E.β (ω+j) F ∧
      ∀ P, T.exactCamera F P → A e j = image T F P

def mimics (T : Rig) (E : Experiment) (ω : ℝ) (A : Schedule) : Prop :=
  ∃ u, |u-ω| ≤ E.ζ ∧ ∀ e j, |e| = 1 → |j| ≤ E.Ω →
    (E.field e (ω+j)).fits T.E.B.k T.E.θ (T.drift e E.β (u+j)) ∧ unit (A e j) ∧
    ∃ F, T.runs e E.β (u+j) F ∧
      ∀ P, T.exactCamera F P → near (A e j) (image T F P) E.ε E.ρ

def split (B : FlightBox) (c : Cell) (E : Experiment) (C η s : ℝ) : Prop :=
  0 ≤ η ∧ 0 ≤ s ∧ η+2*C*Beam.obscurity B c E.β s 0 ≤ E.ε ∧
    C*Beam.stepSize B c E.β s 0 E.h ≤ E.ρ

def unknown (B : FlightBox) (c : Cell) (E : Experiment) (η s : ℝ) : ℝ :=
  min E.Ω (E.ζ+({E with ε := η}).noise B c.a+s)

def stimulus (T : Rig) (E : Experiment) (δ D : ℝ) (n : ℕ) :=
  sine (E.frequency T.c.a δ D n) E.t

def estimate (T : Rig) (E : Experiment) (δ D : ℝ) (q : ℕ → Frame) : ℕ → ℝ
  | 0 => 0
  | n+1 => E.update T.c T.E.B.k T.E.θ δ D n (estimate T E δ D q n)
      (tally (q n) (stimulus T E δ D n))

def samples (T : Rig) (E : Experiment) (δ D : ℝ) (q : ℕ → Frame) (n : ℕ) :=
  tally (q n) (stimulus T E δ D n)

def recorded (T : Rig) (E : Experiment) (δ D ω : ℝ) (q : ℕ → Frame) (n : ℕ) : Prop :=
  reported T E ω 1 (-estimate T E δ D q n) (q n)

def obstruction (T : Rig) (E : Experiment) (τ : ℝ) : Prop :=
  (∀ A, reference T E 0 A → ∀ ω, |ω| ≤ τ → mimics T E ω A) ∧
    ∀ I, 0 ≤ I → ∃ ω₀, |ω₀| ≤ E.Ω ∧ ∀ A, reference T E ω₀ A →
      ∀ j, |j| ≤ I → ∃ ω, |ω| ≤ E.Ω ∧ mimics T E ω A ∧ max (E.Ω-I) τ ≤ |ω+j|

def attainable (T : Rig) (E : Experiment) (δ D : ℝ) : Prop :=
  ∀ ω, |ω| ≤ E.Ω →
    (∃ q, ∀ n : ℕ, recorded T E δ D ω q n) ∧
    ∀ (q : ℕ → Frame) (n : ℕ), (∀ i < n, recorded T E δ D ω q i) →
      E.guaranteed T.c T.E.B.k T.E.θ δ D ω (samples T E δ D q) n

end Imaging

open Imaging

def RegisteredScanTarget : Prop :=
  ∀ B : FlightBox, ∃ C b₀ δ D : ℝ, 0 < C ∧ 0 < b₀ ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ D ∧
    ∀ (T : Rig) (E : Experiment), T.ready → B.contains T.c T.E.B.k T.E.θ →
      E.valid B → b₀ ≤ E.β → feed T.c T.E.B.k E.t E.h →
      (∀ ω, |ω| ≤ E.Ω → ∃ A, reference T E ω A) ∧
      (∀ ω A, mimics T E ω A → ∀ e j, |e| = 1 → |j| ≤ E.Ω → reported T E ω e j (A e j)) ∧
      (∀ η s, Imaging.split B T.c E C η s → obstruction T E (unknown B T.c E η s)) ∧
      (D*E.error ≤ 1/2 → attainable T E δ D)

end Fusion.Geometry
