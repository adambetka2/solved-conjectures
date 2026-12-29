module

public import Fusion.Geometry.RegisteredScan

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open Probe

namespace Imaging

def complete (T : Rig) (E : Experiment) (ω : ℝ) (A : Schedule) : Prop :=
  ∀ e j, |e| = 1 → |j| ≤ E.Ω → reported T E ω e j (A e j)

def feasible (T : Rig) (E : Experiment) (I : ℝ) : Set ℝ :=
  {d | 0 ≤ d ∧ ∃ action : Schedule → ℝ,
    (∀ A, |action A| ≤ I) ∧
    ∀ A ω, |ω| ≤ E.Ω → complete T E ω A → |ω+action A| ≤ d}

def value (T : Rig) (E : Experiment) (I : ℝ) : ℝ := sInf (feasible T E I)

def price (c : Cell) (E : Experiment) : ℝ :=
  E.ε*c.a*√E.β+E.β*E.ρ+E.ζ

def floorPrice (c : Cell) (E : Experiment) (b : ℝ) : ℝ :=
  E.ζ+b*(E.ε*c.a*√E.β+E.β*E.ρ)

def cap (E : Experiment) (I r : ℝ) : ℝ :=
  max (E.Ω-I) (min E.Ω r)

def sufficient (c : Cell) (E : Experiment) (n : ℕ) : Prop :=
  (1/2:ℝ)^n*E.Ω ≤ price c E

def narrow (B : FlightBox) (c : Cell) (k : ℝ) (E : Experiment) (N ε₀ b₀ : ℝ) : Prop :=
  b₀ ≤ E.β ∧ B.l ≤ c.a*E.β ∧ E.h ≤ c.a/√E.β ∧ feed c k E.t E.h ∧
    1/E.β ≤ E.ε ∧ E.ε ≤ ε₀ ∧ E.ν ≤ N*E.β*E.ε

def achieves (T : Rig) (E : Experiment) (δ D I r : ℝ) : Prop :=
  ∀ n : ℕ, sufficient T.c E n →
    ∀ (ω : ℝ) (q : ℕ → Frame), |ω| ≤ E.Ω → (∀ i < n, recorded T E δ D ω q i) →
      let j := -trim I (estimate T E δ D q n)
      |j| ≤ I ∧ |ω+j| ≤ r

def frontier (T : Rig) (E : Experiment) (b C δ D I : ℝ) : Prop :=
  let u := C*price T.c E
  let l := floorPrice T.c E b
  cap E I l ≤ value T E I ∧ value T E I ≤ cap E I u ∧
    cap E I u ∈ feasible T E I ∧ achieves T E δ D I (cap E I u) ∧
    (u ≤ E.Ω-I → value T E I = E.Ω-I) ∧ (E.Ω ≤ l → value T E I = E.Ω)

end Imaging

open Imaging

def ScanRiskTarget : Prop :=
  ∀ (B : FlightBox) (N : ℝ), 0 ≤ N →
    ∃ b C δ D ε₀ b₀ : ℝ, 0 < b ∧ b ≤ 1 ∧ 1 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ D ∧
      0 < ε₀ ∧ 0 < b₀ ∧
    ∀ (T : Rig) (E : Experiment), T.ready → B.contains T.c T.E.B.k T.E.θ → E.valid B →
      narrow B T.c T.E.B.k E N ε₀ b₀ →
      (∀ ω, |ω| ≤ E.Ω → ∃ A, complete T E ω A) ∧ D*E.error ≤ 1/2 ∧ attainable T E δ D ∧
      (∃ n, sufficient T.c E n) ∧ ∀ I, 0 ≤ I → frontier T E b C δ D I

end Fusion.Geometry
